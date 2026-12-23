import TAC.Window8
import TAC.LocalizedSquare
import Paper.BurstLocalizedProbability
namespace TAC
open GramCov GramCov.SourceWeak MeasureTheory Matrix Filter Paper002 Paper002.Moment
open scoped MatrixOrder Matrix.Norms.Operator ProbabilityTheory ENNReal
set_option maxHeartbeats 2400000
local instance rectMeas (d h : ℕ) : MeasurableSpace (Matrix (Fin d) (Fin h) ℝ) :=
  inferInstanceAs (MeasurableSpace (Fin d → Fin h → ℝ))
local instance rectBorel (d h : ℕ) : BorelSpace (Matrix (Fin d) (Fin h) ℝ) :=
  inferInstanceAs (BorelSpace (Fin d → Fin h → ℝ))

-- main.tex 504–530. Compare all complete windows, with a deterministic origin N.
noncomputable def windowEvent {Ω : Type*} {d h : ℕ} (N : ℕ) (c R : ℝ)
    (w : ℕ → Ω → ℝ) (v : ℕ → Ω → Vec d) (A : ℕ → Ω → Matrix (Fin d) (Fin h) ℝ) : Set Ω :=
  let X := fun (j : ℕ) ω => v j ω + A j ω *ᵥ (fun i => w (N+(j+i.val)) ω)
  let D := fun t ω => c • (vecMulVec (v (t-h) ω) (v (t-h) ω) +
    A (t-h) ω * (A (t-h) ω)ᵀ) - vecMulVec (X (t-h) ω) (X (t-h) ω)
  {ω | ∀ T, (∑ t∈Finset.Ico h T,D t ω) ≤ R • (1:Mat d)}

-- main.tex 521–530. Matrix order gives a measurable event for all prefixes.
theorem window_meas {Ω : Type*} [m : MeasurableSpace Ω] {d h : ℕ} (N : ℕ) (c R : ℝ)
    (w : ℕ → Ω → ℝ) (v : ℕ → Ω → Vec d) (A : ℕ → Ω → Matrix (Fin d) (Fin h) ℝ)
    (hw : ∀ j, Measurable (w j)) (hv : ∀ j, Measurable (v j)) (ha : ∀ j, Measurable (A j)) :
    MeasurableSet (windowEvent N c R w v A) := by
  let X := fun (j : ℕ) ω => v j ω + A j ω *ᵥ (fun i => w (N+(j+i.val)) ω)
  let D := fun t ω => c • (vecMulVec (v (t-h) ω) (v (t-h) ω) +
    A (t-h) ω * (A (t-h) ω)ᵀ) - vecMulVec (X (t-h) ω) (X (t-h) ω)
  have hD (t) : Measurable (D t) := by
    have hv' (j i) := (measurable_pi_apply i).comp (hv j)
    have ha' (j i k) := (measurable_pi_apply k).comp ((measurable_pi_apply i).comp (ha j))
    have hx (j i) : Measurable (fun ω => X j ω i) :=
      (hv' j i).add (Finset.measurable_fun_sum Finset.univ fun k _ => (ha' j i k).mul (hw _))
    exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun k =>
      ((measurable_const (a:=c)).mul (((hv' (t-h) i).mul (hv' (t-h) k)).add
        (Finset.measurable_fun_sum Finset.univ fun l _ => (ha' (t-h) i l).mul (ha' (t-h) k l)))).sub
        ((hx (t-h) i).mul (hx (t-h) k))
  change MeasurableSet {ω | ∀ T, (∑ t∈Finset.Ico h T,D t ω) ≤ R • (1:Mat d)}
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro T
  exact (GramCov.matrix_order_closed (R • (1:RLS.Mat d))).measurableSet.preimage (by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro k
    simpa only [Matrix.sum_apply,Finset.sum_apply,Function.comp_apply] using
      (Finset.measurable_fun_sum (Finset.Ico h T) fun t _ =>
        (measurable_pi_apply k).comp ((measurable_pi_apply i).comp (hD t))))

-- main.tex 196–206, 521–530. A success outside the moment level is automatic.
theorem localized_window (d h : ℕ) (hh : 0<h) (M s σ : ℝ) (k : ℕ)
    (hM : 0≤M) (hs : 2<s) (hσ : 0<σ^2) :
    ∃ c R : ℝ, 0<c ∧ 0≤R ∧
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℕ m) (w : ℕ → Ω → ℝ) (N : ℕ),
      (∀ j, Measurable[F (j+1)] (w j)) →
      (∀ j, μ[w j | F j] =ᵐ[μ] fun _ => 0) →
      (∀ j, positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal (w j ω^2))
        =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) →
      ∀ (v : ℕ → Ω → Vec d) (A : ℕ → Ω → Matrix (Fin d) (Fin h) ℝ),
      (∀ j, Measurable[F (N+j)] (v j)) → (∀ j, Measurable[F (N+j)] (A j)) →
      (∀ n ω, innovationSize (v n ω)≤M) → (∀ n ω, ‖euclideanOperator (A n ω)‖≤M) →
      ∃ C : Set Ω, MeasurableSet C ∧
        ((fun _ => (7:ℝ)/8) ≤ᵐ[μ] μ[C.indicator (fun _ => (1:ℝ))|F N]) ∧
        ∀ ω ∈ C, ω ∈ momentLocalization μ F w s k → ω ∈ windowEvent N c R w v A := by
  let K := max (k:ℝ) (|σ|^s)
  have hK : 0 ≤ K := (Nat.cast_nonneg k).trans (le_max_left _ _)
  obtain ⟨c,R,hc,hr,hu⟩ := window_lower d h hh M s K (σ^2) hM hs hK hσ
  refine ⟨c,R,hc,hr,?_⟩
  intro Ω m μ inst F w N hw hmean hvar v A hv ha hb hd
  letI : IsProbabilityMeasure (signPathMeasure σ) := sign_path_probability σ
  let ρ := μ.prod (signPathMeasure σ)
  have hwm (j) := (hw j).mono (F.le _) le_rfl
  have hi (j) := GenuineNoise.genuine_variance_integrable μ F (w j) (hwm j) j σ (hvar j)
  have hvw (j) := positive_constant_to_condExp (F j) μ (F.le j) (fun ω => w j ω^2)
    ((hwm j).pow_const 2) (hi j).2 (ae_of_all μ fun _ => sq_nonneg _) (σ^2) (sq_nonneg _) (hvar j)
  have hrep := continued_noise_moments μ F w hwm (fun j => (hi j).1) (fun j => (hi j).2) σ s
    hmean hvw N (ENNReal.ofReal (k:ℝ))
  let H := productFiltration F signFiltration
  let G := GramCov.shiftedFiltration H N
  let wf := fun j => continuedNoise μ F w s N (ENNReal.ofReal (k:ℝ)) (N+j)
  have hwf (j) : Measurable[G (j+1)] (wf j) := by
    simpa only [G,H,wf,GramCov.shiftedFiltration,Nat.add_assoc] using
      continued_noise_adapted μ F w hw s N (ENNReal.ofReal (k:ℝ)) (N+j)
  have hhf (j) : positiveConditionalMoment (G j) ρ (fun z=>ENNReal.ofReal (|wf j z|^s))≤ᵐ[ρ]
      fun _=>ENNReal.ofReal K := by
    simpa only [G,H,wf,GramCov.shiftedFiltration,K,ENNReal.ofReal_max] using
      hrep.2.2 (N+j) (Nat.le_add_right N j)
  have hvf (j) : ρ[fun z => wf j z * wf j z | G j] =ᵐ[ρ] fun _ => σ^2 := by
    simp only [← sq]
    exact hrep.2.1 (N+j)
  let vf := fun j (z : Ω × (ℕ → ℝ)) => v j z.1
  let Af := fun j (z : Ω × (ℕ → ℝ)) => A j z.1
  have hv' (j) : Measurable[G j] (vf j) := (hv j).comp (@measurable_fst Ω (ℕ → ℝ) (F (N+j)) (signFiltration (N+j)))
  have ha' (j) : Measurable[G j] (Af j) := (ha j).comp (@measurable_fst Ω (ℕ → ℝ) (F (N+j)) (signFiltration (N+j)))
  have hp := hu ρ G wf (fun j => (hwf j).stronglyMeasurable) hhf (fun j => hrep.1 (N+j)) hvf vf Af
    (fun j i => ((measurable_pi_apply i).comp (hv' j)).stronglyMeasurable)
    (fun j i l => ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp (ha' j))).stronglyMeasurable)
    (fun j z => hb j z.1) (fun j z => hd j z.1)
  let C := (momentLocalization μ F w s k)ᶜ ∪ windowEvent N c R w v A
  have hC : MeasurableSet C := ((iSup_le (fun j=>F.le j)) _
    (moment_localization_measurable μ F w s k)).compl.union (window_meas N c R w v A hwm
      (fun j => (hv j).mono (F.le _) le_rfl) (fun j => (ha j).mono (F.le _) le_rfl))
  refine ⟨C,hC,?_,fun _ h1 h2 => h1.resolve_left (not_not.mpr h2)⟩
  let E := windowEvent 0 c R wf vf Af
  have hE : MeasurableSet E := window_meas 0 c R wf vf Af (fun j => (hwf j).mono (G.le _) le_rfl)
    (fun j => (hv' j).mono (G.le _) le_rfl) (fun j => (ha' j).mono (G.le _) le_rfl)
  have hl := BurstWindow.coupled_conditional_success_lower μ (signPathMeasure σ) F signFiltration N
    Set.univ C E MeasurableSet.univ hC hE (1/8) (by
      simpa only [E,windowEvent,G,GramCov.shiftedFiltration,H,productFiltration,Nat.zero_add,Nat.add_zero,
        show (1:ℝ)-1/8=7/8 by norm_num] using hp) (by
      intro z _ hz
      by_cases h : z.1 ∈ momentLocalization μ F w s k
      · right
        have heq (j) : wf j z = w (N+j) z.1 :=
          congrFun (BurstWindow.continued_noise_equal_on_localization μ F w s N k z.1 h z.2) (N+j)
        simpa only [E,windowEvent,Set.mem_setOf_eq,Nat.zero_add,heq,vf,Af] using hz
      · exact Or.inl h)
  simpa only [Set.compl_univ,Set.indicator_empty,condExp_const (F.le N),condExp_zero,Pi.zero_apply,sub_zero,
    show (1:ℝ)-1/8=7/8 by norm_num] using hl

-- main.tex 496–530. Truncate rows at the left endpoint only, retaining all
-- actual windows up to any path-dependent horizon with bounded rows.
theorem localized_rows (p q : ℕ) (θ : Vec (p+(q+1))) (hh : 0<p+q) (M s σ : ℝ) (k : ℕ)
    (hM : 0≤M) (hs : 2<s) (hσ : 0<σ^2) :
    let d := p+(q+1)
    let h := p+q
    ∃ c R : ℝ, 0<c ∧ 0≤R ∧
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℕ m) (w : ℕ → Ω → ℝ) (N : ℕ),
      (∀ j, Measurable[F (j+1)] (w j)) →
      (∀ j, μ[w j | F j] =ᵐ[μ] fun _ => 0) →
      (∀ j, positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal (w j ω^2))
        =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) →
      ∀ (r : ℕ → Ω → ℝ) (a : ℕ → Ω → Vec d),
      (∀ j, Measurable[F N] (r j)) → (∀ j, Measurable[F (N+j)] (a j)) →
      let v := fun n ω => referenceRow p q θ (fun i => r i ω) n
      let A := fun n ω => noiseRow p q (a n ω)
      let X := fun j ω => v j ω + A j ω *ᵥ (fun i => w (N+(j+i.val)) ω)
      let D := fun t ω => c • (vecMulVec (v (t-h) ω) (v (t-h) ω) +
        A (t-h) ω * (A (t-h) ω)ᵀ) - vecMulVec (X (t-h) ω) (X (t-h) ω)
      ∃ C : Set Ω, MeasurableSet C ∧
        ((fun _ => (7:ℝ)/8) ≤ᵐ[μ] μ[C.indicator (fun _ => (1:ℝ))|F N]) ∧
        ∀ ω ∈ C, ω ∈ momentLocalization μ F w s k → ∀ T : ℕ,
          (∀ j, h+j<T → innovationSize (v j ω)≤M ∧ ‖euclideanOperator (A j ω)‖≤M) →
          (∑ t∈Finset.Ico h T,D t ω) ≤ R • (1:Mat d) := by
  intro d h
  obtain ⟨c,R,hc,hr,hu⟩ := localized_window d h hh M s σ k hM hs hσ
  refine ⟨c,R,hc,hr,?_⟩
  intro Ω m μ inst F w N hw hmean hvar r a hR ha v A X D
  have hpred := row_predictable p q θ (GramCov.shiftedFiltration F N) r a hR ha
  have hv (j) : Measurable[F (N+j)] (v j) :=
    by letI := F (N+j); exact measurable_pi_lambda _ fun i => (hpred.1 j i).measurable
  have hA (j) : Measurable[F (N+j)] (A j) :=
    by letI := F (N+j); exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun l => (hpred.2 j i l).measurable
  let f : Matrix (Fin d) (Fin h) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin h) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    { toFun := euclideanOperator
      map_add' := euclidean_operator_add
      map_smul' := euclidean_operator_smul }
  let B := fun j => {ω | innovationSize (v j ω) ≤ M ∧ ‖euclideanOperator (A j ω)‖ ≤ M}
  have hB (j) : MeasurableSet[F (N+j)] (B j) :=
    by letI := F (N+j); exact (measurableSet_le (innovation_size_measurable _ (hv j)) measurable_const).inter (measurableSet_le (f.continuous_of_finiteDimensional.norm.measurable.comp (hA j)) measurable_const)
  let y := fun j => (B j).indicator (v j)
  let Z := fun j => (B j).indicator (A j)
  have hy (j ω) : innovationSize (y j ω) ≤ M := by
    by_cases hb : ω ∈ B j
    · simpa only [y,Set.indicator_of_mem hb] using hb.1
    · simpa [y,hb,innovationSize] using hM
  have hz (j ω) : ‖euclideanOperator (Z j ω)‖ ≤ M := by
    by_cases hb : ω ∈ B j
    · simpa only [Z,Set.indicator_of_mem hb] using hb.2
    · change ‖f (Z j ω)‖ ≤ M
      simpa [Z,hb] using hM
  obtain ⟨C,hC,hp,he⟩ := hu μ F w N hw hmean hvar y Z
    (fun j => (hv j).indicator (hB j)) (fun j => (hA j).indicator (hB j)) hy hz
  refine ⟨C,hC,hp,?_⟩
  intro ω hω hl T ht
  apply le_trans _ (he ω hω hl T)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro t hmem
  obtain ⟨hlt,htT⟩ := Finset.mem_Ico.mp hmem
  have hbt : ω ∈ B (t-h) := ht _ (by omega)
  simp only [D,X,y,Z,Set.indicator_of_mem hbt]; rfl

-- main.tex 496–530. Uniform constants for the ball of radius one around the plant.
open Polynomial Paper002.Moment.BurstWindow
theorem row_bounds (p q : ℕ) (θ : Vec (p+(q+1))) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (r : ℕ → ℝ) (j : ℕ) (a : Vec (p+(q+1))),
      (∀ i, |r i| ≤ (k:ℝ)) → ‖a-θ‖ ≤ 1 →
      innovationSize (referenceRow p q θ r j) ≤ M ∧ ‖euclideanOperator (noiseRow p q a)‖ ≤ M := by
  let d := p+(q+1)
  let h := p+q
  let f : Vec (h+1) →L[ℝ] EuclideanSpace ℝ (Fin d) := LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (fun i => ∑ l : Fin (h+1),
      (symbolMap p q θ (Pi.single i 1)).coeff l.val * x l)
    map_add' := by intros; ext; simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [Finset.mul_sum,mul_left_comm] }
  let g : Vec d →ₗ[ℝ] Matrix (Fin d) (Fin h) ℝ := {
    toFun := noiseRow p q
    map_add' := by
      intro x y
      ext i l
      simp only [Matrix.add_apply,noiseRow,← (theta_identity p q _ _).2]
      simp only [impulseInputPolynomial,
        impulseOutputPolynomial,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
      simp only [neg_add,add_mul,coeff_sub,coeff_add]
      ring
    map_smul' := by
      intro c x
      ext i l
      simp only [Matrix.smul_apply, RingHom.id_apply,noiseRow,← (theta_identity p q _ _).2]
      have h1 : impulseInputPolynomial p q (c • x) = c • impulseInputPolynomial p q x := by
        simp [impulseInputPolynomial,smul_eq_C_mul,mul_assoc,Finset.mul_sum]
      have h2 : impulseOutputPolynomial p q (c • x) = c • impulseOutputPolynomial p q x := by
        simp [impulseOutputPolynomial,smul_eq_C_mul,mul_assoc,Finset.mul_sum]
      rw [h1,h2,← smul_neg,smul_mul_assoc,smul_mul_assoc,← smul_sub,coeff_smul]
      }
  let G : Vec d →L[ℝ] (EuclideanSpace ℝ (Fin h) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    LinearMap.toContinuousLinearMap {
      toFun := fun a => euclideanOperator (g a)
      map_add' := by intros; rw [map_add,euclidean_operator_add]
      map_smul' := by intros; rw [map_smul,euclidean_operator_smul]; rfl }
  refine ⟨‖f‖*k + ‖G‖*(1+‖θ‖),by positivity,?_⟩
  intro r j a hr ha
  let x : Vec (h+1) := fun i => r (h+j-i.val)
  have hx : ‖x‖ ≤ (k:ℝ) := (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr (fun i => hr _)
  constructor
  · have hid : innovationSize (referenceRow p q θ r j) = ‖f x‖ := by
      unfold referenceRow
      simp only [padded_filter (p+q) j _ (symbol_degree p q θ _) ]
      rfl
    rw [hid]
    exact (f.le_opNorm x).trans ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity)))
  · have ha' : ‖a‖ ≤ 1+‖θ‖ := by linarith [norm_sub_norm_le a θ]
    exact (G.le_opNorm a).trans ((mul_le_mul_of_nonneg_left ha' (norm_nonneg _)).trans
      (le_add_of_nonneg_left (by positivity)))

-- main.tex 496–530. The actual closed trajectory at every restart. The
-- comparison only uses estimates strictly before the end of each window.
theorem closed_window (p q : ℕ) (θ : Vec (p+(q+1))) (hh : 0<p+q) (s σ : ℝ) (k : ℕ)
    (hs : 2<s) (hσ : 0<σ^2) :
    let d := p+(q+1)
    let h := p+q
    ∃ c R : ℝ, 0<c ∧ 0≤R ∧
    ∀ {Ω : Type*} [_m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j))
      (u : Paper002.ClosedState p q) (N : ℕ),
      let F := Paper002.fullReferenceFiltration r w hr hw
      (∀ j, μ[w j | F j] =ᵐ[μ] fun _ => 0) →
      (∀ j, positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal (w j ω^2))
        =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) →
      let a := fun j ω => (Paper002.closedRun p q θ u (fun i => r i ω) (fun i => w i ω) (N+j)).1.1
      let v := fun n ω => referenceRow p q θ (fun i => r (N+i) ω) n
      let A := fun n ω => noiseRow p q (a n ω)
      let X := fun j ω => v j ω + A j ω *ᵥ (fun i => w (N+(j+i.val)) ω)
      let D := fun t ω => c • (vecMulVec (v (t-h) ω) (v (t-h) ω) +
        A (t-h) ω * (A (t-h) ω)ᵀ) - vecMulVec (X (t-h) ω) (X (t-h) ω)
      ∃ C : Set Ω, MeasurableSet C ∧
        ((fun _ => (7:ℝ)/8) ≤ᵐ[μ] μ[C.indicator (fun _ => (1:ℝ))|F N]) ∧
        ∀ ω ∈ C, ω ∈ levels μ r w hr hw s k → ∀ T : ℕ,
          (∀ j, h+j<T → ‖a j ω-θ‖ ≤ 1) →
          (∑ t∈Finset.Ico h T,D t ω) ≤ R • (1:Mat d) := by
  intro d h
  obtain ⟨M,hM,hu⟩ := row_bounds p q θ k
  obtain ⟨c,R,hc,hR,hl⟩ := localized_rows p q θ hh M s σ k hM hs hσ
  refine ⟨c,R,hc,hR,?_⟩
  intro Ω m μ inst r w hr hw u N F hmean hvar a v A X D
  obtain ⟨C,hC,hp,he⟩ := hl μ F w N (Paper002.full_reference_innovation_measurable r w hr hw)
    hmean hvar (fun i => r (N+i)) a (fun i => Paper002.full_reference_measurable r w hr hw _ _)
    (fun j => (Paper002.closed_run_adapted p q θ u r w hr hw (N+j)).fst.fst)
  refine ⟨C,hC,hp,?_⟩
  intro ω hω hg T ha
  exact he ω hω (fun i => (hg i).2) T (fun j hj =>
    hu _ j (a j ω) (fun i => (hg (N+i)).1) (ha j hj))
end TAC
