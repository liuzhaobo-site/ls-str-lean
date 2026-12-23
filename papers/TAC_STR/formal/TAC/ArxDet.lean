import TAC.LocalizedSquare
import Paper.RLSDeterminant
import LegacyPaper002.ConditionalUnion
namespace TAC
open Paper002 Paper002.Moment GramCov.NoiseSquare MeasureTheory Matrix
open scoped ENNReal ProbabilityTheory
set_option maxHeartbeats 1200000
-- main.tex 342–346. Determinant telescope from an arbitrary deterministic restart.
theorem closed_log_budget (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (hI : s.1.2.PosDef) (r w : ℕ → ℝ) (t n : ℕ) :
    let M := fun i => (closedRun p q θ s r w i).1.2
    let h := fun j => leverage (M (t+j)) (closedTrajectory p q θ s r w (t+j))
    (∀ j < n, h j ≤ 1) → ∑ j ∈ Finset.range n, h j ≤
      2 * Real.log ((M (t+n)).det / (M t).det) := by
  intro M h hh
  have hp (j) : (M j).PosDef := closed_information_positive p q θ s hI r w _
  rw [Real.log_div (hp _).det_pos.ne' (hp _).det_pos.ne']
  let f := fun j => Real.log (M (t+j)).det
  have hsum := Finset.sum_range_sub f n
  rw [show Real.log (M (t+n)).det - Real.log (M t).det = f n - f 0 from rfl,← hsum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hg : 0 ≤ h j := leverage_nonnegative _ _ (hp _)
  have he : h j / (1+h j) ≤ f (j+1) - f j := by
    have hu := GramCov.RLS.leverage_ratio_log_increment (M (t+j)) (closedTrajectory p q θ s r w (t+j)) (hp _)
    unfold f
    rw [show M (t+(j+1)) = informationNext (M (t+j)) (closedTrajectory p q θ s r w (t+j)) by
      unfold M; rw [← Nat.add_assoc t j 1,closedRun]; rfl]
    exact hu
  have hx := (div_le_iff₀ (by linarith : 0 < 1+h j)).mp he
  have h0 := (div_nonneg hg (by linarith : 0 ≤ 1+h j)).trans he
  nlinarith [hh j (Finset.mem_range.mp hj)]

-- main.tex 342–346. Upper bound the weighted noise sum on the same event.
theorem weighted_to_log (h w : ℕ → ℝ) (σ δ L C R : ℝ) (hd : 0 ≤ δ) (hc : 0 ≤ C)
    (n : ℕ) (hl : ∑ j ∈ Finset.range n, h j ≤ 2*R)
    (he : |∑ j ∈ Finset.range n, (w j^2-σ^2)*h j| ≤
      δ^3*(L + ∑ j ∈ Finset.range n, h j*C)) :
    ∑ j ∈ Finset.range n, h j*w j^2 ≤ δ^3*L + (σ^2+δ^3*C)*(2*R) := by
  have hu := (le_abs_self _).trans he
  simp_rw [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul] at hu
  simp_rw [mul_comm (h _) (_^2)]
  nlinarith only [hu,mul_le_mul_of_nonneg_left hl (show 0 ≤ σ^2+δ^3*C by positivity)]

-- main.tex 342–346. Actual weighted bound at restart, simultaneously up to exit.
theorem weighted_restart {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (t p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (hI : s.1.2.PosDef) (r w : ℕ → Ω → ℝ) (hr : ∀ i, Measurable (r i)) (hw : ∀ i, Measurable (w i))
    (σ ν L δ : ℝ) (hν : 2 < ν) (hL : 0 < L) (hδ : 0 < δ) (k : ℕ) :
    let f := fullReferenceFiltration r w hr hw
    let a := min (ν/2) 2
    let h := fun j ω => leverage
      (closedRun p q θ s (fun l => r l ω) (fun l => w l ω) (t+j)).1.2
      (closedTrajectory p q θ s (fun l => r l ω) (fun l => w l ω) (t+j))
    (∀ i, positiveConditionalMoment (f i) μ (fun ω => ENNReal.ofReal (w i ω^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) →
    ENNReal.ofReal (smallConstant a) * ENNReal.ofReal (L^(1-a)/(a-1)) ≤
      ENNReal.ofReal ((δ^3/2)^a/24) →
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | f t] ω ≤ 1/24) ∧
      ∀ ω ∉ E, ω ∈ levels μ r w hr hw ν k → ∀ n, (∀ j < n, h j ω ≤ 1) →
        ∑ j ∈ Finset.range n, h j ω * w (t+j) ω^2 ≤
          δ^3*L + (σ^2+δ^3*(centeredMomentConstant (σ^2) a * (1+k))) *
          (2 * Real.log ((closedRun p q θ s (fun l => r l ω) (fun l => w l ω) (t+n)).1.2.det /
            (closedRun p q θ s (fun l => r l ω) (fun l => w l ω) t).1.2.det)) := by
  intro f a h hv hs
  obtain ⟨E,hm,hp,hb⟩ := closed_weighted_square μ t p q θ s hI r w hr hw σ ν L δ hν hL hδ k hv hs
  refine ⟨E,hm,hp,fun ω he hg n hn => ?_⟩
  exact weighted_to_log (fun j => h j ω) (fun j => w (t+j) ω) σ δ L
    (centeredMomentConstant (σ^2) a * (1+k)) _ hδ.le
    (by unfold centeredMomentConstant; positivity) n
    (closed_log_budget p q θ s hI (fun l => r l ω) (fun l => w l ω) t n hn)
    (hb ω he hg n hn)

-- main.tex 348–356. Exact coefficient in the mixed term is retained.
theorem lyapunov_prefix (t p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (hI : s.1.2.PosDef) (r w : ℕ → ℝ) (n : ℕ) :
    let run := closedRun p q θ s r w
    let h := fun j => leverage (run (t+j)).1.2 (closedTrajectory p q θ s r w (t+j))
    let e := fun j => closedResidual p q θ s r w (t+j)
    let V := fun i => energy (run i).1.2 ((run i).1.1 - θ)
    (∀ i, closedGain p q (run i) ≠ 0) → (∀ j < n, h j ≤ 1) →
    V (t+n) + (∑ j ∈ Finset.range n, e j ^2)/2 ≤
      V t + (∑ j ∈ Finset.range n, h j*w (t+j)^2) -
      2*(∑ j ∈ Finset.range n, w (t+j)*(e j/(1+h j))) := by
  intro run h e V hg hh
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 ≤ h n := leverage_nonnegative _ _ (closed_information_positive p q θ s hI _ _ _)
    have hu := hh n (Nat.lt_succ_self _)
    have hp : 0 < 1+h n := by linarith
    have hstep : V (t+(n+1)) = V (t+n) + w (t+n)^2 -
        (e n+w (t+n))^2/(1+h n) := closed_energy_identity p q θ s hI r w (t+n) (hg _)
    have hx : w (t+n)^2 - (e n+w (t+n))^2/(1+h n) + e n^2/2 ≤
        h n*w (t+n)^2 - 2*(w (t+n)*(e n/(1+h n))) := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (e n)),sq_nonneg (h n*w (t+n))]
    simp only [Finset.sum_range_succ,hstep]
    linarith [ih (fun j hj => hh j (by omega))]

-- main.tex 348–356. Prefix control with an arbitrary predictable scalar coefficient.
theorem mixed_prefix {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (t : ℕ) (w b : ℕ → Ω → ℝ)
    (hw : ∀ j, Measurable[F (j+1)] (w j)) (σ L δ : ℝ) (hL : 0 < L) (hδ : 0 < δ)
    (hb : ∀ j, Measurable[F (t+j)] (b j))
    (hu : ∀ j, ∃ B, ∀ᵐ ω ∂μ, |b j ω| ≤ B)
    (hm : ∀ j, μ[w j | F j] =ᵐ[μ] fun _ => 0)
    (hv : ∀ j, positiveConditionalMoment (F j) μ (fun x => ENNReal.ofReal (w j x^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2))
    (hs : ENNReal.ofReal (smallConstant 2) * ENNReal.ofReal (L^(1-(2:ℝ))/(2-1)) ≤
      ENNReal.ofReal ((δ^3/2)^(2:ℝ)/24)) :
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F t] ω ≤ 1/24) ∧
      ∀ ω ∉ E, ∀ n, |∑ j ∈ Finset.range n, w (t+j) ω*b j ω| ≤
        δ^3 * (L + ∑ j ∈ Finset.range n, (b j ω)^2 * σ^2) := by
  let v := fun j ω (_ : Fin 1) => b j ω
  let z := fun j => w (t+(j-1))
  have hmeas (j) : Measurable[F (t+j)] (v j) := by
    letI : MeasurableSpace Ω := F (t+j)
    exact measurable_pi_lambda _ fun _ => hb j
  have hvb (j) (i : Fin 1) : ∃ B, ∀ᵐ ω ∂μ, ‖v j ω i‖ ≤ B := by
    simpa [v,Real.norm_eq_abs] using hu j
  obtain ⟨E,hE,hP,he⟩ := arx_weighted_event μ (restartedFiltration F t) v z hmeas
    (fun j => hw (t+j)) (fun j => hm (t+j)) 2 (σ^2) L δ (by norm_num) le_rfl
    (sq_nonneg _) hL hδ (fun j => by simpa [z,Real.rpow_two] using (hv (t+j)).le) hvb
    (by simpa using hs)
  refine ⟨E,hE,hP,fun ω hω n => ?_⟩
  have ha := (euclidean_coordinate_abs_le (predictableSum v z n ω) 0).trans (he ω hω n)
  have hx (i) : ‖WithLp.toLp 2 (v i ω)‖ = |b i ω| := by
    have heq : v i ω = Pi.single (0 : Fin 1) (b i ω) := by ext j; fin_cases j; simp [v]
    rw [heq,PiLp.norm_toLp_single,Real.norm_eq_abs]
  simp only [hx,Real.rpow_two,sq_abs] at ha
  simpa only [predictableSum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v,z,Nat.add_sub_cancel] using ha


open Filter
open scoped Topology
-- main.tex 348–356. Remove all deterministic bounds by taking the liminf of the exceptions.
theorem mixed_unbounded {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (t : ℕ) (w b : ℕ → Ω → ℝ)
    (hw : ∀ j, Measurable[F (j+1)] (w j)) (σ L δ : ℝ) (hL : 0 < L) (hδ : 0 < δ)
    (hb : ∀ j, Measurable[F (t+j)] (b j))
    (hm : ∀ j, μ[w j | F j] =ᵐ[μ] fun _ => 0)
    (hv : ∀ j, positiveConditionalMoment (F j) μ (fun x => ENNReal.ofReal (w j x^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2))
    (hs : ENNReal.ofReal (smallConstant 2) * ENNReal.ofReal (L^(1-(2:ℝ))/(2-1)) ≤
      ENNReal.ofReal ((δ^3/2)^(2:ℝ)/24)) :
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F t] ω ≤ 1/24) ∧
      ∀ ω ∉ E, ∀ n, |∑ j ∈ Finset.range n, w (t+j) ω*b j ω| ≤
        δ^3 * (L + ∑ j ∈ Finset.range n, (b j ω)^2 * σ^2) := by

  let c := fun (i j : ℕ) ω => if |b j ω| ≤ (i:ℝ) then b j ω else 0
  have hc (i j) : Measurable[F (t+j)] (c i j) :=
    (hb j).ite (measurableSet_le (continuous_abs.measurable.comp (hb j)) measurable_const) measurable_const
  have hu (i j) : ∃ B, ∀ᵐ ω ∂μ, |c i j ω| ≤ B := by
    refine ⟨(i:ℝ),Eventually.of_forall fun ω => ?_⟩
    unfold c
    split <;> simp_all only [abs_zero,Nat.cast_nonneg]
  choose E he hp ha using fun i => mixed_prefix μ F t w (c i) hw σ L δ hL hδ (hc i) (hu i) hm hv hs
  let U := fun i => ⋂ j ≥ i, E j
  have hU (i) : MeasurableSet (U i) := MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => he j
  have hsub (i j) (h : i ≤ j) : U i ⊆ E j := fun _ hx => Set.mem_iInter.mp (Set.mem_iInter.mp hx j) h
  have hV := MeasurableSet.iUnion hU
  refine ⟨⋃ i, U i,hV,?_,?_⟩
  · apply ae_le_from_subsigma_integrals (F t) μ (F.le _) _ _ integrable_condExp
      (integrable_const (1/24:ℝ)) stronglyMeasurable_condExp stronglyMeasurable_const
    intro A hA
    rw [setIntegral_condExp (F.le t) ((integrable_const _).indicator hV) hA]
    have hlim (ω : Ω) : Tendsto (fun i => (U i).indicator (fun _ => (1:ℝ)) ω)
        atTop (𝓝 ((⋃ i, U i).indicator (fun _ => (1:ℝ)) ω)) := by
      by_cases h : ω ∈ ⋃ i, U i
      · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop i] with j hj
        have hj' : ω ∈ U j := Set.mem_iInter.mpr fun k => Set.mem_iInter.mpr fun hk =>
          hsub i k (hj.trans hk) hi
        simp [h,hj']
      · exact tendsto_const_nhds.congr fun i => by
          have hi : ω ∉ U i := fun hx => h (Set.mem_iUnion.mpr ⟨i,hx⟩)
          simp [h,hi]
    have ht := tendsto_integral_of_dominated_convergence (μ := μ.restrict A)
      (fun _ => (1:ℝ)) (fun i => ((integrable_const (μ:=μ) (1:ℝ)).indicator (hU i)).aestronglyMeasurable.restrict)
      (integrable_const _) (fun i => Eventually.of_forall fun ω => by
        by_cases h : ω ∈ U i <;> simp [h]) (Eventually.of_forall hlim)
    refine le_of_tendsto ht (Eventually.of_forall fun i => ?_)
    have h := integral_mono_ae (μ:=μ.restrict A) integrable_condExp.integrableOn
      (integrable_const (1/24:ℝ)) (ae_restrict_of_ae (hp i))
    rw [setIntegral_condExp (F.le t) ((integrable_const _).indicator (he i)) hA] at h
    refine le_trans (integral_mono_ae ((integrable_const (μ:=μ) (1:ℝ)).indicator (hU i)).integrableOn
      ((integrable_const (μ:=μ) (1:ℝ)).indicator (he i)).integrableOn (Eventually.of_forall fun ω => ?_)) h
    by_cases hh : ω ∈ U i
    · simp [hh,hsub i i le_rfl hh]
    · simp [hh,Set.indicator_nonneg]
  · intro ω hω n
    obtain ⟨i,hi⟩ := exists_nat_gt (∑ j ∈ Finset.range n, |b j ω|)
    have hu' : ω ∉ U i := fun hx => hω (Set.mem_iUnion.mpr ⟨i,hx⟩)
    simp only [U,Set.mem_iInter,not_forall] at hu'
    obtain ⟨k,hk,he'⟩ := hu'
    have heq (j) (hj : j ∈ Finset.range n) : c k j ω = b j ω := by
      exact if_pos ((Finset.single_le_sum (f:=fun j => |b j ω|) (fun _ _ => abs_nonneg _) hj).trans
        (hi.le.trans (by exact_mod_cast hk)))
    have hh := ha k ω he' n
    rw [Finset.sum_congr rfl (fun j hj => congrArg (fun x => w (t+j) ω*x) (heq j hj)),
        Finset.sum_congr rfl (fun j hj => congrArg (fun x => x^2*σ^2) (heq j hj))] at hh
    exact hh


-- main.tex 339–356. Two exceptions of mass at most 1/24 each, uniform over all prefixes.
theorem restart_energy {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (t p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (hI : s.1.2.PosDef) (r w : ℕ → Ω → ℝ) (hr : ∀ i, Measurable (r i)) (hw : ∀ i, Measurable (w i))
    (σ ν L δ : ℝ) (hν : 2 < ν) (hL : 0 < L) (hδ : 0 < δ) (k : ℕ) :
    let f := fullReferenceFiltration r w hr hw
    let a := min (ν/2) 2
    let h := fun j ω => leverage
      (closedRun p q θ s (fun l => r l ω) (fun l => w l ω) (t+j)).1.2
      (closedTrajectory p q θ s (fun l => r l ω) (fun l => w l ω) (t+j))
    let e := fun j ω => closedResidual p q θ s (fun l => r l ω) (fun l => w l ω) (t+j)
    let run := fun ω => closedRun p q θ s (fun l => r l ω) (fun l => w l ω)
    let V := fun ω i => energy (run ω i).1.2 ((run ω i).1.1 - θ)
    (∀ i, μ[w i | f i] =ᵐ[μ] fun _ => 0) →
    2*δ^3*σ^2 ≤ 1/4 →
    ENNReal.ofReal (smallConstant 2) * ENNReal.ofReal (L^(1-(2:ℝ))/(2-1)) ≤
      ENNReal.ofReal ((δ^3/2)^(2:ℝ)/24) →
    (∀ i, positiveConditionalMoment (f i) μ (fun ω => ENNReal.ofReal (w i ω^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) →
    ENNReal.ofReal (smallConstant a) * ENNReal.ofReal (L^(1-a)/(a-1)) ≤
      ENNReal.ofReal ((δ^3/2)^a/24) →
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | f t] ω ≤ 1/12) ∧
      ∀ ω ∉ E, ω ∈ levels μ r w hr hw ν k → (∀ i, closedGain p q (run ω i) ≠ 0) → ∀ n, (∀ j < n, h j ω ≤ 1) →
        V ω (t+n) + (∑ j ∈ Finset.range n, e j ω ^2)/4 ≤ V ω t +
          3*δ^3*L + (σ^2+δ^3*(centeredMomentConstant (σ^2) a * (1+k))) *
          (2 * Real.log ((closedRun p q θ s (fun l => r l ω) (fun l => w l ω) (t+n)).1.2.det /
            (closedRun p q θ s (fun l => r l ω) (fun l => w l ω) t).1.2.det)) := by

  intro f a h e run V hm hd h2 hv hs
  let b := fun j ω => e j ω / (1+h j ω)
  have hb (j) : Measurable[f (t+j)] (b j) := by
    have hp := closed_phi_adapted p q θ s r w hr hw (t+j)
    have hu := closed_run_adapted p q θ s r w hr hw (t+j)
    have her := closed_residual_adapted p q θ s r w hr hw (t+j)
    letI : MeasurableSpace Ω := f (t+j)
    have hh : Measurable (h j) := measurable_dot_product _ _ _ hp (measurable_matrix_mulVec _ _ _
      ((measurable_matrix_inverse _).comp hu.fst.snd) hp)
    exact her.div (measurable_const.add hh)
  obtain ⟨E,he,pe,ae⟩ := weighted_restart μ t p q θ s hI r w hr hw σ ν L δ hν hL hδ k hv hs
  obtain ⟨D,hdm,pd,ad⟩ := mixed_unbounded μ f t w b (full_reference_innovation_measurable r w hr hw)
    σ L δ hL hδ hb hm hv h2
  refine ⟨E ∪ D,he.union hdm,?_,?_⟩
  · have hi := (integrable_const (μ:=μ) (1:ℝ)).indicator he
    have hj := (integrable_const (μ:=μ) (1:ℝ)).indicator hdm
    have hle : (E ∪ D).indicator (fun _ => (1:ℝ)) ≤ᵐ[μ]
        E.indicator (fun _ => (1:ℝ)) + D.indicator (fun _ => (1:ℝ)) := by
      apply Eventually.of_forall
      intro ω
      by_cases hx : ω ∈ E <;> by_cases hy : ω ∈ D <;> simp [Set.indicator,hx,hy]
    filter_upwards [pe,pd,condExp_mono (m:=f t) ((integrable_const _).indicator (he.union hdm))
      (hi.add hj) hle,condExp_add hi hj (f t)] with ω hx hy hu hz
    rw [hz,Pi.add_apply] at hu
    linarith
  · intro ω hω hg hgain n hn
    have hx := ae ω (fun hx => hω (Or.inl hx)) hg n hn
    have hy := neg_le_abs _ |>.trans (ad ω (fun hy => hω (Or.inr hy)) n)
    have hz : V ω (t+n) + (∑ j ∈ Finset.range n, e j ω ^2)/2 ≤
        V ω t + (∑ j ∈ Finset.range n, h j ω * w (t+j) ω^2) -
        2*(∑ j ∈ Finset.range n, w (t+j) ω*b j ω) :=
      lyapunov_prefix t p q θ s hI _ _ n hgain hn
    have hu : ∑ j ∈ Finset.range n, b j ω ^2 * σ^2 ≤
        (∑ j ∈ Finset.range n, e j ω ^2)*σ^2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hp : 0 ≤ h j ω := leverage_nonnegative _ _ (closed_information_positive p q θ s hI _ _ _)
      unfold b
      rw [div_pow]
      exact div_le_self (sq_nonneg _) (by nlinarith)
    have hr0 : 0 ≤ ∑ j ∈ Finset.range n, e j ω ^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [hx,hy,hz,mul_le_mul_of_nonneg_left hu (show 0 ≤ δ^3 by positivity),
      mul_le_mul_of_nonneg_right hd hr0]
end TAC
