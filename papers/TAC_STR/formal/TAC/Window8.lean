import TAC.Theta
import TAC.WindowNoise
import TAC.Delayed
namespace TAC
open GramCov GramCov.SourceWeak GramCov.LiteratureMatrixStopping GramCov.RLS MeasureTheory Matrix Filter
open scoped MatrixOrder Matrix.Norms.Operator ProbabilityTheory ENNReal
set_option maxHeartbeats 1200000

-- main.tex 521–530, 686–706. h=d-1. Coefficients indexed by the left endpoint.
-- The scalar sequence starts with w₁. No independence of overlapping windows.
theorem window_lower (d h : ℕ) (hh : 0<h) (M s K σ2 : ℝ)
    (hM : 0≤M) (hs : 2<s) (hK : 0≤K) (hσ : 0<σ2) :
    ∃ c R : ℝ, 0<c ∧ 0≤R ∧
    ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ) (_hw : ∀ j,StronglyMeasurable[F (j+1)] (w j))
      (_hMoment : ∀ j,Paper002.positiveConditionalMoment (F j) μ
        (fun ω => ENNReal.ofReal (|w j ω|^s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K)
      (_hmean : ∀ j,μ[w j | F j] =ᵐ[μ] fun _ => 0)
      (_hvar : ∀ j,μ[fun ω => w j ω*w j ω | F j] =ᵐ[μ] fun _ => σ2)
      (v : ℕ → Ω → Vec d) (A : ℕ → Ω → Matrix (Fin d) (Fin h) ℝ)
      (_hv : ∀ n i, StronglyMeasurable[F n] (fun ω => v n ω i))
      (_hA : ∀ n i j, StronglyMeasurable[F n] (fun ω => A n ω i j))
      (_hvb : ∀ n ω, innovationSize (v n ω)≤M)
      (_hAb : ∀ n ω, ‖euclideanOperator (A n ω)‖≤M),
      let X := fun j ω => v j ω + A j ω *ᵥ (fun i => w (j+i.val) ω)
      let D := fun t ω => c • (vecMulVec (v (t-h) ω) (v (t-h) ω) +
        A (t-h) ω * (A (t-h) ω)ᵀ) - vecMulVec (X (t-h) ω) (X (t-h) ω)
      (fun _ => (7:ℝ)/8) ≤ᵐ[μ]
        μ[({ω | ∀ N,(∑ t∈Finset.Ico h N,D t ω)≤R • (1:Mat d)}.indicator
          (fun _ => (1:ℝ)))|F 0] := by
  let L := (h:ℝ)^(s/2-1)*((h:ℝ)*K)
  have hl : 0 ≤ L := by unfold L; positivity
  obtain ⟨c,hc,H⟩ := source_outer_comparison_constants d h M s L σ2 hM hs hl hσ
  obtain ⟨R,hr,hprob⟩ := H ((1/8)/h) (by positivity)
  refine ⟨c,h*R,hc,by positivity,?_⟩
  intro Ω mΩ μ inst F w hw hm hmean hvar v A hv hA hvb hAb X D
  have hD (t) : Measurable (D t) := by
    have hv' (j i) := ((hv j i).mono (F.le j)).measurable
    have ha' (j i k) := ((hA j i k).mono (F.le j)).measurable
    have hw' (j) := ((hw j).mono (F.le _)).measurable
    have hx (j i) : Measurable (fun ω => X j ω i) :=
      (hv' j i).add (Finset.measurable_fun_sum Finset.univ fun k _ => (ha' j i k).mul (hw' (j+k.val)))
    exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun k =>
      ((measurable_const (a:=c)).mul (((hv' (t-h) i).mul (hv' (t-h) k)).add
        (Finset.measurable_fun_sum Finset.univ fun l _ => (ha' (t-h) i l).mul (ha' (t-h) k l)))).sub
        ((hx (t-h) i).mul (hx (t-h) k))
  rw [show (7:ℝ)/8=1-1/8 by norm_num]
  apply conditional_residue_matrix_assembly μ (F 0) (F.le _) D hD h hh R (1/8)
  intro a
  let G := residueFiltration F a.val h
  let j := fun n => a.val+n*h
  have hp := hprob μ G (normalized_matrix_lower_bound μ G d)
    (sourceInnovationBlock w a.val h) (source_innovation_block_adapted F w hw a.val h)
    (fun n => v (j n)) (fun n => A (j n)) (fun n => hv _) (fun n => hA _)
    (fun n => hvb _) (fun n => hAb _)
    (source_innovation_process_high_moment μ F w hw s K hs hK hm a.val h)
    (source_innovation_block_mean μ F w hmean a.val h)
    (source_innovation_block_covariance μ F w hw s K σ2 hs hm hmean hvar a.val h)
  have h0 := conditional_comparison_lower_to_initial μ (F 0) (G 0)
    (F.mono (Nat.zero_le _)) (G.le 0) _ _ hp
  have he (n : ℕ) : a.val+(n+1)*h-h = j n := by unfold j; rw [Nat.add_mul];omega
  simpa only [D,X,he,Finset.sum_sub_distrib,Finset.smul_sum,j,sourceInnovationBlock] using h0

-- main.tex 504–527. Chronological block excludes the current innovation.
theorem window_filter (h j : ℕ) (P : Polynomial ℝ) (hp : P.natDegree ≤ h)
    (h0 : P.coeff 0 = 0) (w : ℕ → ℝ) :
    polynomialFilter P (extendZero w) ((h+j:ℕ):ℤ) =
      (fun i : Fin h => P.coeff (h-i.val)) ⬝ᵥ (fun i => w (j+i.val)) := by
  rw [padded_filter h j P hp, Fin.sum_univ_succ]
  simp only [Fin.val_zero,h0,zero_mul,zero_add,Fin.val_succ,dotProduct]
  refine Finset.sum_bij' (fun i _ => i.rev) (fun i _ => i.rev)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Fin.rev_rev _) (fun _ _ => Fin.rev_rev _) ?_
  intro i _
  have hrev : i.rev.val = h - (i.val+1) := by simp [Fin.rev]
  rw [hrev,show h-(h-(i.val+1)) = i.val+1 by omega,
    show h+j-(i.val+1) = j+(h-(i.val+1)) by omega]

-- main.tex 504–527. The true plant orders permit zero high-order coefficients.
open Paper002.Moment.BurstWindow Polynomial
theorem window_noise (p q j : ℕ) (a v : Vec (p+(q+1))) (w : ℕ → ℝ) :
    let P := -impulseOutputPolynomial p q a*impulseInputPolynomial p q v -
      impulseInputPolynomial p q a*(-impulseOutputPolynomial p q v)
    polynomialFilter P (extendZero w) ((p+q+j:ℕ):ℤ) =
      (fun i : Fin (p+q) => P.coeff (p+q-i.val)) ⬝ᵥ (fun i => w (j+i.val)) := by
  intro P
  apply window_filter
  · exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add (lag_degrees p q a).1 (lag_degrees p q v).2))
      (by rw [mul_comm]; exact natDegree_mul_le.trans (Nat.add_le_add (lag_degrees p q v).1 (lag_degrees p q a).2)))
  · simp [P,output_polynomial_ofFn]

-- main.tex 504–527. Reference and noise coefficients of each coordinate row.
noncomputable def referenceRow (p q : ℕ) (θ : Vec (p+(q+1))) (r : ℕ → ℝ) (j : ℕ) :
    Vec (p+(q+1)) := fun i => polynomialFilter (symbolMap p q θ (Pi.single i 1))
      (extendZero r) ((p+q+j:ℕ):ℤ)
noncomputable def noiseRow (p q : ℕ) (a : Vec (p+(q+1))) :
    Matrix (Fin (p+(q+1))) (Fin (p+q)) ℝ := fun i k =>
  (symbolMap p q a (Pi.single i 1) - impulseInputPolynomial p q (Pi.single i 1)).coeff (p+q-k.val)

theorem affine_window (p q j : ℕ) (θ a v : Vec (p+(q+1))) (w r : ℕ → ℝ) :
    let P := -impulseOutputPolynomial p q a*impulseInputPolynomial p q v -
      impulseInputPolynomial p q a*(-impulseOutputPolynomial p q v)
    v ⬝ᵥ (referenceRow p q θ r j + noiseRow p q a *ᵥ (fun i => w (j+i.val))) =
      polynomialFilter (symbolMap p q θ v) (extendZero r) ((p+q+j:ℕ):ℤ) +
      polynomialFilter P (extendZero w) ((p+q+j:ℕ):ℤ) := by
  intro P
  let g : Vec (p+(q+1)) →ₗ[ℝ] ℝ := {
    toFun := fun x => polynomialFilter (symbolMap p q θ x) (extendZero r) ((p+q+j:ℕ):ℤ)
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  let f : Vec (p+(q+1)) →ₗ[ℝ] ℝ := {
    toFun := fun x => polynomialFilter (symbolMap p q a x - impulseInputPolynomial p q x)
      (extendZero w) ((p+q+j:ℕ):ℤ)
    map_add' := by
      intro x y
      rw [map_add,show impulseInputPolynomial p q (x+y) =
        impulseInputPolynomial p q x + impulseInputPolynomial p q y by
          simp [impulseInputPolynomial,add_mul,Finset.sum_add_distrib],
        add_sub_add_comm]
      simp
    map_smul' := by
      intro c x
      rw [map_smul,show impulseInputPolynomial p q (c • x) =
        c • impulseInputPolynomial p q x by
          simp [impulseInputPolynomial,smul_eq_C_mul,mul_assoc,Finset.mul_sum],
        ← smul_sub]
      simp }
  have h (l : Vec (p+(q+1)) →ₗ[ℝ] ℝ) : v ⬝ᵥ (fun i => l (Pi.single i 1)) = l v := by
    have hv : ∑ i, v i • (Pi.single i 1 : Vec (p+(q+1))) = v := by
      ext i; simp [Finset.sum_apply,Pi.single_apply]
    simpa [dotProduct] using (congrArg l hv)
  rw [dotProduct_add,show P = _ from (theta_identity p q a v).2]
  refine congrArg₂ (· + ·) (h g) (Eq.trans ?_ (h f))
  apply congrArg (fun x => v ⬝ᵥ x)
  funext i
  have hw := window_noise p q j a (Pi.single i 1) w
  rw [(theta_identity p q a (Pi.single i 1)).2] at hw
  exact hw.symm

-- main.tex 496–530. The reference row is known initially and the frozen row is predictable.
theorem row_predictable {Ω : Type*} [m : MeasurableSpace Ω] (p q : ℕ) (θ : Vec (p+(q+1)))
    (F : Filtration ℕ m) (r : ℕ → Ω → ℝ) (a : ℕ → Ω → Vec (p+(q+1)))
    (hr : ∀ j, Measurable[F 0] (r j)) (ha : ∀ j, Measurable[F j] (a j)) :
    (∀ n i, StronglyMeasurable[F n] (fun ω => referenceRow p q θ (fun j => r j ω) n i)) ∧
    (∀ n i j, StronglyMeasurable[F n] (fun ω => noiseRow p q (a n ω) i j)) := by
  constructor
  · intro n i
    simp only [referenceRow,padded_filter (p+q) n _ (symbol_degree p q θ _) ]
    exact (Finset.measurable_fun_sum _ fun k _ => measurable_const.mul
      ((hr _).mono (F.mono (Nat.zero_le n)) le_rfl)).stronglyMeasurable
  · intro n i j
    let v : Vec (p+(q+1)) := Pi.single i 1
    let L : Vec (p+(q+1)) →ₗ[ℝ] ℝ := {
      toFun := fun x => (symbolMap p q v x - impulseInputPolynomial p q x).coeff (p+q-j.val)
      map_add' := by
        intro x y
        rw [map_add,show impulseInputPolynomial p q (x+y) =
          impulseInputPolynomial p q x + impulseInputPolynomial p q y by
            simp [impulseInputPolynomial,add_mul,Finset.sum_add_distrib],
          add_sub_add_comm,coeff_add]
      map_smul' := by
        intro c x
        rw [map_smul,show impulseInputPolynomial p q (c • x) =
          c • impulseInputPolynomial p q x by
            simp [impulseInputPolynomial,smul_eq_C_mul,mul_assoc,Finset.mul_sum],
          ← smul_sub,coeff_smul]; rfl }
    have hid (x : Vec (p+(q+1))) : noiseRow p q x i j = -L x := by
      change (symbolMap p q x v - impulseInputPolynomial p q v).coeff _ =
        -(symbolMap p q v x - impulseInputPolynomial p q x).coeff _
      rw [← coeff_neg,← (theta_identity p q v x).2,← (theta_identity p q x v).2]
      congr 1
      ring
    simp_rw [hid]
    exact (L.continuous_of_finiteDimensional.measurable.comp (ha n)).neg.stronglyMeasurable

-- main.tex 504–530. Conditional lower comparison for the actual polynomial rows.
theorem physical_window (p q : ℕ) (θ : Vec (p+(q+1))) (hh : 0<p+q) (M s K σ2 : ℝ)
    (hM : 0≤M) (hs : 2<s) (hK : 0≤K) (hσ : 0<σ2) :
    let d := p+(q+1)
    let h := p+q
    ∃ c R : ℝ, 0<c ∧ 0≤R ∧
    ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ) (_hw : ∀ j,StronglyMeasurable[F (j+1)] (w j))
      (_hMoment : ∀ j,Paper002.positiveConditionalMoment (F j) μ
        (fun ω => ENNReal.ofReal (|w j ω|^s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K)
      (_hmean : ∀ j,μ[w j | F j] =ᵐ[μ] fun _ => 0)
      (_hvar : ∀ j,μ[fun ω => w j ω*w j ω | F j] =ᵐ[μ] fun _ => σ2)
      (r : ℕ → Ω → ℝ) (a : ℕ → Ω → Vec d)
      (_hr : ∀ j, Measurable[F 0] (r j)) (_ha : ∀ j, Measurable[F j] (a j))
      (_hvb : ∀ n ω, innovationSize (referenceRow p q θ (fun i => r i ω) n)≤M)
      (_hAb : ∀ n ω, ‖euclideanOperator (noiseRow p q (a n ω))‖≤M),
      let v := fun n ω => referenceRow p q θ (fun i => r i ω) n
      let A := fun n ω => noiseRow p q (a n ω)
      let X := fun j ω => v j ω + A j ω *ᵥ (fun i => w (j+i.val) ω)
      let D := fun t ω => c • (vecMulVec (v (t-h) ω) (v (t-h) ω) +
        A (t-h) ω * (A (t-h) ω)ᵀ) - vecMulVec (X (t-h) ω) (X (t-h) ω)
      (fun _ => (7:ℝ)/8) ≤ᵐ[μ]
        μ[({ω | ∀ N,(∑ t∈Finset.Ico h N,D t ω)≤R • (1:Mat d)}.indicator
          (fun _ => (1:ℝ)))|F 0] := by
  intro d h
  obtain ⟨c,R,hc,hR,hwin⟩ := window_lower d h hh M s K σ2 hM hs hK hσ
  refine ⟨c,R,hc,hR,?_⟩
  intro Ω m μ inst F w hw hm hmean hvar r a hr ha hvb hAb
  have hu := row_predictable p q θ F r a hr ha
  exact hwin μ F w hw hm hmean hvar (fun n ω => referenceRow p q θ (fun i => r i ω) n)
    (fun n ω => noiseRow p q (a n ω)) hu.1 hu.2 hvb hAb
end TAC
