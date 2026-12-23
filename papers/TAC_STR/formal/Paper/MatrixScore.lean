import Paper.PredictableScoreSeries
import Paper.EnergyTruncation

set_option autoImplicit false
namespace GramCov
open Matrix RLS MeasureTheory Filter
open scoped ProbabilityTheory BigOperators

theorem matrix_operator_coordinate_bound {m d : ℕ} (R : Matrix (Fin m) (Fin d) ℝ)
    (K : ℝ) (hR : ‖euclideanOperator R‖ ≤ K) (x : Vec d) (r : Fin m) :
    |(R *ᵥ x) r| ≤ K*‖WithLp.toLp 2 x‖ := by
  have hh := (PiLp.norm_apply_le (euclideanOperator R (WithLp.toLp 2 x)) r).trans
    (((euclideanOperator R).le_opNorm _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _)))
  exact hh

theorem predictable_matrix_coefficients {Ω : Type*} [mΩ : MeasurableSpace Ω] {m d : ℕ}
    (ℱ : Filtration ℕ mΩ) (R : Ω → Matrix (Fin m) (Fin d) ℝ) (v : ℕ → Ω → Vec d)
    (hR : ∀ r j, StronglyMeasurable[ℱ 0] (fun ω => R ω r j))
    (hv : ∀ n j, StronglyMeasurable[ℱ n] (fun ω => v n ω j)) (n : ℕ) (r : Fin m) :
    StronglyMeasurable[ℱ n] (fun ω => (R ω *ᵥ v n ω) r) := by
  change StronglyMeasurable[ℱ n] (fun ω => ∑ j : Fin d, R ω r j*v n ω j)
  simpa only [Pi.mul_apply] using Finset.stronglyMeasurable_fun_sum Finset.univ
    (fun j _ => ((hR r j).mono (ℱ.mono (Nat.zero_le n))).mul (hv n j))

theorem actual_matrix_score_square_bound {Ω : Type*} [mΩ : MeasurableSpace Ω] {m d : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (R : Ω → Matrix (Fin m) (Fin d) ℝ) (v : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ)
    (hRm : ∀ r j, StronglyMeasurable[ℱ 0] (fun ω => R ω r j))
    (hvm : ∀ n j, StronglyMeasurable[ℱ n] (fun ω => v n ω j))
    (hvb : ∀ n, ∃ B, ∀ ω, ‖WithLp.toLp 2 (v n ω)‖ ≤ B)
    (hw : ∀ i, StronglyMeasurable[ℱ (i+1)] (w i))
    (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hmean : ∀ i, μ[w i | ℱ i] =ᵐ[μ] fun _ => 0)
    (variance K E : ℝ) (hv : 0 ≤ variance) (hK : 0 ≤ K)
    (hvar : ∀ i, μ[fun ω => w i ω*w i ω | ℱ i] =ᵐ[μ] fun _ => variance)
    (hRn : ∀ ω, ‖euclideanOperator (R ω)‖ ≤ K)
    (N : ℕ) (henergy : ∀ ω, (∑ i ∈ Finset.range N, ‖WithLp.toLp 2 (v i ω)‖^2) ≤ E) :
    Integrable (fun ω => ∑ r, (R ω *ᵥ (∑ j ∈ Finset.range N, w j ω • v j ω)) r^2) μ ∧
    μ[fun ω => ∑ r, (R ω *ᵥ (∑ j ∈ Finset.range N, w j ω • v j ω)) r^2 | ℱ 0] ≤ᵐ[μ]
      fun _ => (m:ℝ)*variance*K^2*E := by
  let a := fun r n ω => (R ω *ᵥ v n ω) r
  have ham (r : Fin m) (n : ℕ) : StronglyMeasurable[ℱ n] (a r n) :=
    predictable_matrix_coefficients ℱ R v hRm hvm n r
  have hab (r : Fin m) (n : ℕ) : ∃ B, ∀ ω, ‖a r n ω‖ ≤ B := by
    obtain ⟨B,hB⟩ := hvb n
    refine ⟨K*B, fun ω => ?_⟩
    exact (matrix_operator_coordinate_bound (R ω) K (hRn ω) (v n ω) r).trans
      (mul_le_mul_of_nonneg_left (hB ω) hK)
  have hAe (r : Fin m) (ω : Ω) : (∑ j ∈ Finset.range N, a r j ω^2) ≤ K^2*E := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, K^2*‖WithLp.toLp 2 (v j ω)‖^2 := by
        apply Finset.sum_le_sum
        intro j hj
        have hh := pow_le_pow_left₀ (abs_nonneg ((R ω *ᵥ v j ω) r))
          (matrix_operator_coordinate_bound (R ω) K (hRn ω) (v j ω) r) 2
        simpa only [sq_abs,mul_pow] using hh
      _ = K^2*(∑ j ∈ Finset.range N, ‖WithLp.toLp 2 (v j ω)‖^2) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (henergy ω) (sq_nonneg _)
  have hrow (r : Fin m) := predictable_score_square_bound μ ℱ (a r) w (ham r) (hab r) hw hL2 hmean
    variance (K^2*E) hv hvar N (hAe r)
  have he (ω : Ω) (r : Fin m) : (R ω *ᵥ (∑ j ∈ Finset.range N, w j ω • v j ω)) r =
      ∑ j ∈ Finset.range N, a r j ω*w j ω := by
    rw [Matrix.mulVec_sum]
    simp only [Finset.sum_apply,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,a,mul_comm]
  have hi : Integrable (fun ω => ∑ r, (∑ j ∈ Finset.range N, a r j ω*w j ω)^2) μ :=
    integrable_finset_sum _ (fun r _ => (hrow r).1)
  have hs := condExp_finset_sum (μ:=μ) (s:=Finset.univ) (fun r _ => (hrow r).1) (ℱ 0)
  have hall := ae_all_iff.mpr (fun r : Fin m => (hrow r).2)
  have hf : (fun ω => ∑ r, (R ω *ᵥ (∑ j ∈ Finset.range N, w j ω • v j ω)) r^2) =
      (fun ω => ∑ r, (∑ j ∈ Finset.range N, a r j ω*w j ω)^2) := by funext ω; simp only [he]
  rw [hf]
  refine ⟨hi,?_⟩
  filter_upwards [hs,hall] with ω hs hall
  have hfun : (∑ r, fun ω => (∑ j ∈ Finset.range N, a r j ω*w j ω)^2) =
      (fun ω => ∑ r, (∑ j ∈ Finset.range N, a r j ω*w j ω)^2) := by funext ω; simp only [Finset.sum_apply]
  rw [hfun] at hs
  simp only [Finset.sum_apply] at hs
  rw [hs]
  calc
    _ ≤ ∑ _r : Fin m, variance*(K^2*E) := Finset.sum_le_sum (fun r _ => hall r)
    _ = _ := by simp; ring

theorem actual_matrix_score_series {Ω : Type*} [mΩ : MeasurableSpace Ω] {m d : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (R : ℕ → Ω → Matrix (Fin m) (Fin d) ℝ) (v : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ)
    (hRm : ∀ t r j, StronglyMeasurable[ℱ 0] (fun ω => R t ω r j))
    (hvm : ∀ n j, StronglyMeasurable[ℱ n] (fun ω => v n ω j))
    (hvb : ∀ n, ∃ B, ∀ ω, ‖WithLp.toLp 2 (v n ω)‖ ≤ B)
    (hw : ∀ i, StronglyMeasurable[ℱ (i+1)] (w i))
    (hmean : ∀ i, μ[w i | ℱ i] =ᵐ[μ] fun _ => 0)
    (variance L H D C K : ℝ) (hv : 0 < variance) (hL : 1 ≤ L) (hH : L ≤ H)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hvar : ∀ i, μ[fun ω => w i ω*w i ω | ℱ i] =ᵐ[μ] fun _ => variance)
    (hRn : ∀ t ω, ‖euclideanOperator (R t ω)‖ ≤ K/(L+t))
    (henergy : ∀ t ω, (∑ i ∈ Finset.range t, ‖WithLp.toLp 2 (v i ω)‖^2) ≤
      C*(D+Real.log (1+(t:ℝ)/H))) :
    let f := fun t ω => ∑ r, (R t ω *ᵥ (∑ j ∈ Finset.range t, w j ω • v j ω)) r^2
    (∀ᵐ ω ∂μ, Summable (fun t => f t ω)) ∧
    Integrable (fun ω => ∑' t, f t ω) μ ∧
    μ[fun ω => ∑' t, f t ω | ℱ 0] ≤ᵐ[μ]
      fun _ => 2*(m:ℝ)*variance*K^2*C*(D+1)/L := by
  let f := fun t ω => ∑ r, (R t ω *ᵥ (∑ j ∈ Finset.range t, w j ω • v j ω)) r^2
  let A : ℝ := (m:ℝ)*variance*K^2*C
  let q := fun t : ℕ => (D+Real.log (1+(t:ℝ)/H))/(L+t)^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hL2 := innovation_memLp_of_positive_variance μ ℱ w variance hv hw hvar
  have hfixed (t : ℕ) := actual_matrix_score_square_bound μ ℱ (R t) v w (hRm t) hvm hvb hw
    hL2 hmean variance (K/(L+t)) (C*(D+Real.log (1+(t:ℝ)/H))) hv.le (by positivity) hvar
    (hRn t) t (henergy t)
  have hfi (t : ℕ) : Integrable (f t) μ := (hfixed t).1
  have hfn (t : ℕ) : 0 ≤ᵐ[μ] f t := Eventually.of_forall (fun ω => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hce (t : ℕ) : μ[f t | ℱ 0] ≤ᵐ[μ] fun _ => A*q t := by
    filter_upwards [(hfixed t).2] with ω hω
    convert hω using 1 <;> dsimp [A,q] <;> simp only [div_eq_mul_inv,mul_pow,inv_pow] <;> ring
  have hsum := conditional_cross_series (ℱ 0) μ (ℱ.le 0) L H D A hL hH hD hA f hfi hfn hce
  have hqs := (cross_series_bound L H D hL hH hD).1
  have hIntegral : Summable (fun t => ∫ ω, f t ω ∂μ) := by
    apply Summable.of_nonneg_of_le (fun t => integral_nonneg_of_ae (hfn t)) _
      ((hqs.mul_left A).mul_right (μ.real Set.univ))
    intro t
    rw [← integral_condExp (ℱ.le 0)]
    have hh := integral_mono_ae integrable_condExp (integrable_const (A*q t)) (hce t)
    simpa only [integral_const,smul_eq_mul,mul_comm] using hh
  have hI : Summable (fun t => ∫ ω, ‖f t ω‖ ∂μ) := by
    have he (t : ℕ) : (fun ω => ‖f t ω‖) = f t := by
      funext ω
      exact Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    simpa only [he] using hIntegral
  have ha := (summable_integral_norm_series μ f hfi hI).1
  refine ⟨ha,hsum.1,?_⟩
  filter_upwards [hsum.2] with ω hω
  convert hω using 1 <;> dsimp [A] <;> ring

theorem energy_truncation_norm_bound {Ω : Type*} {d : ℕ} (v : ℕ → Ω → Vec d)
    (E : ℕ → ℝ) (hE0 : 0 ≤ E 0) (hE : Monotone E) (n : ℕ) (ω : Ω) :
    ‖WithLp.toLp 2 (energyTruncation v E n ω)‖ ≤ Real.sqrt (E (n+1)) := by
  have hh := energy_truncation_prefix_bound v E hE0 hE (n+1) ω
  have he : ‖WithLp.toLp 2 (energyTruncation v E n ω)‖^2 =
      ∑ i, energyTruncation v E n ω i^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs,PiLp.toLp_apply]
  have hpre : 0 ≤ energyPrefix (energyTruncation v E) n ω :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hsq : ‖WithLp.toLp 2 (energyTruncation v E n ω)‖^2 ≤ E (n+1) := by
    rw [he]
    simp only [energyPrefix,Finset.sum_range_succ] at hh hpre
    linarith
  have hEn : 0 ≤ E (n+1) := hE0.trans (hE (Nat.zero_le _))
  nlinarith [Real.sq_sqrt hEn,Real.sqrt_nonneg (E (n+1)),norm_nonneg (WithLp.toLp 2 (energyTruncation v E n ω))]

theorem real_matrix_action_energy {m d : ℕ} (R : Matrix (Fin m) (Fin d) ℝ) (x : Vec d) :
    ‖euclideanOperator R (WithLp.toLp 2 x)‖^2 = ∑ r, (R *ᵥ x) r^2 := by
  rw [euclidean_operator_apply,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs,PiLp.toLp_apply]

theorem truncated_matrix_score_series {Ω : Type*} [mΩ : MeasurableSpace Ω] {m d : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (R : ℕ → Ω → Matrix (Fin m) (Fin d) ℝ) (v : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ)
    (hRm : ∀ t r j, StronglyMeasurable[ℱ 0] (fun ω => R t ω r j))
    (hvm : ∀ n j, Measurable[ℱ n] (fun ω => v n ω j))
    (hw : ∀ i, StronglyMeasurable[ℱ (i+1)] (w i))
    (hmean : ∀ i, μ[w i | ℱ i] =ᵐ[μ] fun _ => 0)
    (variance L H D C K : ℝ) (hv : 0 < variance) (hL : 1 ≤ L) (hH : L ≤ H)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hvar : ∀ i, μ[fun ω => w i ω*w i ω | ℱ i] =ᵐ[μ] fun _ => variance)
    (hRn : ∀ t ω, ‖euclideanOperator (R t ω)‖ ≤ K/(L+t)) :
    let E := fun n : ℕ => C*(D+Real.log (1+(n:ℝ)/H))
    let f := fun t ω => ‖euclideanOperator (R t ω)
      (WithLp.toLp 2 (∑ j ∈ Finset.range t, w j ω • energyTruncation v E j ω))‖^2
    (∀ᵐ ω ∂μ, Summable (fun t => f t ω)) ∧
    Integrable (fun ω => ∑' t, f t ω) μ ∧
    μ[fun ω => ∑' t, f t ω | ℱ 0] ≤ᵐ[μ]
      fun _ => 2*(m:ℝ)*variance*K^2*C*(D+1)/L := by
  let E := fun n : ℕ => C*(D+Real.log (1+(n:ℝ)/H))
  have hHp : 0 < H := by linarith
  have hE0 : 0 ≤ E 0 := by simp only [E,Nat.cast_zero,zero_div,add_zero,Real.log_one]; positivity
  have hE : Monotone E := by
    intro i j hij
    apply mul_le_mul_of_nonneg_left _ hC
    apply add_le_add_left
    apply Real.log_le_log (by positivity)
    apply add_le_add_left
    exact div_le_div_of_nonneg_right (by exact_mod_cast hij) hHp.le
  have hbar (n : ℕ) (j : Fin d) : StronglyMeasurable[ℱ n]
      (fun ω => energyTruncation v E n ω j) :=
    (energy_truncation_predictable ℱ v E hvm n j).stronglyMeasurable
  have hb (n : ℕ) : ∃ B, ∀ ω, ‖WithLp.toLp 2 (energyTruncation v E n ω)‖ ≤ B :=
    ⟨Real.sqrt (E (n+1)),fun ω => energy_truncation_norm_bound v E hE0 hE n ω⟩
  have hprefix (t : ℕ) (ω : Ω) :
      (∑ i ∈ Finset.range t, ‖WithLp.toLp 2 (energyTruncation v E i ω)‖^2) ≤
      C*(D+Real.log (1+(t:ℝ)/H)) := by
    have hh := energy_truncation_prefix_bound v E hE0 hE t ω
    simpa only [energyPrefix,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,PiLp.toLp_apply,E] using hh
  simpa only [real_matrix_action_energy] using actual_matrix_score_series μ ℱ R (energyTruncation v E) w hRm hbar hb hw hmean
    variance L H D C K hv hL hH hD hC hK hvar hRn hprefix

end GramCov
