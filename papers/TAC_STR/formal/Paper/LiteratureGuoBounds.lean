import Paper.SourceUniformLS
import Paper.TrackingReverse
import Paper.BurstMomentOrder
import LegacyPaper002.GenuineNoise
import Paper.LiteratureGuoDeterminant
import LegacyPaper002.GuoRegularizedStatement

set_option autoImplicit false
set_option maxHeartbeats 5000000
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.LiteratureGuo
universe u
open GramCov.RLS

-- Source: latex/main.tex:253-261. Deterministic moment localization, actual RLS, and arbitrary error probability.
theorem ae_actual_ls_log_determinant_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (d : ℕ) (truth : Vec d)
    (F : Filtration ℕ mΩ) (φ : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ)
    (v s K : ℝ) (hv : 0 < v) (hs : 2 < s) (hs4 : s ≤ 4)
    (hφ : ∀ n, Measurable[F n] (φ n))
    (hw : ∀ n, Measurable[F (n+1)] (w n))
    (hmean : ∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0)
    (hvariance : ∀ n, μ[(fun ω => w n ω ^ 2) | F n] =ᵐ[μ] fun _ => v)
    (hhigh : ∀ n, Paper002.positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w n ω| ^ s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K) :
    let M := fun n ω => information (1 : Mat d) (fun j => φ j ω) n
    let θ := fun n ω => estimates (1 : Mat d) (fun j => φ j ω)
      (fun j => φ j ω ⬝ᵥ truth + w j ω) 0 n
    let e := fun n ω => φ n ω ⬝ᵥ truth - φ n ω ⬝ᵥ θ n ω
    let h := fun n ω => leverage (M n ω) (φ n ω)
    let V := fun n ω => energy (M n ω) (θ n ω - truth)
    ∀ᵐ ω ∂μ, ∃ R : ℕ, ∀ n : ℕ,
      V n ω + (∑ j ∈ Finset.range n, e j ω ^ 2 / (1 + h j ω)) ≤
        (2*(v+1)) * (V 0 ω + Real.log (M n ω).det) + (R:ℝ) := by
  intro M θ e h V
  have hMa (n : ℕ) : Measurable[F n] (M n) :=
    information_adapted_initial F (fun _ => (1 : Mat d)) φ measurable_const hφ n
  have hya (n : ℕ) : Measurable[F (n+1)] (fun ω => φ n ω ⬝ᵥ truth + w n ω) :=
    ((@GramCov.measurable_dot_product Ω (F n) d (φ n) (fun _ => truth) (hφ n) measurable_const).mono
      (F.mono (Nat.le_succ n)) le_rfl).add (hw n)
  have hθa (n : ℕ) : Measurable[F n] (θ n) :=
    estimates_adapted_initial F (fun _ => (1 : Mat d)) φ _ (fun _ => 0)
      measurable_const measurable_const hφ hya n
  have hea (n : ℕ) : Measurable[F n] (e n) :=
    (@GramCov.measurable_dot_product Ω (F n) d _ _ (hφ n) measurable_const).sub
      (@GramCov.measurable_dot_product Ω (F n) d _ _ (hφ n) (hθa n))
  have hha (n : ℕ) : Measurable[F n] (h n) :=
    @GramCov.measurable_dot_product Ω (F n) d _ _ (hφ n)
      (@GramCov.measurable_matrix_mulVec Ω (F n) d _ _
        ((GramCov.measurable_matrix_inverse d).comp (hMa n)) (hφ n))
  have hVa (n : ℕ) : Measurable (V n) :=
    (@GramCov.measurable_dot_product Ω (F n) d _ _ ((hθa n).sub measurable_const)
      (@GramCov.measurable_matrix_mulVec Ω (F n) d _ _ (hMa n)
        ((hθa n).sub measurable_const))).mono (F.le n) le_rfl
  have hes (n : ℕ) : Measurable (fun ω => ∑ j ∈ Finset.range n, e j ω ^ 2 / (1 + h j ω)) :=
    Finset.measurable_sum _ fun j _ =>
      ((hea j).mono (F.le j) le_rfl).pow_const 2 |>.div
        (measurable_const.add ((hha j).mono (F.le j) le_rfl))
  apply GramCov.TrackingEquivalence.ae_exists_uniform_bound (F 0) μ (F.le 0)
    (fun n ω => V n ω + ∑ j ∈ Finset.range n, e j ω^2/(1+h j ω))
    (fun n ω => (2*(v+1))*(V 0 ω+Real.log (M n ω).det))
  · intro n
    exact (hVa n).add (hes n)
  · intro n
    exact measurable_const.mul ((hVa 0).add
      ((continuous_id.matrix_det.measurable.comp ((hMa n).mono (F.le n) le_rfl)).log))
  · intro η hη
    obtain ⟨R,hR,hprob⟩ := actual_ls_uniform_coefficient μ v s K η hv hs hs4 hη
    refine ⟨(2*(v+1))*R, mul_nonneg (by positivity) hR, ?_⟩
    have hp := hprob d truth F (fun _ => (1 : Mat d)) (fun _ => 0) φ w
      (fun _ => Matrix.PosDef.one) measurable_const measurable_const hφ hw hmean hvariance hhigh
    dsimp only at hp
    have hsets : {ω | ∀ n : ℕ,
        V n ω+(∑ j∈Finset.range n,e j ω^2/(1+h j ω)) ≤
          (2*(v+1))*(V 0 ω+R+Real.log ((M n ω).det/(1:Mat d).det))} =
        {ω | ∀ n : ℕ,V n ω+(∑ j∈Finset.range n,e j ω^2/(1+h j ω)) ≤
          (2*(v+1))*(V 0 ω+Real.log (M n ω).det)+(2*(v+1))*R} := by
      ext ω
      simp only [Set.mem_setOf_eq, Matrix.det_one, div_one]
      apply forall_congr'
      intro n
      ring_nf
    rw [hsets] at hp
    exact hp


-- Source: latex/main.tex:156-166,253-261. The conditional high moment bound may be random.
theorem ae_actual_ls_log_determinant_bound_random {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (d : ℕ) (truth : Vec d)
    (F : Filtration ℕ mΩ) (φ : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ)
    (σ ν : ℝ) (hσ : 0 < σ^2) (hν : 2 < ν)
    (hφ : ∀ n, Measurable[F n] (φ n))
    (hw : ∀ n, Measurable[F (n+1)] (w n))
    (hmean : ∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0)
    (hvariance : ∀ n, Paper002.positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (w n ω^2)) =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      Paper002.positiveConditionalMoment (F n) μ
        (fun x => ENNReal.ofReal (|w n x|^ν)) ω ≤ ENNReal.ofReal K) :
    let M := fun n ω => information (1 : Mat d) (fun j => φ j ω) n
    let θ := fun n ω => estimates (1 : Mat d) (fun j => φ j ω)
      (fun j => φ j ω ⬝ᵥ truth + w j ω) 0 n
    let e := fun n ω => φ n ω ⬝ᵥ truth - φ n ω ⬝ᵥ θ n ω
    let h := fun n ω => leverage (M n ω) (φ n ω)
    let V := fun n ω => energy (M n ω) (θ n ω - truth)
    ∀ᵐ ω ∂μ, ∃ R : ℕ, ∀ n : ℕ,
      V n ω + (∑ j ∈ Finset.range n, e j ω ^ 2 / (1 + h j ω)) ≤
        (2*(σ^2+1)) * (V 0 ω + Real.log (M n ω).det) + (R:ℝ) := by
  intro M θ e h V
  obtain ⟨s,hs,hsν,hs3⟩ := Paper002.admissible_moment_order ν hν
  have hhighs := Paper002.Moment.BurstWindow.lower_conditional_moment_envelope F w hw s ν
    (by linarith) hsν.le hhigh
  have hcover := Paper002.moment_localization_cover μ F w s hhighs
  have hwg (n : ℕ) : Measurable (w n) := (hw n).mono (F.le (n+1)) le_rfl
  have hi (n : ℕ) := Paper002.Moment.GenuineNoise.genuine_variance_integrable μ F (w n) (hwg n) n σ (hvariance n)
  have hv (n : ℕ) : μ[(fun ω => w n ω^2)|F n] =ᵐ[μ] fun _ => σ^2 :=
    Paper002.positive_constant_to_condExp (F n) μ (F.le n) _ ((hwg n).pow_const 2)
      (hi n).2 (ae_of_all μ fun _ => sq_nonneg _) _ (sq_nonneg _) (hvariance n)
  letI : IsProbabilityMeasure (Paper002.signPathMeasure σ) := Paper002.sign_path_probability σ
  let ρ := μ.prod (Paper002.signPathMeasure σ)
  let H := Paper002.productFiltration F Paper002.signFiltration
  let Φ : ℕ → Ω × (ℕ → ℝ) → Vec d := fun n z => φ n z.1
  let W : ℕ → ℕ → Ω × (ℕ → ℝ) → ℝ := fun m =>
    Paper002.continuedNoise μ F w s 0 (ENNReal.ofReal (m:ℝ))
  have hΦ (n : ℕ) : Measurable[H n] (Φ n) := (hφ n).comp measurable_fst
  have hW (m n : ℕ) : Measurable[H (n+1)] (W m n) :=
    Paper002.continued_noise_adapted μ F w hw s 0 (ENNReal.ofReal (m:ℝ)) n
  have hbounds (m : ℕ) : ∀ᵐ z ∂ρ, ∃ R : ℕ, ∀ n : ℕ,
      energy (information (1:Mat d) (fun j => Φ j z) n)
        (estimates (1:Mat d) (fun j => Φ j z)
          (fun j => Φ j z ⬝ᵥ truth + W m j z) 0 n - truth) +
        (∑ j∈Finset.range n,
          (Φ j z ⬝ᵥ truth - Φ j z ⬝ᵥ estimates (1:Mat d) (fun k => Φ k z)
            (fun k => Φ k z ⬝ᵥ truth + W m k z) 0 j)^2 /
            (1+leverage (information (1:Mat d) (fun k => Φ k z) j) (Φ j z))) ≤
      (2*(σ^2+1)) *
        (energy (1:Mat d) (0-truth) + Real.log (information (1:Mat d) (fun j => Φ j z) n).det) + (R:ℝ) := by
    obtain ⟨hm,hv',hh⟩ := Paper002.continued_noise_moments μ F w hwg
      (fun n => (hi n).1) (fun n => (hi n).2) σ s hmean hv 0 (ENNReal.ofReal (m:ℝ))
    have hhm (n : ℕ) : Paper002.positiveConditionalMoment (H n) ρ
        (fun z => ENNReal.ofReal (|W m n z|^s)) ≤ᵐ[ρ]
          fun _ => ENNReal.ofReal (max (m:ℝ) (|σ|^s)) := by
      simpa only [ENNReal.ofReal_max] using hh n (Nat.zero_le n)
    have hg := ae_actual_ls_log_determinant_bound ρ d truth H Φ (W m) (σ^2) s
      (max (m:ℝ) (|σ|^s)) hσ hs (by linarith) hΦ (hW m) hm hv' hhm
    simpa only [information, estimates, Finset.sum_range_zero, add_zero] using hg
  have hfub (m : ℕ) := Measure.ae_ae_of_ae_prod (hbounds m)
  filter_upwards [hcover, ae_all_iff.mpr hfub] with ω hcover hω
  obtain ⟨m,hm⟩ := hcover
  obtain ⟨ξ,hξ⟩ := (hω m).exists
  have hWeq : (fun j => W m j (ω,ξ)) = fun j => w j ω := by
    funext j
    exact Paper002.replacement_on_localization
      (fun (n:ℕ) (z:Ω×(ℕ→ℝ)) => w n z.1) (fun n z => z.2 n)
      (fun n z => Paper002.positiveConditionalMoment (F n) μ
        (fun x => ENNReal.ofReal (|w n x|^s)) z.1) 0 (ENNReal.ofReal (m:ℝ)) (ω,ξ) hm j
  have hWpoint (j : ℕ) : W m j (ω,ξ) = w j ω := congrFun hWeq j
  simp_rw [hWpoint] at hξ
  simpa only [Φ, M, θ, e, h, V, information, estimates, Finset.sum_range_zero, add_zero] using hξ


-- Source: latex/main.tex:257-261, equation (4.2). The logarithm includes exp(1), including zero regressors.
theorem regularized_guo_prefix_rates {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (d : ℕ) (truth : Vec d)
    (F : Filtration ℕ mΩ) (φ : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ)
    (σ ν : ℝ) (hσ : 0 < σ^2) (hν : 2 < ν)
    (hφ : ∀ n, Measurable[F n] (φ n))
    (hw : ∀ n, Measurable[F (n+1)] (w n))
    (hmean : ∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0)
    (hvariance : ∀ n, Paper002.positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (w n ω^2)) =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      Paper002.positiveConditionalMoment (F n) μ
        (fun x => ENNReal.ofReal (|w n x|^ν)) ω ≤ ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ,
      let v := fun n => φ n ω
      let e := fun n => estimates (1 : Mat d) v (fun j => v j ⬝ᵥtruth+w j ω) 0 n-truth
      ((fun n => ∑ j ∈ Finset.range n, (v j ⬝ᵥe j)^2 /
        (1+leverage (information 1 v j) (v j))) =O[atTop]
          (fun n => Real.log (Real.exp 1+Paper002.regressorEnergy v n))) ∧
      ((fun n => energy (information 1 v n) (e n)) =O[atTop]
        (fun n => Real.log (Real.exp 1+Paper002.regressorEnergy v n))) := by
  have hb := ae_actual_ls_log_determinant_bound_random μ d truth F φ w σ ν hσ hν
    hφ hw hmean hvariance hhigh
  filter_upwards [hb] with ω hb
  obtain ⟨R,hR⟩ := hb
  let v := fun n => φ n ω
  let e := fun n => estimates (1 : Mat d) v (fun j => v j ⬝ᵥtruth+w j ω) 0 n-truth
  let V := fun n => energy (information 1 v n) (e n)
  let a := fun j => (v j ⬝ᵥe j)^2/(1+leverage (information 1 v j) (v j))
  let g := fun n => Real.log (Real.exp 1+Paper002.regressorEnergy v n)
  let C := 2*(σ^2+1)*(|V 0|+(d:ℝ))+(R:ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hgone (n : ℕ) : 1 ≤ g n :=
    Paper002.Moment.FirStoppedScore.log_energy_one v n
  have ha (j : ℕ) : 0 ≤ a j :=
    div_nonneg (sq_nonneg _) (denominator_positive _ _ (information_positive_all _ _ Matrix.PosDef.one j)).le
  have hV (n : ℕ) : 0 ≤ V n :=
    (information_positive_all (1:Mat d) v Matrix.PosDef.one n).posSemidef.2 _
  have hlog (n : ℕ) : Real.log (information (1:Mat d) v n).det ≤ (d:ℝ)*g n := by
    have hr : 0 < Paper002.regressorEnergy v n := by
      apply zero_lt_one.trans_le
      dsimp [Paper002.regressorEnergy]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hreg : Real.log (Paper002.regressorEnergy v n) ≤ g n :=
      Real.log_le_log hr (by linarith [Real.exp_pos 1])
    exact (Paper002.LiteratureGuo.identity_information_log_bound v n).trans
      (mul_le_mul_of_nonneg_left hreg (Nat.cast_nonneg d))
  have hbound (n : ℕ) : V n + ∑ j∈Finset.range n,a j ≤ C*g n := by
    have hraw := hR n
    change V n + (∑ j∈Finset.range n,
      (v j ⬝ᵥtruth - v j ⬝ᵥ estimates (1:Mat d) v (fun j => v j ⬝ᵥtruth+w j ω) 0 j)^2 /
        (1+leverage (information 1 v j) (v j))) ≤
      2*(σ^2+1)*(V 0+Real.log (information (1:Mat d) v n).det)+(R:ℝ) at hraw
    have hesq (j : ℕ) :
        (v j ⬝ᵥtruth-v j ⬝ᵥestimates (1:Mat d) v (fun j=>v j ⬝ᵥtruth+w j ω) 0 j)^2 =
          (v j ⬝ᵥe j)^2 := by
      dsimp only [e]
      rw [dotProduct_sub]
      ring
    simp_rw [hesq] at hraw
    have habs := mul_le_mul_of_nonneg_right (hgone n) (abs_nonneg (V 0))
    have hnat := mul_le_mul_of_nonneg_right (hgone n) (Nat.cast_nonneg R : (0:ℝ)≤R)
    have hlogn := hlog n
    have hzero := le_abs_self (V 0)
    dsimp only [C]
    nlinarith only [hraw,habs,hnat,hlogn,hzero,hσ]
  constructor
  · apply IsBigO.of_bound C
    apply Eventually.of_forall
    intro n
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => ha j),
      Real.norm_of_nonneg (zero_le_one.trans (hgone n))]
    exact (le_add_of_nonneg_left (hV n)).trans (hbound n)
  · apply IsBigO.of_bound C
    apply Eventually.of_forall
    intro n
    rw [Real.norm_of_nonneg (hV n), Real.norm_of_nonneg (zero_le_one.trans (hgone n))]
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => ha j)).trans (hbound n)


-- Source: latex/main.tex:257-261. Exact Paper002 RLS interface, proved locally without a literature premise.
theorem guo_regularized_bounds : Paper002.Moment.GuoGlobal.GuoRegularizedLSBounds.{u} := by
  intro d Ω mΩ μ hprob F φ w truth σ ν hd hσ hν hφ hw hmean hvariance hhigh
  have hre (v : ℕ → Vec d) (y : ℕ → ℝ) (n : ℕ) :
      estimates (1 : Mat d) v y 0 n = Paper002.estimates (1 : Mat d) v y 0 n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [estimates, Paper002.estimates, ih]
      rfl
  have hg := regularized_guo_prefix_rates μ d truth F φ w σ ν hσ hν hφ hw hmean hvariance hhigh
  dsimp only at hg ⊢
  simpa only [hre] using hg

end GramCov.LiteratureGuo



