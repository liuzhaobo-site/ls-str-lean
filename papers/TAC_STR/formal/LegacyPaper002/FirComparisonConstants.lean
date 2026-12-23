import LegacyPaper002.FirStoppedComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
open Matrix Polynomial Set Filter
open scoped Topology
namespace Paper002.Moment

theorem fir_comparison_parameters {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (D : FirFilterData b hB) :
    ∃ δ ρ c κ : ℝ, 0 < δ ∧ δ ≤ D.radius ∧ D.decay^2 < ρ ∧ ρ < 1 ∧
      0 < c ∧ c ≤ 1/4 ∧ c ≤ (1-ρ)/32 ∧ 0 ≤ κ ∧ κ < 1 ∧ D.contraction < κ ∧
      (D.coefficientC^2/(1-D.decay^2/ρ))*δ^2/(1-ρ) ≤ 1/4 := by
  let ρ := (D.decay^2+1)/2
  have hρ : D.decay^2 < ρ := by dsimp [ρ];nlinarith [D.decay_pos,D.decay_lt_one]
  have hρ1 : ρ < 1 := by dsimp [ρ];nlinarith [D.decay_pos,D.decay_lt_one]
  have hρ0 : 0 < ρ := (sq_nonneg D.decay).trans_lt hρ
  let W := D.coefficientC^2/(1-D.decay^2/ρ)
  have hW : 0 ≤ W := div_nonneg (sq_nonneg _) (sub_nonneg.mpr ((div_le_one hρ0).mpr hρ.le))
  let d := Real.sqrt ((1-ρ)/(4*(W+1)))
  have hd : 0 < d := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hρ1) (by positivity))
  let δ := min D.radius d
  have hδ : 0 < δ := lt_min D.radius_pos hd
  have hδd : δ ≤ d := min_le_right _ _
  have hdsq : δ^2 ≤ (1-ρ)/(4*(W+1)) := by
    have h := pow_le_pow_left₀ hδ.le hδd 2
    rwa [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hρ1.le) (by positivity))] at h
  have hscale := (le_div_iff₀ (by positivity : 0 < 4*(W+1))).mp hdsq
  have hs : W*δ^2/(1-ρ) ≤ 1/4 := by
    apply (div_le_iff₀ (sub_pos.mpr hρ1)).mpr
    nlinarith [sq_nonneg δ]
  let c := min (1/4:ℝ) ((1-ρ)/32)
  have hc : 0 < c := lt_min (by norm_num) (div_pos (sub_pos.mpr hρ1) (by norm_num))
  let κ := (D.contraction+1)/2
  have hκ : 0 ≤ κ := by dsimp [κ];linarith [D.contraction_pos]
  have hκ1 : κ < 1 := by dsimp [κ];linarith [D.contraction_lt_one]
  have hκD : D.contraction < κ := by dsimp [κ];linarith [D.contraction_lt_one]
  exact ⟨δ,ρ,c,κ,hδ,min_le_left _ _,hρ,hρ1,hc,min_le_left _ _,min_le_right _ _,hκ,hκ1,hκD,hs⟩

theorem comparison_large_information (κ κ₀ C C₀ Dt a : ℝ)
    (hκ₀ : κ₀ < κ) (hκ1 : κ < 1) (ha : 0 < a) (ha2 : a < 1/2)
    (hDt : 0 < Dt) (d : ℕ) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ Dt ≤ L₀ ∧ ∀ L ≥ L₀,
      C₀*Dt^(1/2-a)*L^(a-1) ≤ κ-κ₀ ∧
      C^2/(1-κ)+C^2/(1-κ)^2*((2*Dt^(1-2*a)/(1-2*a))*d*L^(-(1-2*a))) ≤ L/4 := by
  let E₀ := C^2/(1-κ)+C^2/(1-κ)^2*((2*Dt^(1-2*a)/(1-2*a))*d)
  have hpow : Tendsto (fun L : ℝ => C₀*Dt^(1/2-a)*L^(a-1)) atTop (𝓝 0) := by
    have he : a-1= -(1-a) := by ring
    simpa only [he,mul_zero] using (tendsto_rpow_neg_atTop (by linarith : 0 < 1-a)).const_mul (C₀*Dt^(1/2-a))
  have hb : ∀ᶠ L : ℝ in atTop, C₀*Dt^(1/2-a)*L^(a-1) ≤ κ-κ₀ :=
    hpow.eventually (eventually_le_nhds (sub_pos.mpr hκ₀))
  obtain ⟨L₁,hL₁⟩ := eventually_atTop.mp hb
  let L₀ := max 1 (max Dt (max L₁ (4*E₀)))
  have h1 : (1:ℝ) ≤ L₀ := le_max_left _ _
  have hD : Dt ≤ L₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hL₁₀ : L₁ ≤ L₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hE₀ : 4*E₀ ≤ L₀ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨L₀,lt_of_lt_of_le zero_lt_one h1,hD,?_⟩
  intro L hL
  refine ⟨hL₁ L (hL₁₀.trans hL),?_⟩
  have hL1 : 1 ≤ L := h1.trans hL
  have hp : L^(-(1-2*a)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hc : 0 ≤ C^2/(1-κ)^2*((2*Dt^(1-2*a)/(1-2*a))*d) :=
    mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (div_nonneg (by positivity) (by linarith)) (Nat.cast_nonneg d))
  have hh := mul_le_mul_of_nonneg_left hp hc
  have ht : E₀ ≤ L/4 := by linarith [hE₀.trans hL]
  dsimp [E₀] at ht
  nlinarith

end Paper002.Moment
