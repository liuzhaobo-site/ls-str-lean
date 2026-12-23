import TAC.Exit11
namespace TAC
open Paper002 Paper002.Moment.BurstWindow Matrix Finset MeasureTheory Filter
open scoped ProbabilityTheory
set_option maxHeartbeats 2000000
-- main.tex 308–313, 562–577. Choose the radius only after all comparison constants.
theorem radius11 (a b g H K C σ : ℝ)
    (ha : 0<a) (hb : 0<b) (hg : 0<g) (hH : 0<H) (hK : 0<K) (hc : 0≤C) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ a ∧ δ ≤ b ∧ δ ≤ g ∧ H*δ ≤ 1/2 ∧
      K*δ^2 < 1/4 ∧ K*δ < 1/2 ∧ K*δ^4 ≤ 1/2 ∧ 2*δ^3*((1+C)*σ^2) ≤ 1/4 := by
  let W := (1+C)*σ^2
  have hW : 0 ≤ W := by unfold W; positivity
  let δ := min (min a b) (min g (1/(8*(1+H+K+W))))
  have hd : 0 < δ := by unfold δ; positivity
  have hh := (le_div_iff₀ (by positivity : 0 < 8*(1+H+K+W))).mp
    (show δ ≤ 1/(8*(1+H+K+W)) from (min_le_right _ _).trans (min_le_right _ _))
  have h1 := mul_pos hd hH
  have h2 := mul_pos hd hK
  have h3 := mul_nonneg hd.le hW
  have hu : δ ≤ 1 := by linarith
  have ht (i : ℕ) (hi : i ≠ 0) := pow_le_of_le_one hd.le hu hi
  refine ⟨δ,hd,hu,(min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _),by linarith,?_,by linarith,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left (ht 2 (by decide)) hK.le]
  · linarith [mul_le_mul_of_nonneg_left (ht 4 (by decide)) hK.le]
  · change 2*δ^3*W ≤ _
    linarith [mul_le_mul_of_nonneg_right (ht 3 (by decide)) hW]

-- main.tex 196–206. Intersect with the known entry test before transferring to the global argument.
theorem restrict11 {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ m) (n : ℕ) (I E : Set Ω) (hi : MeasurableSet[F n] I) (he : MeasurableSet E)
    (hp : ∀ᵐ x ∂μ, 1/2 ≤ μ[E.indicator (fun _ => (1:ℝ)) | F n] x) :
    ∀ᵐ x ∂μ, x ∈ I → 1/2 ≤ μ[(I ∩ E).indicator (fun _ => (1:ℝ)) | F n] x := by
  have heq : (I ∩ E).indicator (fun _ => (1:ℝ)) = I.indicator (E.indicator (fun _ => (1:ℝ))) := by
    ext x
    by_cases a : x ∈ I <;> by_cases b : x ∈ E <;> simp [a,b]
  rw [heq]
  filter_upwards [hp,condExp_indicator ((integrable_const (μ:=μ) (1:ℝ)).indicator he) hi] with x h hx
  intro hI
  rw [hx,Set.indicator_of_mem hI]
  exact h
end TAC
