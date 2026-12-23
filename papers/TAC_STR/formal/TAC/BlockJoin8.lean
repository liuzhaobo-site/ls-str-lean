import TAC.Blocks8
import TAC.Arx
namespace TAC.Blocks
open Real MeasureTheory Filter GramCov.BlockLower
open scoped ProbabilityTheory
set_option maxHeartbeats 1000000

-- main.tex 412–416, 487–490. Convert the dyadic clock to the original floor.
theorem clock (L a b D S : ℝ) (ha : 0 < a) (hb : 0 < b) (hL : 0 ≤ L)
    (hd : D ≤ b*L) (hs : 0 ≤ S) (T : ℕ)
    (h : b*log (1+T/exp L)-D ≤ a⁻¹*S) :
    min (1/3) (a*b)* (⌊L+log (1+(T:ℝ))⌋₊:ℝ) ≤ L+S := by
  have hx : log (1+(T:ℝ)) ≤ L+log (1+T/exp L) := by
    conv_rhs => lhs; rw [← log_exp L]
    rw [← log_mul (exp_pos L).ne' (by positivity)]
    apply log_le_log (by positivity)
    rw [mul_add,mul_one,mul_div_cancel₀ _ (exp_pos L).ne']
    linarith [one_le_exp hL]
  have hf := Nat.floor_le (add_nonneg hL (log_nonneg (show 1 ≤ 1+(T:ℝ) by simp)))
  have hu : (⌊L+log (1+(T:ℝ))⌋₊:ℝ) ≤ 3*L + (a*b)⁻¹*S := by
    apply le_of_mul_le_mul_left _ hb
    rw [mul_add b,mul_inv,← mul_assoc b (a⁻¹*b⁻¹),mul_left_comm b (a⁻¹), mul_inv_cancel₀ hb.ne',mul_one]
    linarith [mul_le_mul_of_nonneg_left hf hb.le,mul_le_mul_of_nonneg_left hx hb.le]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  rw [mul_add]
  apply add_le_add
  · linarith [mul_le_mul_of_nonneg_right (min_le_left (1/3:ℝ) (a*b)) hL]
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
      (by rw [mul_inv_cancel_left₀ (by positivity)])

-- main.tex 380–385, 487–490. Use exactly the same event for all stopped horizons.
theorem stopped_lower {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p K B a : ℝ) (hp : 1 < p) (hk : 2*K ≤ B^(p-1))
    (hb : 0 < B) (ha : 0 < a) :
    let b := (1/4)/Real.log 2
    let c := min (1/3) (a*b)
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (F : Filtration ℕ m) (N : ℕ) (L : ℝ)
      (W Y : ℕ → Ω → ℝ),
      0 < N → 0 ≤ L → (N:ℝ) ≤ 2*exp L → R+1/2+b*log (1+2) ≤ b*L →
      (∀ j, Measurable[F (dyadicTime N (j+1))] (Y j)) →
      (∀ j ω, 0 ≤ Y j ω) →
      (∀ j, Integrable (Y j) μ) →
      (∀ j, Integrable (fun ω => Y j ω ^ p) μ) →
      (∀ j, ∀ᵐ ω ∂μ, 1 ≤ μ[Y j | F (dyadicTime N j)] ω) →
      (∀ j, ∀ᵐ ω ∂μ, μ[fun x => Y j x ^ p | F (dyadicTime N j)] ω ≤ K) →
      (∀ j ω, a * Y j ω ≤ blockMass (fun t => if N ≤ t then (W t ω)^2 else 0) N j) →
      ∃ E : Set Ω, MeasurableSet E ∧
        (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤ 1/8) ∧
        ∀ ω ∉ E, ∀ T : ℕ,
        let ℓ := (⌊L+log (1+(T:ℝ))⌋₊:ℝ)
        let I := (Finset.range T).filter (fun i => N ≤ i)
        ∀ (Z X : ℕ → ℝ) (C D δ : ℝ), 4*δ^2*D ≤ c →
        (∀ i ∈ I, |W i ω| ≤ C*|Z i| + δ*X i) →
        (∑ i ∈ I, (X i)^2) ≤ D*ℓ →
        c/2*ℓ ≤ L + 2*C^2*∑ i ∈ Finset.range T, (Z i)^2 := by
  intro b c
  obtain ⟨R,hr,hu⟩ := lower μ hp hk hb ha
  refine ⟨R,hr,?_⟩
  intro F N L W Y hn hl hN hd hm hy hi hj h1 h2 h3
  obtain ⟨E,he,hpr,h⟩ := hu F N (exp L) W Y hn (exp_pos _) hN hm hy hi hj h1 h2 h3
  refine ⟨E,he,hpr,?_⟩
  intro ω hω T ℓ I Z X C D δ hs hx hx'
  have hh := clock L a b _ _ ha (by unfold b; positivity) hl hd
    (Finset.sum_nonneg fun i _ => by split <;> positivity) T (h ω hω T)
  rw [← Finset.sum_filter] at hh
  exact (Arx.cumulative_noise I (fun i => W i ω) Z X c C D L ℓ δ (by unfold ℓ; positivity)
    hh hx hx' hs).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _))
      (by positivity)))
end TAC.Blocks
