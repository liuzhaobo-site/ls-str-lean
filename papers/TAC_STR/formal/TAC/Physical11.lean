import TAC.Mixed11
import TAC.Envelope10
namespace TAC
open Paper002 Paper002.Moment.BurstWindow Matrix Finset
open scoped MatrixOrder
set_option maxHeartbeats 1600000
variable (p q : ℕ) (θ : Vec (p+(q+1)))

noncomputable def clean11 (s : ClosedState p q) (c r w : ℕ → ℝ) (j : ℕ) :=
  closedTrajectory p q θ s r w j - perturb11 p q θ c (closedResidual p q θ s r w) j

noncomputable def response11 (c : ℕ → ℝ) (x : Vec (p+(q+1))) (n : ℕ) :=
  PowerSeries.coeff n (PowerSeries.mk c *
    ((symbolMap p q θ x - impulseInputPolynomial p q x : Polynomial ℝ) : PowerSeries ℝ))

-- main.tex 288–300, 358–366. Removing d leaves the ideal trajectory and filtered noise.
theorem clean_projection (s : ClosedState p q) (hg : θ (Fin.natAdd p 0) ≠ 0)
    (c r w : ℕ → ℝ) (hi : (impulseInputPolynomial p q θ : PowerSeries ℝ)*PowerSeries.mk c=1)
    (v : Vec (p+(q+1))) (n : ℕ) :
    v ⬝ᵥ clean11 p q θ s c r w n = v ⬝ᵥ ideal9 p q θ s r n +
      PowerSeries.coeff n (PowerSeries.mk (response11 p q θ c v) * PowerSeries.mk w) := by
  have he : PowerSeries.mk (response11 p q θ c v) = PowerSeries.mk c *
    ((symbolMap p q θ v - impulseInputPolynomial p q v : Polynomial ℝ) : PowerSeries ℝ) := by
    ext j
    simp [response11]
  have h := congrArg (fun a => PowerSeries.mk c * a) (arx_transfer p q θ v s hg r w)
  dsimp only at h
  rw [← mul_assoc,mul_comm (PowerSeries.mk c),hi,one_mul,mul_add,
    ← mul_assoc,← mul_assoc (PowerSeries.mk c)] at h
  have h3 := congrArg (PowerSeries.coeff n) h
  simp only [PowerSeries.coeff_mk,sub_dotProduct,map_add] at h3
  have hT : (1-impulseOutputPolynomial p q θ)*impulseInputPolynomial p q v +
      impulseInputPolynomial p q θ*impulseOutputPolynomial p q v = symbolMap p q θ v := by
    simp [symbolMap]
  rw [hT] at h3
  unfold clean11 ideal9
  rw [dotProduct_sub,perturb_projection,he,dotProduct_comm v,dotProduct_comm v]
  linarith only [h3]

-- main.tex 341, 358–376. A single deterministic constant works across all restart states.
theorem physical_budget (hg : θ (Fin.natAdd p 0) ≠ 0) (c : ℕ → ℝ)
    (hc : Summable fun j => |c j|) (hi : (impulseInputPolynomial p q θ : PowerSeries ℝ)*PowerSeries.mk c=1)
    (σ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ClosedState p q), s.1.2.PosDef →
    ∀ (r w : ℕ → ℝ) (L N : ℕ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
    |∑ j ∈ range N, (w j^2-σ^2)| ≤ δ^2*((L:ℝ)+N) →
    let v := clean11 p q θ s c r w
    (∑ j ∈ range N, vecMulVec (v j) (v j)) ≤ K • comparison9 p q θ s r L N := by
  obtain ⟨J,hJ,hj⟩ := impulse_envelope p q θ c hc
  obtain ⟨B,_,hb⟩ := noise_envelope p q θ
  refine ⟨2+2*(1+σ^2)*J,by positivity,?_⟩
  intro s hs r w L N δ hd hd1 hw v
  have hu : ∑ j ∈ range N, w j^2 ≤ (1+σ^2)*((L:ℝ)+N) := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hw
    have h := pow_le_pow_left₀ hd hd1 2
    linarith only [le_trans (le_abs_self _) hw,
      mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (L:ℝ)+N),mul_nonneg (sq_nonneg σ) (Nat.cast_nonneg L)]
  exact filter_budget _ (comparison_pos p q θ s hs r L N) N v (ideal9 p q θ s r) w
    (response11 p q θ c) L J (1+σ^2) hJ (by positivity) hu
    (fun x => (hj s hs r L N x).1) (fun x => (hb s hs r L N x).2)
    (fun x => (hj s hs r L N x).2) (fun x j _ => clean_projection p q θ s hg c r w hi x j)
end TAC
