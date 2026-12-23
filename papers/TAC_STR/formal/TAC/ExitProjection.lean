import TAC.ArxNext
import Paper.FIRGain
namespace TAC
open Paper002 Matrix MeasureTheory Filter
open scoped ProbabilityTheory
set_option maxHeartbeats 1500000
variable {d : ℕ}

-- main.tex 568–575. Use the maximizing direction without a square root.
theorem exit_projection (M : Mat d) (φ : Vec d) (hM : M.PosDef)
    (C δ : ℝ) (hp : 0 < leverage M φ)
    (h : ∀ v : Vec d, (v ⬝ᵥ φ)^2 ≤
      C * (δ^2 + δ^4 * leverage M φ) * energy M v) :
    leverage M φ ≤ C * (δ^2 + δ^4 * leverage M φ) := by
  have hu := h (M⁻¹ *ᵥ φ)
  rw [energy,inverse_action M φ hM,dotProduct_comm _ φ,pow_two] at hu
  exact le_of_mul_le_mul_right hu hp

-- main.tex 562–577. Use the Gram comparison and the uniform score also at exit.
theorem score_excludes_exit (M A : ℕ → Mat d) (φ e : ℕ → Vec d) (L : ℕ → ℝ)
    (K δ : ℝ) (hK : 0 ≤ K) (hd : 0 < δ) (hl : ∀ t, 0 < L t)
    (hm : ∀ t, (M t).PosDef) (ha : ∀ t, (A t).PosDef)
    (h1 : K^2*δ^2 < 1/4) (h2 : K^2*δ < 1/2) (h3 : K^2*δ^4 ≤ 1/2) :
    let h := fun t => leverage (M t) (φ t)
    let P := fun t => ∀ j < t, h j < δ ∧ energy (A j) (e j) < δ^2*L j/4
    (∀ t, P t → ∀ v, energy (A t) v ≤ K * energy (M t) v) →
    (∀ t, P t → energy (A t)⁻¹ (M t *ᵥ e t) ≤ δ^4*L t) →
    (∀ t, P t → δ ≤ h t → (∀ j ≤ t,
      (φ j ⬝ᵥ e j)^2 ≤ h t * (K * δ^4 * L j)) →
      ∀ v, (v ⬝ᵥ φ t)^2 ≤ K^2*(δ^2+δ^4*h t)*energy (M t) v) →
    ∀ t, h t < δ ∧ energy (A t) (e t) < δ^2*L t/4 := by

  intro h P gram score filt
  apply Nonexit.arx _ _ _ (K^2) δ hd hl (fun t => leverage_nonnegative _ _ (hm t)) h1 h2 h3
  intro t ht
  have hu (j) (hj : j ≤ t) := arx_comparison (A j) (M j) (e j) K δ (L j) (ha j) hK
    (gram j (fun i hi => ht i (hi.trans_le hj))) (score j (fun i hi => ht i (hi.trans_le hj)))
  refine ⟨(hu t le_rfl).2,fun hx => exit_projection _ _ (hm t) _ _ (hd.trans_le hx)
    (filt t ht hx ?_)⟩
  intro j hj
  have hle : h j ≤ h t := by
    rcases hj.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (ht j hlt).1.le.trans hx
  exact (GramCov.FIRGain.inverse_pairing (M j) (hm j) (φ j) (e j)).trans
    (mul_le_mul hle (hu j hj).1 (by simpa using (hm j).posSemidef.2 (e j)) (hd.le.trans hx))
end TAC
