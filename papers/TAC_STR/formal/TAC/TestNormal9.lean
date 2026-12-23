import TAC.Minimizer9
namespace TAC.Blocks
open Paper002 Matrix Polynomial Paper002.Moment.BurstWindow
set_option maxHeartbeats 1300000
-- main.tex 400–445. Expand the actual normal equation with the shifted
-- innovation. Keep the left and right perturbations as separate sums.
theorem physical_normal (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (hi : s.1.2.PosDef) (hg : θ (Fin.natAdd p 0) ≠ 0) (r w : ℕ → ℝ)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z (impulseInputPolynomial p q θ) ≠ 0) :
    let u : ClosedState p q := ((θ,s.1.2),s.2)
    let φ := closedTrajectory p q θ s r w
    let z := closedTrajectory p q θ u r 0
    let lag := fun j => if j = 0 then (0:ℝ) else w (j-1)
    ∃ c : ℕ → ℝ, Summable (fun n => |c n|) ∧ ∀ v : Vec (p+(q+1)),
    symbolMap p q θ v - impulseInputPolynomial p q v = X*impulseInputPolynomial p q θ →
    ∀ t,
    let e := (closedRun p q θ s r w t).1.1 - θ
    let d := fun j => PowerSeries.coeff j (PowerSeries.mk c * (symbolMap p q θ v : PowerSeries ℝ) *
        PowerSeries.mk (closedResidual p q θ s r w))
    let W := v ⬝ᵥ (s.1.2 *ᵥ (s.1.1 - θ)) + ∑ j ∈ Finset.range t,(v ⬝ᵥ z j+lag j)*w j
    W = v ⬝ᵥ ((closedRun p q θ s r w t).1.2 *ᵥ e) - ∑ j ∈ Finset.range t, d j*w j ∧
    W = v ⬝ᵥ (s.1.2 *ᵥ e) + (∑ j ∈ Finset.range t, (v ⬝ᵥ z j)*(z j ⬝ᵥ e)) +
        (∑ j ∈ Finset.range t, lag j*(z j ⬝ᵥ e)) +
        (∑ j ∈ Finset.range t, (v ⬝ᵥ z j+lag j)*((φ j-z j) ⬝ᵥ e)) +
        (∑ j ∈ Finset.range t, d j*((φ j ⬝ᵥ e)-w j)) := by
  intro u φ z lag
  obtain ⟨c,hc,h⟩ := isolate p q θ s hg r w hB
  refine ⟨c,hc,?_⟩
  intro v hv t e d W
  have hsplit (j) : v ⬝ᵥ φ j - d j = v ⬝ᵥ z j + lag j := h v hv j
  have hW : W = v ⬝ᵥ ((closedRun p q θ s r w t).1.2 *ᵥ e) - ∑ j ∈ Finset.range t, d j*w j := by
    unfold e W
    rw [closed_normal_equation _ _ _ _ hi,dotProduct_add,dotProduct_sum,add_sub_assoc,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← hsplit,dotProduct_smul,smul_eq_mul,sub_mul,mul_comm (w j)]
  refine ⟨hW,?_⟩
  rw [hW,closed_information,information,add_mulVec,dotProduct_add,sum_mulVec,dotProduct_sum,
      add_sub_assoc,← Finset.sum_sub_distrib]
  simp only [add_assoc,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vecMulVec_mulVec,dotProduct_smul,sub_dotProduct,← hsplit]
  change (v ⬝ᵥ φ j)*(φ j ⬝ᵥ e) - d j*w j = _
  have ha := hsplit j
  linear_combination (z j ⬝ᵥ e) * ha
end TAC.Blocks
