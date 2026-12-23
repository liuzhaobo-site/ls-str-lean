import LegacyPaper002.BurstProjection
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

noncomputable def actualImpulseGram (p q : ℕ) (truth : Vec (p+(q+1))) (Γ : Mat (p+(q+1))) (d : ℕ) : Mat (p+(q+1)) :=
  GramCov.referenceGram (fun j : Fin d => Γᵀ*ᵥactualInputImpulse p q truth j.val)

theorem actual_impulse_gram_positive (p q : ℕ) (truth : Vec (p+(q+1))) (Γ : Mat (p+(q+1))) (d : ℕ) :
    (actualImpulseGram p q truth Γ d).PosSemidef := GramCov.reference_gram_positive _

theorem actual_impulse_gram_quadratic (p q : ℕ) (truth : Vec (p+(q+1))) (Γ : Mat (p+(q+1))) (d : ℕ)
    (v : Vec (p+(q+1))) :
    v ⬝ᵥ(actualImpulseGram p q truth Γ d*ᵥv)=∑ j∈Finset.range d,(Γᵀ*ᵥactualInputImpulse p q truth j ⬝ᵥv)^2 := by
  rw [actualImpulseGram,GramCov.reference_gram_quadratic]
  exact Fin.sum_univ_eq_sum_range (fun j => (Γᵀ*ᵥactualInputImpulse p q truth j ⬝ᵥv)^2) d

theorem actual_impulse_gram_kernel (p q : ℕ) (truth : Vec (p+(q+1))) (Γ : Mat (p+(q+1))) (d : ℕ)
    (v : Vec (p+(q+1))) :
    actualImpulseGram p q truth Γ d*ᵥv=0 ↔ ∀ j<d,(Γᵀ*ᵥactualInputImpulse p q truth j) ⬝ᵥv=0 := by
  constructor
  · intro hzero j hj
    have hq := actual_impulse_gram_quadratic p q truth Γ d v
    rw [hzero,dotProduct_zero] at hq
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg
      (Γᵀ*ᵥactualInputImpulse p q truth k ⬝ᵥv))).mp hq.symm j (Finset.mem_range.mpr hj)
    exact sq_eq_zero_iff.mp hh
  · intro hzero
    simp only [actualImpulseGram,GramCov.referenceGram,Matrix.sum_mulVec,Matrix.vecMulVec_mulVec]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hzero j.val j.isLt]
    simp

theorem actual_impulse_projection_bound (p q : ℕ) (truth : Vec (p+(q+1))) (Γ : Mat (p+(q+1))) (d : ℕ) :
    ∃ c : ℝ,0<c ∧ ∀ v : Vec (p+(q+1)),
      c*(v ⬝ᵥ(rangeProjection (actualImpulseGram p q truth Γ d) (actual_impulse_gram_positive p q truth Γ d)*ᵥv))≤
        ∑ j∈Finset.range d,(Γᵀ*ᵥactualInputImpulse p q truth j ⬝ᵥv)^2 := by
  obtain ⟨C,hC,hbound⟩ := range_projection_gram_bound (actualImpulseGram p q truth Γ d) (actual_impulse_gram_positive p q truth Γ d)
  refine ⟨C⁻¹,inv_pos.mpr hC,fun v => ?_⟩
  have hm := mul_le_mul_of_nonneg_left (hbound v) (inv_nonneg.mpr hC.le)
  rw [←mul_assoc,inv_mul_cancel₀ hC.ne',one_mul,actual_impulse_gram_quadratic] at hm
  exact hm

end Paper002.Moment.BurstWindow
