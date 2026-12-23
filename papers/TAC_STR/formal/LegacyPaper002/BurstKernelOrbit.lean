import LegacyPaper002.BurstOrbit
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

theorem finite_orbit_annihilator {m : ℕ} (hm : 0<m) (A : Mat m) (B v : Vec m)
    (hz : ∀ j<m,(A^j*ᵥB) ⬝ᵥv=0) : ∀ k : ℕ,(A^k*ᵥB) ⬝ᵥv=0 := by
  intro k
  let P : ℝ[X] := (Polynomial.X^k)%ₘA.charpoly
  have hne : A.charpoly≠1 := by
    intro h
    have hh := congrArg Polynomial.natDegree h
    simp only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,Polynomial.natDegree_one] at hh
    omega
  have hdeg : P.natDegree<m := by
    have hh := Polynomial.natDegree_modByMonic_lt (Polynomial.X^k) A.charpoly_monic hne
    simpa only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] using hh
  rw [Matrix.pow_eq_aeval_mod_charpoly]
  change ((Polynomial.aeval A P)*ᵥB) ⬝ᵥv=0
  rw [Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range]
  simp only [Matrix.sum_mulVec,sum_dotProduct,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,
    Matrix.one_mul,Matrix.smul_mulVec,smul_dotProduct,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro j hj
  rw [hz j (by have hh := Finset.mem_range.mp hj;omega),mul_zero]

theorem actual_impulse_kernel_extension (p q : ℕ) (truth : Vec (p+(q+1))) (Γ : Mat (p+(q+1)))
    (v : Vec (p+(q+1))) (hz : ∀ j<p+(q+1),(Γᵀ*ᵥactualInputImpulse p q truth j) ⬝ᵥv=0) :
    ∀ k : ℕ,(Γᵀ*ᵥactualInputImpulse p q truth k) ⬝ᵥv=0 := by
  have hh : ∀ j<p+(q+1),((freePlantMatrix p q truth)^j*ᵥplantDirectVector p q) ⬝ᵥ(Γ*ᵥv)=0 := by
    intro j hj
    simpa only [←actual_impulse_is_orbit,←transpose_mulVec_dot] using hz j hj
  have he := finite_orbit_annihilator (by omega : 0<p+(q+1)) (freePlantMatrix p q truth)
    (plantDirectVector p q) (Γ*ᵥv) hh
  intro k
  simpa only [actual_impulse_is_orbit,transpose_mulVec_dot] using he k

end Paper002.Moment.BurstWindow
