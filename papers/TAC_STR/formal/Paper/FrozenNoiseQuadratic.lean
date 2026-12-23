import Paper.CoordinateMetric
import Paper.ProjectionGain

set_option autoImplicit false
open Real Matrix Paper002 Paper002.Moment GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators
namespace GramCov.LocalEnergy

theorem scaled_frozen_noise_quadratic {m a : ℕ} (M : Mat (m+a)) (e : Coordinates m a)
    (ns : EuclideanSpace ℝ (Fin m)) (nw : EuclideanSpace ℝ (Fin a)) (k C v : ℝ)
    (hk : 0≤k) (hC : 0≤C)
    (hs : ‖ns‖^2≤C*v^2) (hw : ‖nw‖^2≤C*‖e.1‖^2*v^2)
    (hJ : ∀x : Vec (m+a),(coordinateScaling e*ᵥx) ⬝ᵥ(M⁻¹*ᵥ(coordinateScaling e*ᵥx))≤k*coordinateSquare x) :
    coordinateVector (ns,nw) ⬝ᵥ(M⁻¹*ᵥcoordinateVector (ns,nw))≤2*k*C*v^2 := by
  let β:=‖e.1‖
  let z : Coordinates m a:=(ns,β⁻¹ • nw)
  have hnw : β=0→nw=0 := by
    intro hβ
    have hb : ‖nw‖^2≤0:=by simpa only [β,hβ,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,zero_mul] using hw
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg nw])
  have hz : coordinateScaling e*ᵥcoordinateVector z=coordinateVector (ns,nw) := by
    rw [actual_coordinate_scaling]
    ext i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simp only [weightedCoordinateVector,coordinateVector,Fin.append_left,z]
    · simp only [weightedCoordinateVector,coordinateVector,Fin.append_right]
      change β*(β⁻¹*nw j)=nw j
      by_cases hβ : β=0
      · rw [hnw hβ]
        simp
      · rw [←mul_assoc,mul_inv_cancel₀ hβ,one_mul]
  have hze : coordinateSquare (coordinateVector z)≤2*C*v^2 := by
    rw [coordinate_vector_square]
    change ‖ns‖^2+‖β⁻¹ • nw‖^2≤_
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    by_cases hβ : β=0
    · rw [hβ,_root_.inv_zero,zero_pow (by norm_num : (2:ℕ)≠0),zero_mul,add_zero]
      nlinarith [mul_nonneg hC (sq_nonneg v)]
    · have hm:=mul_le_mul_of_nonneg_left hw (sq_nonneg β⁻¹)
      have hi : (β⁻¹)^2*(C*‖e.1‖^2*v^2)=C*v^2 := by
        change (β⁻¹)^2*(C*β^2*v^2)=_
        field_simp [hβ]
      rw [hi] at hm
      linarith
  have hb:=hJ (coordinateVector z)
  rw [hz] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left hze hk).trans_eq (by ring))

end GramCov.LocalEnergy
