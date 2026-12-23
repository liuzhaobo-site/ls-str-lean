import LegacyPaper002.TracePowers

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology MatrixOrder
namespace Paper002.Moment

theorem spectral_power_add {d : ℕ} (P : Mat d) (hP : P.PosDef) (a b : ℝ) :
    spectralPower P a*spectralPower P b=spectralPower P (a+b) := by
  let U := (hP.1.eigenvectorUnitary : Mat d)
  rw [spectral_power_representation P hP.1 a,spectral_power_representation P hP.1 b,
    spectral_power_representation P hP.1 (a+b)]
  have hU := eigenframe_orthogonal P hP.1
  calc
    _ = U*(Matrix.diagonal (fun i => (hP.1.eigenvalues i)^a)*(Uᵀ*U)*
      Matrix.diagonal (fun i => (hP.1.eigenvalues i)^b))*Uᵀ := by simp only [Matrix.mul_assoc,U]
    _ = _ := by
      rw [hU,Matrix.mul_one,Matrix.diagonal_mul_diagonal]
      have he : (fun i => (hP.1.eigenvalues i)^a*(hP.1.eigenvalues i)^b)=(fun i => (hP.1.eigenvalues i)^(a+b)) := funext (fun i => (Real.rpow_add (hP.eigenvalues_pos i) a b).symm)
      rw [he]

theorem spectral_power_mul_self {d : ℕ} (P : Mat d) (hP : P.PosDef) (a : ℝ) :
    spectralPower P a*P=spectralPower P (a+1) := by
  calc
    _ = spectralPower P a*spectralPower P 1 := by rw [spectral_power_one P hP.1]
    _ = _ := spectral_power_add P hP a 1

theorem self_mul_spectral_power {d : ℕ} (P : Mat d) (hP : P.PosDef) (a : ℝ) :
    P*spectralPower P a=spectralPower P (a+1) := by
  calc
    _ = spectralPower P 1*spectralPower P a := by rw [spectral_power_one P hP.1]
    _ = spectralPower P (1+a) := spectral_power_add P hP 1 a
    _ = _ := by congr 1;ring

theorem trace_power_quadratic_mono {d : ℕ} (P : Mat d) (hP : P.PosDef) (a : ℝ)
    (A B : Mat d) (hAB : ∀ x : Vec d, x ⬝ᵥ(A*ᵥx) ≤ x ⬝ᵥ(B*ᵥx)) :
    Matrix.trace (spectralPower P a*A) ≤ Matrix.trace (spectralPower P a*B) := by
  rw [spectral_power_representation P hP.1 a,trace_mixed_diagonal,trace_mixed_diagonal]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (hP.eigenvalues_pos i).le a)
  let U := (hP.1.eigenvectorUnitary : Mat d)
  have h := hAB (U*ᵥPi.single i 1)
  rw [← congruence_pairing U A,← congruence_pairing U B] at h
  simpa only [Matrix.mulVec_single_one,single_one_dotProduct] using h

theorem inverse_gap_quadratic {d : ℕ} (A H : Mat d) (hA : A.PosDef) (hH : H.PosSemidef)
    (hHA : ∀ x : Vec d, x ⬝ᵥ(H*ᵥx) ≤ x ⬝ᵥ(A*ᵥx)) (x : Vec d) :
    (1/2:ℝ)*(A⁻¹*ᵥx) ⬝ᵥ(H*ᵥ(A⁻¹*ᵥx)) ≤ x ⬝ᵥ((A⁻¹-(A+H)⁻¹)*ᵥx) := by
  let v := A⁻¹*ᵥx
  let z := (A+H)⁻¹*ᵥx
  have hB := hA.add_posSemidef hH
  have hv : A*ᵥv=x := inverse_action _ _ hA
  have hz : A*ᵥz+H*ᵥz=x := by rw [← add_mulVec];exact inverse_action _ _ hB
  have he : (v-z) ⬝ᵥ(A*ᵥ(v-z))+z ⬝ᵥ(H*ᵥz) = x ⬝ᵥv-x ⬝ᵥz := by
    simp only [mulVec_sub,sub_dotProduct,dotProduct_sub,hv]
    rw [symmetric_action A v z hA,hv,dotProduct_comm z x]
    have hlast := congrArg (fun t => z ⬝ᵥt) hz
    dsimp only at hlast
    rw [dotProduct_add,dotProduct_comm z x] at hlast
    rw [dotProduct_comm v x]
    linarith
  have hpos := hH.2 (v-(2:ℝ) • z)
  simp only [star_trivial,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul] at hpos
  have hs : v ⬝ᵥ(H*ᵥz)=z ⬝ᵥ(H*ᵥv) := by
    have hh := hH.1
    have ht : Hᵀ=H := by simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hh
    rw [dotProduct_mulVec,← mulVec_transpose,ht,dotProduct_comm]
  have hle := hHA (v-z)
  simp only [mulVec_sub,sub_dotProduct,dotProduct_sub] at hle
  have henergy : v ⬝ᵥ(H*ᵥv) ≤ 2*((v-z) ⬝ᵥ(A*ᵥ(v-z))+z ⬝ᵥ(H*ᵥz)) := by
    simp only [mulVec_sub,sub_dotProduct,dotProduct_sub]
    nlinarith [hpos,hle]
  rw [he] at henergy
  change (1/2:ℝ)*(v ⬝ᵥ(H*ᵥv)) ≤ _
  rw [sub_mulVec,dotProduct_sub]
  exact (by nlinarith only [henergy])

theorem trace_concavity_inverse_gap {d : ℕ} (A H : Mat d) (hA : A.PosDef) (hH : H.PosSemidef)
    (hHA : ∀ x : Vec d, x ⬝ᵥ(H*ᵥx) ≤ x ⬝ᵥ(A*ᵥx))
    (β : ℝ) (hb : 0 ≤ β) (hb1 : β ≤ 1) :
    (β/2)*Matrix.trace (spectralPower A⁻¹ (β+1)*H) ≤
      Matrix.trace (spectralPower A⁻¹ β)-Matrix.trace (spectralPower (A+H)⁻¹ β) := by
  have hB := hA.add_posSemidef hH
  have ht := trace_power_tangent A⁻¹ (A+H)⁻¹ hA.inv hB.inv β hb hb1
  have he : Matrix.trace (spectralPower A⁻¹ (β-1)*A⁻¹)=Matrix.trace (spectralPower A⁻¹ β) := by
    rw [spectral_power_mul_self A⁻¹ hA.inv,sub_add_cancel]
  have hlower : ∀ x : Vec d, x ⬝ᵥ(((1/2:ℝ) • (A⁻¹*H*A⁻¹))*ᵥx) ≤ x ⬝ᵥ((A⁻¹-(A+H)⁻¹)*ᵥx) := by
    intro x
    have h := inverse_gap_quadratic A H hA hH hHA x
    have hsym := symmetric_action A⁻¹ (H*ᵥ(A⁻¹*ᵥx)) x hA.inv
    simp only [smul_mulVec,dotProduct_smul,smul_eq_mul,← mulVec_mulVec]
    rw [← hsym,dotProduct_comm (H*ᵥ(A⁻¹*ᵥx)) (A⁻¹*ᵥx)]
    exact h
  have htrace := trace_power_quadratic_mono A⁻¹ hA.inv (β-1) _ _ hlower
  have hp : Matrix.trace (spectralPower A⁻¹ (β-1)*(A⁻¹*H*A⁻¹)) =
      Matrix.trace (spectralPower A⁻¹ (β+1)*H) := by
    calc
      _ = Matrix.trace ((A⁻¹*spectralPower A⁻¹ (β-1)*A⁻¹)*H) := by
        rw [← Matrix.mul_assoc,Matrix.trace_mul_cycle]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [self_mul_spectral_power A⁻¹ hA.inv,sub_add_cancel,spectral_power_mul_self A⁻¹ hA.inv β]
  rw [Matrix.mul_smul,Matrix.trace_smul,hp,Matrix.mul_sub,Matrix.trace_sub,he] at htrace
  simp only [smul_eq_mul] at htrace
  nlinarith [mul_le_mul_of_nonneg_left htrace hb]

end Paper002.Moment
