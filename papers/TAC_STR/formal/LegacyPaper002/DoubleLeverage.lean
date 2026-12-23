import LegacyPaper002.FirFilters

set_option autoImplicit false
open Matrix Polynomial
namespace Paper002.Moment

theorem trace_psd_quadratic_mono {d : ℕ} (P A B : Mat d) (hP : P.PosSemidef)
    (hAB : ∀ x : Vec d, x ⬝ᵥ(A*ᵥx) ≤ x ⬝ᵥ(B*ᵥx)) :
    Matrix.trace (P*A) ≤ Matrix.trace (P*B) := by
  conv_lhs => rw [←spectral_power_one P hP.1]
  conv_rhs => rw [←spectral_power_one P hP.1]
  rw [spectral_power_representation P hP.1 1,trace_mixed_diagonal,trace_mixed_diagonal]
  apply Finset.sum_le_sum
  intro i hi
  simp only [Real.rpow_one]
  apply mul_le_mul_of_nonneg_left _ (hP.eigenvalues_nonneg i)
  let U := (hP.1.eigenvectorUnitary : Mat d)
  have hh := hAB (U*ᵥPi.single i 1)
  rw [←congruence_pairing U A,←congruence_pairing U B] at hh
  simpa only [Matrix.mulVec_single_one,single_one_dotProduct] using hh

theorem profile_weighted_quadratic_bound {d : ℕ} (A H : Mat d) (hA : A.PosDef) (hH : H.PosSemidef)
    (x : Vec d) :
    x ⬝ᵥ(H*ᵥx) ≤ Matrix.trace (A⁻¹*H)*(x ⬝ᵥ(A*ᵥx)) := by
  have hh := trace_psd_quadratic_mono H (Matrix.vecMulVec x x)
    ((x ⬝ᵥ(A*ᵥx)) • A⁻¹) hH (fun v => by
      have hp := inverse_weighted_pairing A v x (v ⬝ᵥ(A⁻¹*ᵥv)) hA le_rfl
      rw [outer_action,dotProduct_smul,dotProduct_comm v x]
      simp only [smul_eq_mul,Matrix.smul_mulVec,dotProduct_smul]
      rw [dotProduct_comm v x] at hp
      nlinarith)
  rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,
    Matrix.trace_mul_comm H A⁻¹] at hh
  rw [dotProduct_comm (H*ᵥx) x] at hh
  simpa only [mul_comm] using hh

theorem gain_energy_comparison {d : ℕ} (A S : Mat d) (hA : A.PosDef) (hS : S.PosDef)
    (c : ℝ) (hc : 0 < c)
    (hcomp : ∀ x : Vec d, c*(x ⬝ᵥ(A*ᵥx)) ≤ x ⬝ᵥ(S*ᵥx)) (φ : Vec d) :
    c^2*((S⁻¹*ᵥφ) ⬝ᵥ(A*ᵥ(S⁻¹*ᵥφ))) ≤ φ ⬝ᵥ(A⁻¹*ᵥφ) := by
  let k := S⁻¹*ᵥφ
  let a := k ⬝ᵥ(A*ᵥk)
  have ha : 0 ≤ a := by simpa only [a,star_trivial] using hA.posSemidef.2 k
  have hp := inverse_weighted_pairing A φ k (φ ⬝ᵥ(A⁻¹*ᵥφ)) hA le_rfl
  have hs := hcomp k
  change c*a ≤ k ⬝ᵥ(S*ᵥ(S⁻¹*ᵥφ)) at hs
  rw [inverse_action S φ hS,dotProduct_comm k φ] at hs
  have hsq := pow_le_pow_left₀ (mul_nonneg hc.le ha) hs 2
  have hab : a*(c^2*a-φ ⬝ᵥ(A⁻¹*ᵥφ)) ≤ 0 := by
    change (φ ⬝ᵥk)^2 ≤ (φ ⬝ᵥ(A⁻¹*ᵥφ))*a at hp
    nlinarith [hsq]
  by_cases ha0 : a=0
  · change c^2*a ≤ _
    rw [ha0,mul_zero]
    simpa only [star_trivial] using hA.inv.posSemidef.2 φ
  · change c^2*a ≤ _
    by_contra hbad
    have hhpos : 0 < a*(c^2*a-φ ⬝ᵥ(A⁻¹*ᵥφ)) :=
      mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) (sub_pos.mpr (lt_of_not_ge hbad))
    exact not_lt_of_ge hab hhpos

theorem outer_leverage_bound {d : ℕ} (A H : Mat d) (hA : A.PosDef)
    (v : Vec d) (K : ℝ)
    (hv : ∀ x : Vec d, x ⬝ᵥ(Matrix.vecMulVec v v*ᵥx) ≤ K*(x ⬝ᵥ(H*ᵥx))) :
    v ⬝ᵥ(A⁻¹*ᵥv) ≤ K*Matrix.trace (A⁻¹*H) := by
  have hh := trace_psd_quadratic_mono A⁻¹ (Matrix.vecMulVec v v) (K • H) hA.inv.posSemidef
    (fun x => by simpa only [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul] using hv x)
  simpa only [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,
    dotProduct_comm (A⁻¹*ᵥv) v] using hh

theorem actual_gain_profile_bound {d : ℕ} (A H S : Mat d)
    (hA : A.PosDef) (hH : H.PosSemidef) (hS : S.PosDef) (c : ℝ) (hc : 0 < c)
    (hcomp : ∀ x : Vec d, c*(x ⬝ᵥ(A*ᵥx)) ≤ x ⬝ᵥ(S*ᵥx)) (φ : Vec d) :
    c^2*(((informationNext S φ)⁻¹*ᵥφ) ⬝ᵥ(H*ᵥ((informationNext S φ)⁻¹*ᵥφ))) ≤
      Matrix.trace (A⁻¹*H)*(φ ⬝ᵥ(A⁻¹*ᵥφ)) := by
  have hlev : 0 ≤ Matrix.trace (A⁻¹*H) := by
    have hh := trace_psd_quadratic_mono H 0 A⁻¹ hH
      (fun x => by simpa only [Matrix.zero_mulVec,dotProduct_zero,star_trivial] using hA.inv.posSemidef.2 x)
    simpa only [Matrix.mul_zero,Matrix.trace_zero,Matrix.trace_mul_comm H A⁻¹] using hh
  have hb := gain_energy_comparison A (informationNext S φ) hA (information_positive S φ hS) c hc
    (fun x => (hcomp x).trans (by
      rw [informationNext,Matrix.add_mulVec,dotProduct_add]
      exact le_add_of_nonneg_right (by simpa only [star_trivial] using (outer_positive φ).2 x))) φ
  have hp := profile_weighted_quadratic_bound A H hA hH ((informationNext S φ)⁻¹*ᵥφ)
  calc
    _ ≤ c^2*(Matrix.trace (A⁻¹*H)*(((informationNext S φ)⁻¹*ᵥφ) ⬝ᵥ(A*ᵥ((informationNext S φ)⁻¹*ᵥφ)))) :=
      mul_le_mul_of_nonneg_left hp (sq_nonneg c)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hb hlev]


theorem trace_inverse_psd_nonnegative {d : ℕ} (A H : Mat d) (hA : A.PosDef) (hH : H.PosSemidef) :
    0 ≤ Matrix.trace (A⁻¹*H) := by
  have hh := trace_psd_quadratic_mono H 0 A⁻¹ hH
    (fun x => by simpa only [Matrix.zero_mulVec,dotProduct_zero,star_trivial] using hA.inv.posSemidef.2 x)
  simpa only [Matrix.mul_zero,Matrix.trace_zero,Matrix.trace_mul_comm H A⁻¹] using hh

theorem perturbed_leverage_bound {d : ℕ} (A H : Mat d) (hA : A.PosDef)
    (f e : Vec d) (K L : ℝ) (hL : 0 < L)
    (hlower : ∀ x : Vec d, L*coordinateSquare x ≤ x ⬝ᵥ(A*ᵥx))
    (hf : ∀ x : Vec d, x ⬝ᵥ(Matrix.vecMulVec f f*ᵥx) ≤ K*(x ⬝ᵥ(H*ᵥx))) :
    (f+e) ⬝ᵥ(A⁻¹*ᵥ(f+e)) ≤ 2*K*Matrix.trace (A⁻¹*H)+2*coordinateSquare e/L := by
  have hp := hA.inv.posSemidef.2 (f-e)
  simp only [star_trivial,Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub] at hp
  rw [symmetric_action A⁻¹ e f hA.inv] at hp
  have hfq := outer_leverage_bound A H hA f K hf
  have heq := inverse_quadratic_lower_bound A hA L hL hlower e
  simp only [Matrix.mulVec_add,add_dotProduct,dotProduct_add]
  rw [symmetric_action A⁻¹ e f hA.inv]
  simp only [div_eq_mul_inv] at heq ⊢
  nlinarith

end Paper002.Moment
