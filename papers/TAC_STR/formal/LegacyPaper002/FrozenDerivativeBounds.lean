import LegacyPaper002.FrozenDerivativeFormula

set_option autoImplicit false
open Matrix Polynomial
namespace Paper002.Moment

theorem fir_profile_forward {q : ℕ} (ρ : ℝ) (ψ : ℕ → Vec q) (hρ : 0 ≤ ρ)
    (m k : ℕ) (x : Vec q) :
    ρ^k*(x ⬝ᵥ(firProfile ρ ψ m*ᵥx)) ≤ x ⬝ᵥ(firProfile ρ ψ (m+k)*ᵥx) := by
  induction k with
  | zero => simp only [pow_zero,one_mul,Nat.add_zero,le_refl]
  | succ k ih =>
    change ρ^(k+1)*(x ⬝ᵥ(firProfile ρ ψ m*ᵥx)) ≤
      x ⬝ᵥ((Matrix.vecMulVec (ψ (m+k+1)) (ψ (m+k+1))+ρ • firProfile ρ ψ (m+k))*ᵥx)
    rw [Matrix.add_mulVec,dotProduct_add,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,pow_succ]
    have hpos : 0 ≤ x ⬝ᵥ(Matrix.vecMulVec (ψ (m+k+1)) (ψ (m+k+1))*ᵥx) := by
      simpa only [star_trivial] using (outer_positive (ψ (m+k+1))).2 x
    nlinarith [mul_le_mul_of_nonneg_left ih hρ]

theorem fir_profile_lag_bound {q : ℕ} (ρ : ℝ) (ψ : ℕ → Vec q)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (m j Q : ℕ) (hmj : m ≤ j) (hQ : j-m ≤ Q) (x : Vec q) :
    x ⬝ᵥ(firProfile ρ ψ m*ᵥx) ≤ (ρ⁻¹)^Q*(x ⬝ᵥ(firProfile ρ ψ j*ᵥx)) := by
  have h := fir_profile_forward ρ ψ hρ.le m (j-m) x
  rw [Nat.add_sub_of_le hmj] at h
  have hh := mul_le_mul_of_nonneg_left h (pow_nonneg (inv_nonneg.mpr hρ.le) (j-m))
  have he : (ρ⁻¹)^(j-m)*(ρ^(j-m)*(x ⬝ᵥ(firProfile ρ ψ m*ᵥx)))=
      x ⬝ᵥ(firProfile ρ ψ m*ᵥx) := by rw [inv_pow];field_simp
  rw [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ ((one_le_inv₀ hρ).mpr hρ1) hQ)
    (by simpa only [star_trivial] using (fir_profile_positive ρ ψ hρ.le j).2 x))

noncomputable def frozenScalarTime {q : ℕ} (r : ℕ → ℝ) (m : ℤ)
    (θ : EuclideanSpace ℝ (Fin q)) : ℝ := if 0 ≤ m then frozenScalar r m.toNat θ else 0

theorem frozen_negative_derivative {q : ℕ} (r : ℕ → ℝ) (m : ℤ) (hm : m < 0)
    (θ : EuclideanSpace ℝ (Fin q)) : fderiv ℝ (frozenScalarTime r m) θ=0 := by
  have he : frozenScalarTime r m=(fun _ : EuclideanSpace ℝ (Fin q) => (0:ℝ)) := by
    funext v
    exact if_neg (not_le.mpr hm)
  rw [he]
  exact fderiv_const_apply (𝕜 := ℝ) (0:ℝ)

theorem frozen_derivative_matrix_bound {q : ℕ} (B : Polynomial ℝ)
    (hB : PowerSeries.constantCoeff (B : PowerSeries ℝ) ≠ 0)
    (θ : EuclideanSpace ℝ (Fin q)) (hθ : (parameterPolynomial θ).coeff 0 ≠ 0)
    (r : ℕ → ℝ) (C σ ρ : ℝ) (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hσρ : σ^2 < ρ)
    (hcoeff : ∀ k, |PowerSeries.coeff k ((B : PowerSeries ℝ)*
      ((parameterPolynomial θ : PowerSeries ℝ)⁻¹)^2)| ≤ C*σ^k)
    (j : ℕ) (m : ℤ) (hmj : m ≤ j) (hjm : (j:ℤ)-(q:ℤ)+1 ≤ m)
    (a : EuclideanSpace ℝ (Fin q)) :
    (fderiv ℝ (frozenScalarTime r m) θ a)^2 ≤
      (C^2/(1-σ^2/ρ))*(ρ⁻¹)^(q-1)*
        (WithLp.ofLp a ⬝ᵥ(firProfile ρ (firKnownRegressor B r q) j*ᵥWithLp.ofLp a)) := by
  have hK : 0 ≤ C^2/(1-σ^2/ρ) :=
    div_nonneg (sq_nonneg _) (sub_nonneg.mpr ((div_le_one hρ).mpr hσρ.le))
  by_cases hm : 0 ≤ m
  · have hmn : m.toNat ≤ j := by omega
    have hdist : j-m.toNat ≤ q-1 := by omega
    have ht : frozenScalarTime (q := q) r m=frozenScalar r m.toNat := by
      funext v
      exact if_pos hm
    rw [ht,frozen_derivative_formula B hB θ a hθ r m.toNat,neg_sq]
    have h := causal_vector_matrix_bound _ (firKnownRegressor B r q) C σ ρ hC hσ hρ hσρ hcoeff m.toNat (WithLp.ofLp a)
    have he : WithLp.ofLp a ⬝ᵥ(Matrix.vecMulVec
        (causalVector (fun k => PowerSeries.coeff k ((B : PowerSeries ℝ)*((parameterPolynomial θ : PowerSeries ℝ)⁻¹)^2))
          (firKnownRegressor B r q) m.toNat)
        (causalVector (fun k => PowerSeries.coeff k ((B : PowerSeries ℝ)*((parameterPolynomial θ : PowerSeries ℝ)⁻¹)^2))
          (firKnownRegressor B r q) m.toNat)*ᵥWithLp.ofLp a)=
        (causalVector (fun k => PowerSeries.coeff k ((B : PowerSeries ℝ)*((parameterPolynomial θ : PowerSeries ℝ)⁻¹)^2))
          (firKnownRegressor B r q) m.toNat ⬝ᵥWithLp.ofLp a)^2 := by
      rw [outer_action,dotProduct_smul,dotProduct_comm (WithLp.ofLp a)]
      simp only [smul_eq_mul,pow_two]
    rw [he] at h
    exact h.trans (by simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left
      (fir_profile_lag_bound ρ _ hρ hρ1 _ j (q-1) hmn hdist (WithLp.ofLp a)) hK))
  · rw [frozen_negative_derivative r m (lt_of_not_ge hm) θ]
    simp only [ContinuousLinearMap.zero_apply,zero_pow (by norm_num : 2 ≠ 0)]
    exact mul_nonneg (mul_nonneg hK (pow_nonneg (inv_nonneg.mpr hρ.le) _))
      (by simpa only [star_trivial] using (fir_profile_positive ρ (firKnownRegressor B r q) hρ.le j).2 (WithLp.ofLp a))

end Paper002.Moment
