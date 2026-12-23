import LegacyPaper002.FrozenResponse

set_option autoImplicit false
open Matrix Polynomial
namespace Paper002.Moment

theorem fir_profile_quadratic {q : ℕ} (ρ : ℝ) (ψ : ℕ → Vec q) (n : ℕ) (x : Vec q) :
    x ⬝ᵥ(firProfile ρ ψ n*ᵥx)=∑ k ∈ Finset.range (n+1), ρ^k*(ψ (n-k) ⬝ᵥx)^2 := by
  rw [fir_profile_formula]
  simp only [Matrix.sum_mulVec,dotProduct_sum,Matrix.smul_mulVec,dotProduct_smul,
    outer_action,smul_eq_mul]
  conv_lhs => rw [← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro k hk
  have he : n-(n-k)=k := by have := Finset.mem_range.mp hk;omega
  rw [he,dotProduct_comm x (ψ (n-k))]
  ring

theorem weighted_cauchy (g y : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), g k*y k)^2 ≤
      (∑ k ∈ Finset.range (n+1), (g k)^2/ρ^k)*
      (∑ k ∈ Finset.range (n+1), ρ^k*(y k)^2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (Finset.range (n+1))
    (fun k _ => div_nonneg (sq_nonneg _) (pow_nonneg hρ.le k))
    (fun k _ => mul_nonneg (pow_nonneg hρ.le k) (sq_nonneg _))
  intro k hk
  field_simp [(pow_pos hρ k).ne']

theorem geometric_coefficient_energy (g : ℕ → ℝ) (C σ ρ : ℝ)
    (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hρ : 0 < ρ) (hσρ : σ^2 < ρ)
    (hg : ∀ k, |g k| ≤ C*σ^k) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), (g k)^2/ρ^k) ≤ C^2/(1-σ^2/ρ) := by
  have ht : 0 ≤ σ^2/ρ := div_nonneg (sq_nonneg _) hρ.le
  have ht1 : σ^2/ρ < 1 := (div_lt_one hρ).mpr hσρ
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), C^2*(σ^2/ρ)^k := by
      apply Finset.sum_le_sum
      intro k hk
      have h := pow_le_pow_left₀ (abs_nonneg (g k)) (hg k) 2
      rw [sq_abs,mul_pow,← pow_mul,show k*2=2*k by omega,pow_mul] at h
      have he : C^2*(σ^2/ρ)^k=(C^2*(σ^2)^k)/ρ^k := by rw [div_pow];ring
      rw [he]
      exact div_le_div_of_nonneg_right h (pow_nonneg hρ.le k)
    _ ≤ C^2*(∑' k : ℕ, (σ^2/ρ)^k) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one ht ht1).sum_le_tsum _ (fun k _ => pow_nonneg ht k)) (sq_nonneg C)
    _ = _ := by rw [tsum_geometric_of_lt_one ht ht1];simp only [div_eq_mul_inv]

theorem causal_vector_matrix_bound {q : ℕ} (g : ℕ → ℝ) (ψ : ℕ → Vec q)
    (C σ ρ : ℝ) (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hρ : 0 < ρ) (hσρ : σ^2 < ρ)
    (hg : ∀ k, |g k| ≤ C*σ^k) (n : ℕ) (x : Vec q) :
    x ⬝ᵥ(Matrix.vecMulVec (causalVector g ψ n) (causalVector g ψ n)*ᵥx) ≤
      (C^2/(1-σ^2/ρ))*(x ⬝ᵥ(firProfile ρ ψ n*ᵥx)) := by
  rw [outer_action,dotProduct_smul,dotProduct_comm x (causalVector g ψ n)]
  simp only [smul_eq_mul]
  conv_lhs => rw [← pow_two]
  have he : causalVector g ψ n ⬝ᵥx=∑ k ∈ Finset.range (n+1), g k*(ψ (n-k) ⬝ᵥx) := by
    simp only [causalVector,sum_dotProduct,smul_dotProduct,smul_eq_mul]
  rw [he,fir_profile_quadratic]
  exact (weighted_cauchy g (fun k => ψ (n-k) ⬝ᵥx) ρ hρ n).trans
    (mul_le_mul_of_nonneg_right (geometric_coefficient_energy g C σ ρ hC hσ hρ hσρ hg n)
      (Finset.sum_nonneg (fun k _ => mul_nonneg (pow_nonneg hρ.le k) (sq_nonneg _))))

end Paper002.Moment
