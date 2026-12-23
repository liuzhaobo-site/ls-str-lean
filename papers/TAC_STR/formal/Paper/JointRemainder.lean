import Paper.AnalyticSchur

set_option autoImplicit false
namespace GramCov
open Matrix
open scoped BigOperators

theorem dot_square_le_energy {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    (x ⬝ᵥ y)^2 ≤ (∑ i, x i^2)*(∑ i, y i^2) := by
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

theorem perturbed_dot_lower {ι : Type*} [Fintype ι] (x a b : ι → ℝ) :
    (x ⬝ᵥ a)^2/2 ≤ (x ⬝ᵥ (a+b))^2+(x ⬝ᵥ b)^2 := by
  rw [dotProduct_add]
  nlinarith [sq_nonneg ((x ⬝ᵥ a)+2*(x ⬝ᵥ b))]

theorem joint_gram_perturbation {ι J : Type*} [Fintype ι]
    (s : Finset J) (a b : J → ι → ℝ) (M : Matrix ι ι ℝ) (c E : ℝ)
    (hA : ∀ x : ι → ℝ, c*(x ⬝ᵥ (M *ᵥ x))-E*(∑ i, x i^2) ≤
      ∑ j ∈ s, (x ⬝ᵥ a j)^2) :
    ∀ x : ι → ℝ, (c/2)*(x ⬝ᵥ (M *ᵥ x)) -
      (E/2+∑ j ∈ s, ∑ i, b j i^2)*(∑ i, x i^2) ≤
      ∑ j ∈ s, (x ⬝ᵥ (a j+b j))^2 := by
  intro x
  have hhalf : (∑ j ∈ s, (x ⬝ᵥ a j)^2)/2 ≤
      (∑ j ∈ s, (x ⬝ᵥ (a j+b j))^2)+(∑ j ∈ s, (x ⬝ᵥ b j)^2) := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => perturbed_dot_lower x (a j) (b j))
  have herr : (∑ j ∈ s, (x ⬝ᵥ b j)^2) ≤
      (∑ j ∈ s, ∑ i, b j i^2)*(∑ i, x i^2) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    simpa only [mul_comm] using dot_square_le_energy x (b j)
  have hh := hA x
  nlinarith

theorem joint_gram_principal_projections {ι J : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset J) (v : J → ι ⊕ Unit → ℝ)
    (G : Matrix ι ι ℝ) (C : Matrix ι Unit ℝ) (W : Matrix Unit Unit ℝ) (c E : ℝ)
    (hA : ∀ x : ι ⊕ Unit → ℝ,
      c*(x ⬝ᵥ (fromBlocks G C Cᵀ W *ᵥ x))-E*(∑ i, x i^2) ≤
        ∑ j ∈ s, (x ⬝ᵥ v j)^2) :
    (∀ x : ι → ℝ, c*(x ⬝ᵥ (G *ᵥ x))-E*(∑ i, x i^2) ≤
      ∑ j ∈ s, (x ⬝ᵥ (v j ∘ Sum.inl))^2) ∧
    c*W () ()-E ≤ ∑ j ∈ s, (v j (Sum.inr ()))^2 := by
  constructor
  · intro x
    have hh := hA (Sum.elim x (0:Unit → ℝ))
    simpa [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim, Fintype.sum_sum_type,
      dotProduct, Fintype.sum_unique] using hh
  · have hh := hA (Sum.elim (0:ι → ℝ) (fun _ : Unit => (1:ℝ)))
    simpa [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim, Fintype.sum_sum_type,
      dotProduct, Matrix.mulVec, Fintype.sum_unique] using hh

theorem augmented_error_energy {ι J : Type*} [Fintype ι]
    (s : Finset J) (b : J → ι ⊕ Unit → ℝ) :
    (∑ j ∈ s, ∑ i, b j i^2) =
      ∑ j ∈ s, ((∑ i : ι, b j (Sum.inl i)^2)+b j (Sum.inr ())^2) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]

theorem joint_perturbed_principal_bounds {ι J : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset J) (a b : J → ι ⊕ Unit → ℝ)
    (G : Matrix ι ι ℝ) (C : Matrix ι Unit ℝ) (W : Matrix Unit Unit ℝ) (c E : ℝ)
    (hA : ∀ x : ι ⊕ Unit → ℝ,
      c*(x ⬝ᵥ (fromBlocks G C Cᵀ W *ᵥ x))-E*(∑ i, x i^2) ≤
        ∑ j ∈ s, (x ⬝ᵥ a j)^2) :
    let E' := E/2+∑ j ∈ s, ((∑ i : ι, b j (Sum.inl i)^2)+b j (Sum.inr ())^2)
    (∀ x : ι → ℝ, (c/2)*(x ⬝ᵥ (G *ᵥ x))-E'*(∑ i, x i^2) ≤
      ∑ j ∈ s, (x ⬝ᵥ ((a j+b j) ∘ Sum.inl))^2) ∧
    (c/2)*W () ()-E' ≤ ∑ j ∈ s, ((a j+b j) (Sum.inr ()))^2 := by
  have hh := joint_gram_perturbation s a b (fromBlocks G C Cᵀ W) c E hA
  rw [augmented_error_energy] at hh
  exact joint_gram_principal_projections s (fun j => a j+b j) G C W (c/2) _ hh

end GramCov
