import Paper.SourceRecordBlocks
set_option autoImplicit false
namespace GramCov.RecordMeasure
open Matrix Polynomial GramCov.SourceWeak
open scoped BigOperators

theorem integer_prefix_sum_nat {E : Type*} [AddCommMonoid E] (f : ℤ → E) (N : ℕ) :
    (∑ t∈Finset.Ico (0:ℤ) (N:ℤ),f t)=∑ n∈Finset.range N,f (n:ℤ) := by
  symm
  refine Finset.sum_bij (fun n _=>(n:ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    exact Finset.mem_Ico.mpr ⟨Int.natCast_nonneg n,by change (n:ℤ)<(N:ℤ); exact_mod_cast Finset.mem_range.mp hn⟩
  · intro n hn m hm hnm
    exact Int.ofNat.inj hnm
  · intro t ht
    have h0:= (Finset.mem_Ico.mp ht).1
    have hN:= (Finset.mem_Ico.mp ht).2
    refine ⟨t.toNat,Finset.mem_range.mpr ?_,Int.toNat_of_nonneg h0⟩
    have he : (t.toNat:ℤ)=t:=Int.toNat_of_nonneg h0
    have hn : (t.toNat:ℤ)<(N:ℤ):=by simpa only [he] using hN
    exact_mod_cast hn
  · intro n hn
    rfl

theorem symmetric_source_information_blocks (m d : ℕ)
    (M₀ : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) ℝ) (hM : M₀ᵀ=M₀)
    (v : ℕ → Fin m ⊕ Fin d → ℝ) (T : ℕ) (a : ℝ) :
    let A:=M₀+(T:ℝ) • strongProjection (Fin m) (Fin d)+
      (∑j∈Finset.range T,Matrix.vecMulVec (v j) (v j))+a • weakProjection (Fin m) (Fin d)
    Matrix.fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₁₂ᵀ A.toBlocks₂₂=A := by
  dsimp only
  apply Matrix.ext
  intro i j
  cases i with
  | inl i => cases j <;> rfl
  | inr i =>
    cases j with
    | inr j=>rfl
    | inl j=>
      simp only [Matrix.fromBlocks_apply₂₁,Matrix.transpose_apply,Matrix.toBlocks₁₂,Matrix.of_apply,
        Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Matrix.vecMulVec_apply,
        strongProjection,weakProjection,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply,mul_zero,add_zero]
      have hp:=congrFun (congrFun hM (Sum.inr i)) (Sum.inl j)
      simp only [Matrix.transpose_apply] at hp
      rw [hp]
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      ring

theorem source_information_weak_block (m d : ℕ)
    (M₀ : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) ℝ)
    (v : ℕ → Fin m ⊕ Fin d → ℝ) (T : ℕ) (a : ℝ) :
    (M₀+(T:ℝ) • strongProjection (Fin m) (Fin d)+
      (∑j∈Finset.range T,Matrix.vecMulVec (v j) (v j))+a • weakProjection (Fin m) (Fin d)).toBlocks₂₂=
      M₀.toBlocks₂₂+(∑j∈Finset.range T,Matrix.vecMulVec (fun i=>v j (Sum.inr i)) (fun i=>v j (Sum.inr i)))+
        a • (1:Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  simp only [Matrix.toBlocks₂₂,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.sum_apply,Matrix.vecMulVec_apply,strongProjection,weakProjection,Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply,mul_zero,add_zero]

theorem source_information_cross_block (m d : ℕ)
    (M₀ : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) ℝ)
    (v : ℕ → Fin m ⊕ Fin d → ℝ) (T : ℕ) (a : ℝ) :
    (M₀+(T:ℝ) • strongProjection (Fin m) (Fin d)+
      (∑j∈Finset.range T,Matrix.vecMulVec (v j) (v j))+a • weakProjection (Fin m) (Fin d)).toBlocks₁₂=
      M₀.toBlocks₁₂+(∑j∈Finset.range T,Matrix.vecMulVec (fun i=>v j (Sum.inl i)) (fun i=>v j (Sum.inr i))) := by
  ext i j
  simp only [Matrix.toBlocks₁₂,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.sum_apply,Matrix.vecMulVec_apply,strongProjection,weakProjection,Matrix.fromBlocks_apply₁₂,
    Matrix.zero_apply,mul_zero,add_zero]

end GramCov.RecordMeasure
