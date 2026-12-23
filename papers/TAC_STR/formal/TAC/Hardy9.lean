import TAC.Arx
import TAC.Minimizer9
namespace TAC.Blocks
open Matrix Paper002 Real Finset
open scoped RealInnerProductSpace MatrixOrder
set_option maxHeartbeats 1600000
-- main.tex 461–481. Finite prefix Hardy estimate restricted to complete times.
theorem restricted {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : ℕ → E) (N T : ℕ) (hn : 0 < N) (C : ℝ) (hc : 0 ≤ C)
    (hg : ∀ i j, N ≤ i → i ≤ j → j < T → ⟪g i,g j⟫ = ‖g i‖^2)
    (hb : ∀ i, N ≤ i → i < T → ‖g i‖^2 ≤ C*i)
    (x : E) :
    (∑ t ∈ (range T).filter (N ≤ ·), ⟪g t,x⟫^2/(t:ℝ)^2) ≤ 24*C*‖x‖^2 := by
  let f := fun i => if N ≤ min i (T-1) ∧ 0 < T then g (min i (T-1)) else 0
  have h0 : f 0 = 0 := by simp [f,hn.ne']
  have he (i j : ℕ) (hij : i ≤ j) : ⟪f i,f j⟫ = ‖f i‖^2 := by
    unfold f
    split
    · next h =>
      rw [if_pos (by omega)]
      exact hg _ _ h.1 (by omega) (by omega)
    · simp
  have ha (i) : ‖f i‖^2 ≤ C*i := by
    unfold f
    split
    · next h =>
      exact (hb _ h.1 (by omega)).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_left i (T-1)) hc)
    · simp [mul_nonneg hc]
  have h := TAC.Arx.gram_hardy f C hc h0 he ha x T
  refine le_trans (le_of_eq ?_) h
  rw [sum_filter]
  apply sum_congr rfl
  intro i hi
  have ht := mem_range.mp hi
  simp only [f,min_eq_left (show i ≤ T-1 by omega),show 0 < T by omega]
  by_cases hni : N ≤ i <;> simp [hni]

-- main.tex 460–485. Concatenate the prior, repeated parameter, reference
-- and noise blocks. Pair with arbitrary scalar coordinates of the latter three.
theorem schur {d : ℕ} (M : Mat d) (hm : M.PosDef) (v z : ℕ → Vec d)
    (w : ℕ → ℝ) (L : ℕ → ℕ) (hl : Monotone L)
    (N T : ℕ) (hn : 0 < N) (C : ℝ) (hc : 0 ≤ C)
    (hg : ∀ i j, N ≤ i → i ≤ j → j < T →
      v i ⬝ᵥ (M *ᵥ (v j-v i)) + L i * (v i ⬝ᵥ (v j-v i)) +
      (∑ k ∈ range i, (v i ⬝ᵥ z k)*((v j-v i) ⬝ᵥ z k)) = 0)
    (hb : ∀ i, N ≤ i → i < T →
      energy M (v i) + L i * coordinateSquare (v i) +
      (∑ k ∈ range i, (v i ⬝ᵥ z k)^2) + (∑ k ∈ range i, w k^2) ≤ C*i)
    (x : Vec d) (a b : ℕ → ℝ) :
    (∑ t ∈ (range T).filter (N ≤ ·),
      ((L t:ℝ)*(v t ⬝ᵥ x)+(∑ k ∈ range t, (v t ⬝ᵥ z k)*a k)+(∑ k ∈ range t, w k*b k))^2/(t:ℝ)^2) ≤
      24*C*((L T:ℝ)*coordinateSquare x+(∑ k ∈ range T,a k^2)+(∑ k ∈ range T,b k^2)) := by
  let B := CFC.sqrt M
  have hM := Matrix.nonneg_iff_posSemidef.mpr hm.posSemidef
  have hBB : B * B = M := CFC.sqrt_mul_sqrt_self M hM
  have hbt : Bᵀ = B := by
    have h := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
    simpa [B] using h.1.eq
  let I := ((Fin d ⊕ Fin (L T) × Fin d) ⊕ Fin T) ⊕ Fin T
  let G : ℕ → I → ℝ := fun i => Sum.elim (Sum.elim (Sum.elim (B *ᵥ v i)
    (fun k => if k.1.val < L i then v i k.2 else 0))
    (fun k => if k.val < i then v i ⬝ᵥ z k.val else 0))
    (fun k => if k.val < i then w k.val else 0)
  let X : I → ℝ := Sum.elim (Sum.elim (Sum.elim 0 (fun k => x k.2)) (fun k => a k.val)) (fun k => b k.val)
  let g := fun i => (WithLp.toLp 2 (G i) : EuclideanSpace ℝ I)
  have cut (i j n : ℕ) (hi : i ≤ n) (hij : i ≤ j) (f h : ℕ → ℝ) :
      (∑ k : Fin n, (if k.val < i then f k else 0)*(if k.val < j then h k else 0)) =
        ∑ k ∈ range i, f k*h k := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (if k < i then f k else 0)*(if k < j then h k else 0))]
    rw [← sum_subset (range_mono hi) (by
      intro k _ hk
      simp only [mem_range] at hk
      simp [hk])]
    exact sum_congr rfl fun k hk => by
      have hki := mem_range.mp hk
      simp [hki,hki.trans_le hij]
  have dot (i j) (hij : i ≤ j) (hj : j ≤ T) :
      ⟪g i,g j⟫ = v i ⬝ᵥ (M *ᵥ v j) + L i * (v i ⬝ᵥ v j) +
      (∑ k ∈ range i, (v i ⬝ᵥ z k)*(v j ⬝ᵥ z k)) + (∑ k ∈ range i,w k^2) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
    change G i ⬝ᵥ G j = _
    simp only [dotProduct,I,G,Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr]
    have hB : (B *ᵥ v i) ⬝ᵥ (B *ᵥ v j) = v i ⬝ᵥ (M *ᵥ v j) := by
      rw [← vecMul_transpose B (v i),hbt,← dotProduct_mulVec,mulVec_mulVec,hBB]
    rw [cut i j T (hij.trans hj) hij (fun k => ∑ l, v i l * z k l) (fun k => ∑ l, v j l * z k l),
        cut i j T (hij.trans hj) hij w w]
    simp only [sq]
    congr 2
    congr 1
    · rw [sum_comm]
      simp_rw [fun k => cut (L i) (L j) (L T) (hl (hij.trans hj)) (hl hij) (fun _ => v i k) (fun _ => v j k)]
      simp [Finset.mul_sum]
  have norm (i) (hi : i ≤ T) : ‖g i‖^2 = energy M (v i) + L i * coordinateSquare (v i) +
      (∑ k ∈ range i, (v i ⬝ᵥ z k)^2) + (∑ k ∈ range i, w k^2) := by
    rw [← real_inner_self_eq_norm_sq,dot i i le_rfl hi]
    simp [energy,coordinateSquare,dotProduct,sq]
  have ho (i j) (hi : N ≤ i) (hij : i ≤ j) (hj : j < T) : ⟪g i,g j⟫ = ‖g i‖^2 := by
    rw [← real_inner_self_eq_norm_sq,dot i j hij hj.le,dot i i le_rfl (hij.trans hj.le)]
    have h := hg i j hi hij hj
    simp only [mulVec_sub,dotProduct_sub,sub_dotProduct,mul_sub,sum_sub_distrib] at h
    linarith
  have h := restricted g N T hn C hc ho (fun i hi ht => (norm i ht.le).le.trans (hb i hi ht))
    (WithLp.toLp 2 X) 
  have hX : ‖(WithLp.toLp 2 X : EuclideanSpace ℝ I)‖^2 =
      (L T:ℝ)*coordinateSquare x+(∑ k ∈ range T,a k^2)+(∑ k ∈ range T,b k^2) := by
    rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    change X ⬝ᵥ X = _
    simp [X,I,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,coordinateSquare,sq,
      ← Fin.sum_univ_eq_sum_range]
  rw [hX] at h
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro i hi
  have ht := (mem_range.mp (mem_filter.mp hi).1).le
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm (WithLp.ofLp (WithLp.toLp 2 X : EuclideanSpace ℝ I))]
  suffices G i ⬝ᵥ X = (L i:ℝ)*(v i ⬝ᵥ x)+(∑ k ∈ range i,(v i ⬝ᵥ z k)*a k)+(∑ k ∈ range i,w k*b k) by
    rw [← this]; rfl
  simp only [dotProduct,G,X,I,Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr,
    Pi.zero_apply,mul_zero,sum_const_zero,zero_add]
  have cut' (n m : ℕ) (hnm : n ≤ m) (f h : ℕ → ℝ) :
      (∑ k : Fin m, (if k.val < n then f k else 0)*h k) =
      ∑ k ∈ range n, f k*h k := by simpa using cut n m m hnm hnm f h
  rw [cut' i T ht (fun k => ∑ l, v i l * z k l) a,cut' i T ht w b,sum_comm]
  simp_rw [fun k => cut' (L i) (L T) (hl ht) (fun _ => v i k) (fun _ => x k)]
  simp [Finset.mul_sum]
end TAC.Blocks
