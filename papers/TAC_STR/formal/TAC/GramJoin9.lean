import TAC.WindowJoin9
import TAC.Diagonal9
namespace TAC.Arx
open Paper002 Paper002.Moment.BurstWindow Matrix Finset
set_option maxHeartbeats 2000000

-- main.tex 535–541. Bound each discarded row at the actual estimate.
theorem tail_row (p q : ℕ) (θ : Vec (p+(q+1))) :
    ∃ B : ℝ, 0 < B ∧ ∀ a x : Vec (p+(q+1)), ‖a-θ‖ ≤ 1 →
      coordinateSquare ((noiseRow p q a)ᵀ *ᵥ x) ≤ B * coordinateSquare x := by
  obtain ⟨M,hM,hu⟩ := row_bounds p q θ 0
  refine ⟨1+M^2,by positivity,?_⟩
  intro a x ha
  have hb := (hu 0 0 a (by simp) ha).2
  let A := noiseRow p q a
  let y := Aᵀ *ᵥ x
  have hy : coordinateSquare y = x ⬝ᵥ (A *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]
    simp [y,dotProduct,coordinateSquare,sq]
  have h := dot_square_coordinate_bound x (A *ᵥ y)
  rw [← hy] at h
  have hx : 0 ≤ coordinateSquare x := sum_nonneg fun _ _ => sq_nonneg _
  have hY : 0 ≤ coordinateSquare y := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : coordinateSquare (A *ᵥ y) ≤ M^2 * coordinateSquare y := by
    rw [coordinate_square_euclidean,coordinate_square_euclidean,← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact ((GramCov.euclideanOperator A).le_opNorm (WithLp.toLp 2 y)).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  change coordinateSquare y ≤ _
  rcases hY.eq_or_lt with h0|hp
  · rw [← h0]; positivity
  apply le_of_mul_le_mul_right _ hp
  linarith [mul_le_mul_of_nonneg_left h1 hx,mul_nonneg hx hp.le]

-- main.tex 521–559. Combine the actual window comparison with product separation.
theorem gram_join (p q : ℕ) (θ : Vec (p+(q+1))) (c R m B J K : ℝ)
    (hc : 0<c) (hr : 0≤R) (hm : 0<m) (hb : 0≤B) (hj : 0<J) (hk : 1≤K) :
    ∃ H : ℝ, 0 < H ∧ ∀ (T : ℕ) (a : ℕ → Vec (p+(q+1))) (x : Vec (p+(q+1)))
      (M M₀ L₀ L Z δ : ℝ) (V X : ℕ → Vec (p+(q+1))),
      let h := p+q
      let Y := ∑ j ∈ range (T-h), (x ⬝ᵥ V j)^2
      let z := coordinateSquare x
      let b := bv p q x
      let v := nv p q θ x
      let e := fun j => nv p q θ (a j-θ)
      let U := M+δ*L*z
      0 ≤ L → 0 ≤ Z → 0 ≤ δ → δ ≤ 1 → H*δ ≤ 1/2 →
      1 ≤ L₀ → L₀*z ≤ M₀ → M₀ ≤ M → L ≤ L₀+T →
      ‖b‖^2 ≤ z → ‖v‖^2 ≤ J*z → z ≤ J*(‖v‖^2+‖b‖^2) →
      (∀ j < T, ‖a j-θ‖ ≤ 1 ∧ m ≤ ‖bv p q (a j)‖^2 ∧ ‖bv p q (a j)‖^2 ≤ B) →
      (∀ j ∈ Ico (T/2) T, (T:ℝ)*‖e j‖^2 ≤ K*δ^2*L) →
      L ≤ K*(L₀ + ∑ j ∈ range T, ‖e j‖^2) →
      c * (∑ j ∈ range (T-h), ((x ⬝ᵥ V j)^2 + coordinateSquare ((noiseRow p q (a j))ᵀ *ᵥ x))) ≤
          R*z + ∑ j ∈ range (T-h), (x ⬝ᵥ X j)^2 →
      (∑ j ∈ range (T-h), (x ⬝ᵥ X j)^2) ≤ K*U →
      Z ≤ K*(U+Y) →
      M₀+Z+T*‖v‖^2+L*z ≤ (1+6*H)*M := by
  obtain ⟨D,hd,ht⟩ := tail_row p q θ
  have hk' : 0 < K := by linarith
  obtain ⟨C,hC,hw⟩ := diagonal p q θ c R (D+K) hc hr (by positivity)
  obtain ⟨H,hH,hg⟩ := gram_from_diagonal (q+1) (p+q+1) m B (K+C*K) J hm hb (by positivity) hj
  refine ⟨H,hH,?_⟩
  intro T a x M M₀ L₀ L Z δ V X h Y z b v e U hl hz hδ hδ1 hs h0 hprior hM hL hbx hvx hdir ha he hlow hrow hupper hinv
  have hx : 0 ≤ z := sum_nonneg fun _ _ => sq_nonneg _
  have hxx := (le_mul_of_one_le_left hx h0).trans hprior
  have hu : z ≤ U := (hxx.trans hM).trans (le_add_of_nonneg_right (by positivity))
  have hU := hx.trans hu
  have hU' : U ≤ K*U := le_mul_of_one_le_left hU hk
  have hy : 0 ≤ Y := sum_nonneg fun _ _ => sq_nonneg _
  rw [sum_add_distrib] at hrow
  have Hdiag := hw T a x (K*U) Y Z (by positivity) (hu.trans hU') hy
    (fun j hj => (ht _ x (ha j hj).1).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hk'.le) hx))
    (hrow.trans (add_le_add le_rfl hupper))
    (hinv.trans (mul_le_mul (le_add_of_nonneg_left hd.le) (add_le_add hU' le_rfl)
      (by positivity) (by positivity)))
  apply hg T (fun j => bv p q (a j)) b v e M M₀ L₀ L Z z δ hl hz hδ hδ1 hs
    (hx.trans hxx) hprior hM hL hbx hvx hdir (fun j hj => (ha j hj).2)
  · intro j hj
    exact (he j hj).trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
  · exact hlow.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (add_nonneg (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)))
  · exact Hdiag.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hk'.le) hU)
end TAC.Arx
