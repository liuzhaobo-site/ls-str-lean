import TAC.Actual9
import TAC.Hardy9
namespace TAC.Blocks
open Matrix Paper002 Paper002.Moment.BurstWindow Real Finset
set_option maxHeartbeats 2000000
-- main.tex 460–485. The optimal test vector at the later time is feasible
-- at the earlier time. The term involving the noise map therefore vanishes.
theorem physical_schur (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (hi : s.1.2.PosDef) (r w : ℕ → ℝ) (L : ℝ)
    (V : Mat (p+(q+1)) → Vec (p+(q+1))) (hv : optimal9 p q θ V)
    (N T : ℕ) (hn : 0 < N) (C : ℝ) (hc : 0 ≤ C) :
    let A := comparison9 p q θ s r L
    let v := fun i => V (A i)
    let z := ideal9 p q θ s r
    (∀ i, N ≤ i → i < T → energy (A i) (v i) + (∑ k ∈ range i,w k^2) ≤ C*i) →
    ∀ (x : Vec (p+(q+1))) (a b : ℕ → ℝ),
    (∑ t ∈ (range T).filter (N ≤ ·),
      (clock9 L t*(v t ⬝ᵥ x)+(∑ k ∈ range t, (v t ⬝ᵥ z k)*a k)+(∑ k ∈ range t, w k*b k))^2/(t:ℝ)^2) ≤
      24*C*(clock9 L T*coordinateSquare x+(∑ k ∈ range T,a k^2)+(∑ k ∈ range T,b k^2)) := by
  intro A v z hb x a b
  let l := fun t : ℕ => ⌊L+log (1+(t:ℝ))⌋₊
  have hl : Monotone l := by
    intro i j hij
    apply Nat.floor_mono
    apply add_le_add le_rfl
    apply log_le_log (by positivity)
    exact add_le_add le_rfl (Nat.cast_le.mpr hij)
  refine schur _ hi v z w l hl N T hn C hc ?_ ?_ x a b
  · intro i j _ _ _
    let u := v j - v i
    have hopt k := hv (A k) (comparison_pos p q θ s hi r L k)
    have hu : symbolMap p q θ u - impulseInputPolynomial p q u = 0 := by
      have he : impulseInputPolynomial p q u = impulseInputPolynomial p q (v j) - impulseInputPolynomial p q (v i) := by
        simp [u,impulseInputPolynomial,sub_mul,sum_sub_distrib]
      rw [he,show symbolMap p q θ u = _ from map_sub (symbolMap p q θ) (v j) (v i),sub_sub_sub_comm]
      exact sub_eq_zero.mpr ((hopt j).1.trans (hopt i).1.symm)
    have ho : (A i *ᵥ v i) ⬝ᵥ u = 0 := (hopt i).2.1 u hu
    have hh : (A i)ᵀ = A i := by simpa [A] using (comparison_pos p q θ s hi r L i).1.eq
    have he : v i ⬝ᵥ (A i *ᵥ u) = 0 := by rw [dotProduct_mulVec,← mulVec_transpose,hh]; exact ho
    have hn0 : (noiseRow p q θ)ᵀ *ᵥ u = 0 := by
      have hr := Arx.row_norm p q θ u
      rw [coordinate_square_euclidean] at hr
      have hzero : Arx.nv p q θ u = 0 := by ext; simp [Arx.nv,coeffVector,hu]
      rw [hzero,norm_zero,zero_pow (by norm_num)] at hr
      exact congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hr))
    change v i ⬝ᵥ ((information s.1.2 z i + (i:ℝ) • (noiseRow p q θ * (noiseRow p q θ)ᵀ)
      + (l i:ℝ) • (1 : Mat (p+(q+1)))) *ᵥ u) = 0 at he
    simp only [information,add_mulVec,smul_mulVec,← mulVec_mulVec,hn0,mulVec_zero,smul_zero,
      add_zero,one_mulVec,sum_mulVec,vecMulVec_mulVec,dotProduct_add,dotProduct_smul,
      smul_eq_mul,dotProduct_sum] at he
    have hsum : (∑ k ∈ range i, (v i ⬝ᵥ z k)*(u ⬝ᵥ z k)) =
        ∑ k ∈ range i, (v i ⬝ᵥ z k)*(z k ⬝ᵥ u) :=
      sum_congr rfl fun k _ => by rw [dotProduct_comm u]
    change v i ⬝ᵥ (s.1.2 *ᵥ u) + l i * (v i ⬝ᵥ u) + (∑ k ∈ range i, (v i ⬝ᵥ z k)*(u ⬝ᵥ z k)) = 0
    rw [hsum,add_right_comm]
    exact he
  · intro i hi' ht
    have h := hb i hi' ht
    unfold A at h
    rw [comparison_energy] at h
    have hsum : (∑ k ∈ range i, (v i ⬝ᵥ z k)^2) = ∑ k ∈ range i, (z k ⬝ᵥ v i)^2 :=
      sum_congr rfl fun k _ => by rw [dotProduct_comm]
    rw [hsum,add_right_comm (energy s.1.2 (v i))]
    refine le_trans (add_le_add ?_ le_rfl) h
    exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl
end TAC.Blocks
