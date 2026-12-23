import Paper.BurstKernelCombine
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Real Matrix
open scoped BigOperators
namespace Paper002.Moment.BurstWindow

-- latex/main.tex:1017-1024. Orthogonal directions use different actual homogeneous energies.
theorem projection_dot_energy_upper {d : ℕ} (P : Mat d) (hPs : Pᵀ=P) (hPi : P*P=P)
    (x y : Vec d) :
    (x ⬝ᵥ y)^2≤2*‖WithLp.toLp 2 (P*ᵥx)‖^2*‖WithLp.toLp 2 y‖^2+
      2*‖WithLp.toLp 2 (x-P*ᵥx)‖^2*‖WithLp.toLp 2 (y-P*ᵥy)‖^2 := by
  have hzero : P*ᵥ(x-P*ᵥx)=0 := by
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,hPi,sub_self]
  have horth : (x-P*ᵥx) ⬝ᵥ(P*ᵥy)=0 := by
    rw [dotProduct_mulVec,←Matrix.mulVec_transpose,hPs,hzero,zero_dotProduct]
  have he : x ⬝ᵥy=(P*ᵥx) ⬝ᵥy+(x-P*ᵥx) ⬝ᵥ(y-P*ᵥy) := by
    rw [dotProduct_sub,horth,sub_zero,sub_dotProduct]
    ring
  have hq:=GramCov.dot_square_le_energy (P*ᵥx) y
  have hk:=GramCov.dot_square_le_energy (x-P*ᵥx) (y-P*ᵥy)
  change ((P*ᵥx) ⬝ᵥy)^2≤coordinateSquare (P*ᵥx)*coordinateSquare y at hq
  change ((x-P*ᵥx) ⬝ᵥ(y-P*ᵥy))^2≤coordinateSquare (x-P*ᵥx)*coordinateSquare (y-P*ᵥy) at hk
  rw [coordinate_square_euclidean,coordinate_square_euclidean] at hq hk
  rw [he]
  nlinarith [sq_nonneg ((P*ᵥx) ⬝ᵥy-(x-P*ᵥx) ⬝ᵥ(y-P*ᵥy))]

theorem transition_homogeneous_gram_upper {d : ℕ} (P M : Mat d)
    (hPs : Pᵀ=P) (hPi : P*P=P) (a H L J Λ : ℝ)
    (ha : 0<a) (hH : 0≤H) (hL : 0≤L) (hJ : 0≤J) (hΛ : 1≤Λ)
    (hM : ∀ x : Vec d,a*(L*‖WithLp.toLp 2 x‖^2+J*‖WithLp.toLp 2 (P*ᵥx)‖^2)≤x ⬝ᵥ(M*ᵥx))
    (h : ℕ → Vec d) (T : ℕ)
    (hfull : (∑ j∈Finset.range T,‖WithLp.toLp 2 (h j)‖^2)≤H*J*Λ)
    (hkernel : (∑ j∈Finset.range T,‖WithLp.toLp 2 (h j-P*ᵥh j)‖^2)≤H*L) :
    ∀ x : Vec d,(∑ j∈Finset.range T,(x ⬝ᵥh j)^2)≤(2*H/a)*Λ*(x ⬝ᵥ(M*ᵥx)) := by
  intro x
  have hs:=Finset.sum_le_sum (fun j (_ : j∈Finset.range T)=>projection_dot_energy_upper P hPs hPi x (h j))
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at hs
  have hq:=mul_le_mul_of_nonneg_left hfull
    (mul_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg ‖WithLp.toLp 2 (P*ᵥx)‖))
  have hk:=mul_le_mul_of_nonneg_left hkernel
    (mul_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg ‖WithLp.toLp 2 (x-P*ᵥx)‖))
  have hsplit:=projection_norm_partition P hPs hPi x
  have hkerle : ‖WithLp.toLp 2 (x-P*ᵥx)‖^2≤‖WithLp.toLp 2 x‖^2 := by
    nlinarith [sq_nonneg ‖WithLp.toLp 2 (P*ᵥx)‖]
  have hΛker:=mul_le_mul_of_nonneg_right hΛ
    (mul_nonneg (mul_nonneg hH hL) (sq_nonneg ‖WithLp.toLp 2 (x-P*ᵥx)‖))
  have hker:=mul_le_mul_of_nonneg_left hkerle (mul_nonneg (mul_nonneg hH hL) (by linarith : 0≤Λ))
  have htotal : (∑ j∈Finset.range T,(x ⬝ᵥh j)^2)≤
      2*H*Λ*(L*‖WithLp.toLp 2 x‖^2+J*‖WithLp.toLp 2 (P*ᵥx)‖^2) := by
    nlinarith only [hs,hq,hk,hΛker,hker]
  have hm:=mul_le_mul_of_nonneg_left (hM x) (div_nonneg (mul_nonneg hH (by linarith : 0≤Λ)) ha.le)
  have he : (H*Λ/a)*(a*(L*‖WithLp.toLp 2 x‖^2+J*‖WithLp.toLp 2 (P*ᵥx)‖^2))=
      H*Λ*(L*‖WithLp.toLp 2 x‖^2+J*‖WithLp.toLp 2 (P*ᵥx)‖^2) := by field_simp
  rw [he] at hm
  have hright : (2*H/a)*Λ*(x ⬝ᵥ(M*ᵥx))=2*((H*Λ/a)*(x ⬝ᵥ(M*ᵥx))) := by ring
  rw [hright]
  linarith only [htotal,hm]

-- This is the actual upper sandwich for the sum of the homogeneous and forced Gram increments.
theorem transition_full_gram_upper {d : ℕ} (P M : Mat d)
    (hPs : Pᵀ=P) (hPi : P*P=P) (a H L J Λ F : ℝ)
    (ha : 0<a) (hH : 0≤H) (hL : 0≤L) (hJ : 0≤J) (hΛ : 1≤Λ)
    (hM : ∀ x : Vec d,a*(L*‖WithLp.toLp 2 x‖^2+J*‖WithLp.toLp 2 (P*ᵥx)‖^2)≤x ⬝ᵥ(M*ᵥx))
    (h f : ℕ → Vec d) (T : ℕ)
    (hfull : (∑ j∈Finset.range T,‖WithLp.toLp 2 (h j)‖^2)≤H*J*Λ)
    (hkernel : (∑ j∈Finset.range T,‖WithLp.toLp 2 (h j-P*ᵥh j)‖^2)≤H*L)
    (hforced : (∑ j∈Finset.range T,‖WithLp.toLp 2 (f j)‖^2)≤F) :
    ∀ x : Vec d,x ⬝ᵥ((M+GramCov.referenceGram (fun j : Fin T=>h j+f j))*ᵥx)≤
      (1+(4*H/a)*Λ)*(x ⬝ᵥ(M*ᵥx))+2*F*‖WithLp.toLp 2 x‖^2 := by
  intro x
  have hh:=transition_homogeneous_gram_upper P M hPs hPi a H L J Λ ha hH hL hJ hΛ hM h T hfull hkernel x
  have hs : (∑ j∈Finset.range T,(x ⬝ᵥ(h j+f j))^2)≤
      2*(∑ j∈Finset.range T,(x ⬝ᵥh j)^2)+2*(∑ j∈Finset.range T,(x ⬝ᵥf j)^2) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    rw [dotProduct_add]
    nlinarith [sq_nonneg (x ⬝ᵥh j-x ⬝ᵥf j)]
  have hf : (∑ j∈Finset.range T,(x ⬝ᵥf j)^2)≤F*‖WithLp.toLp 2 x‖^2 := by
    calc
      _≤∑ j∈Finset.range T,‖WithLp.toLp 2 (f j)‖^2*‖WithLp.toLp 2 x‖^2 := by
        apply Finset.sum_le_sum
        intro j hj
        have hc:=GramCov.dot_square_le_energy x (f j)
        change _≤coordinateSquare x*coordinateSquare (f j) at hc
        rw [coordinate_square_euclidean,coordinate_square_euclidean] at hc
        nlinarith only [hc]
      _=(∑ j∈Finset.range T,‖WithLp.toLp 2 (f j)‖^2)*‖WithLp.toLp 2 x‖^2 := (Finset.sum_mul ..).symm
      _≤_:=mul_le_mul_of_nonneg_right hforced (sq_nonneg _)
  rw [Matrix.add_mulVec,dotProduct_add,GramCov.reference_gram_quadratic]
  have he : (∑ j : Fin T,((h j.val+f j.val) ⬝ᵥx)^2)=
      ∑ j∈Finset.range T,(x ⬝ᵥ(h j+f j))^2 := by
    calc
      _=∑ j : Fin T,(x ⬝ᵥ(h j.val+f j.val))^2 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [dotProduct_comm]
      _= _ := Fin.sum_univ_eq_sum_range (fun j : ℕ=>(x ⬝ᵥ(h j+f j))^2) T
  rw [he]
  have heq : (4*H/a)*Λ*(x ⬝ᵥ(M*ᵥx))=2*((2*H/a)*Λ*(x ⬝ᵥ(M*ᵥx))) := by ring
  nlinarith only [hh,hs,hf,heq]

end Paper002.Moment.BurstWindow
