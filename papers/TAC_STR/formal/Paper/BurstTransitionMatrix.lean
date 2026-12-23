import Paper.BurstTransitionSandwich
import Paper.BurstTransitionUpper
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Real Matrix
open scoped BigOperators
namespace Paper002.Moment.BurstWindow

theorem finite_gram_quadratic_energy {d : ℕ} (φ : ℕ → Vec d) (T : ℕ) (x : Vec d) :
    x ⬝ᵥ(GramCov.referenceGram (fun j : Fin T=>φ j.val)*ᵥx)≤
      (∑ j∈Finset.range T,‖WithLp.toLp 2 (φ j)‖^2)*‖WithLp.toLp 2 x‖^2 := by
  rw [GramCov.reference_gram_quadratic,←Fin.sum_univ_eq_sum_range (fun j : ℕ=>‖WithLp.toLp 2 (φ j)‖^2) T,
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hc:=GramCov.dot_square_le_energy (φ j.val) x
  change _≤coordinateSquare (φ j.val)*coordinateSquare x at hc
  rw [coordinate_square_euclidean,coordinate_square_euclidean] at hc
  exact hc

-- latex/main.tex:1017-1024, (C.5). Same initial matrix, same two responses, same kernel occupation event.
theorem transition_matrix_sandwich (a b H : ℝ) (ha : 0<a) (hb : 0<b) (hH : 0≤H) :
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ (d : ℕ) (P M : Mat d),
      Pᵀ=P → P*P=P → ∀ L J Λ t R D : ℝ,
      0≤L → 0≤J → 1≤Λ → 0≤t → t≤J*Λ →
      0≤R → R≤J*Λ → 0≤D → D≤a*L/2 →
      (∀ x : Vec d,a*(L*‖WithLp.toLp 2 x‖^2+J*‖WithLp.toLp 2 (P*ᵥx)‖^2)≤x ⬝ᵥ(M*ᵥx)) →
      ∀ (h f : ℕ → Vec d) (T : ℕ),(T:ℝ)=t →
      (∑ j∈Finset.range T,‖WithLp.toLp 2 (h j)‖^2)≤H*J*Λ →
      (∑ j∈Finset.range T,‖WithLp.toLp 2 (h j-P*ᵥh j)‖^2)≤H*L →
      (∑ j∈Finset.range T,‖WithLp.toLp 2 (f j)‖^2)≤H*(t+R) →
      (∀ x : Vec d,(b*t-D)*‖WithLp.toLp 2 (x-P*ᵥx)‖^2≤
        (x-P*ᵥx) ⬝ᵥ(GramCov.referenceGram (fun j : Fin T=>h j+f j)*ᵥ(x-P*ᵥx))) →
      ∀ x : Vec d,
      c*(L+t/Λ)*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ((M+GramCov.referenceGram (fun j : Fin T=>h j+f j))*ᵥx) ∧
      x ⬝ᵥ((M+GramCov.referenceGram (fun j : Fin T=>h j+f j))*ᵥx)≤
        (1+C*Λ)*(x ⬝ᵥ(M*ᵥx))+C*(t+R)*‖WithLp.toLp 2 x‖^2 := by
  obtain ⟨c,hc,hlower⟩:=transition_information_lower a b (6*H) ha hb (by positivity)
  let C:=1+4*H/a+2*H
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨c,C,hc,hC,?_⟩
  intro d P M hPs hPi L J Λ t R D hL hJ hΛ ht htJ hR hRJ hD hDL hM h f T hT hfull hkernel hforced hocc x
  let S:=GramCov.referenceGram (fun j : Fin T=>h j+f j)
  have hS : S.PosSemidef:=GramCov.reference_gram_positive _
  have hMpos (z : Vec d) : 0≤z ⬝ᵥ(M*ᵥz) :=
    (mul_nonneg ha.le (add_nonneg (mul_nonneg hL (sq_nonneg _)) (mul_nonneg hJ (sq_nonneg _)))).trans (hM z)
  have hsum : (∑ j∈Finset.range T,‖WithLp.toLp 2 (h j+f j)‖^2)≤6*H*J*Λ := by
    have hs : (∑ j∈Finset.range T,‖WithLp.toLp 2 (h j+f j)‖^2)≤
        2*(∑ j∈Finset.range T,‖WithLp.toLp 2 (h j)‖^2)+2*(∑ j∈Finset.range T,‖WithLp.toLp 2 (f j)‖^2) := by
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j hj
      have ha₀:=norm_add_le (WithLp.toLp 2 (h j)) (WithLp.toLp 2 (f j))
      have he : WithLp.toLp 2 (h j+f j)=WithLp.toLp 2 (h j)+WithLp.toLp 2 (f j):=rfl
      rw [he]
      nlinarith [sq_nonneg (‖WithLp.toLp 2 (h j)‖-‖WithLp.toLp 2 (f j)‖),norm_nonneg (WithLp.toLp 2 (h j)+WithLp.toLp 2 (f j))]
    have htH:=mul_le_mul_of_nonneg_left htJ hH
    have hRH:=mul_le_mul_of_nonneg_left hRJ hH
    nlinarith only [hs,hfull,hforced,htH,hRH]
  have hupper (z : Vec d) : z ⬝ᵥ(S*ᵥz)≤6*H*J*Λ*‖WithLp.toLp 2 z‖^2 :=
    (finite_gram_quadratic_energy (fun j=>h j+f j) T z).trans
      (mul_le_mul_of_nonneg_right hsum (sq_nonneg _))
  refine ⟨hlower d P M S hPs hPi hS L J Λ t D hL hJ hΛ ht htJ hD hDL hM hupper hocc x,?_⟩
  have hu:=transition_full_gram_upper P M hPs hPi a H L J Λ (H*(t+R)) ha hH hL hJ hΛ hM h f T hfull hkernel hforced x
  have hc₁ : 4*H/a≤C := by dsimp [C];linarith
  have hc₂ : 2*H≤C := by
    dsimp [C]
    linarith [div_nonneg (mul_nonneg (show (0:ℝ)≤4 by norm_num) hH) ha.le]
  have hcm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₁ (by linarith : 0≤Λ)) (hMpos x)
  have hcf:=mul_le_mul_of_nonneg_right hc₂
    (mul_nonneg (add_nonneg ht hR) (sq_nonneg ‖WithLp.toLp 2 x‖))
  exact hu.trans (by nlinarith only [hcm,hcf])

end Paper002.Moment.BurstWindow
