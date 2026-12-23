import Paper.BurstTransitionNormalization
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.Operator
namespace Paper002.Moment.BurstWindow

-- latex/main.tex:1026-1033, (C.6). Actual matrix sandwich and original uniform LS bound imply the uniform parameter estimate.
theorem transition_ls_parameter_bound (d : ℕ) (a c C A K : ℝ)
    (ha : 0<a) (hc : 0<c) (hC : 0≤C) (hA : 0≤A) (hK : 0≤K) :
    ∃ B : ℝ,0<B ∧ ∀ (M₀ M : Mat d) (x : Vec d) (κ R Λ L t : ℝ),
      M₀.PosDef → M.PosDef → M₀≤M →
      0≤κ → 0≤R → 1≤Λ → 1≤L → 0≤t →
      (a*L) • (1:Mat d)≤M₀ →
      M≤(1+C*Λ) • M₀+(C*(t+R)) • (1:Mat d) →
      c*(L+t/Λ)*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M*ᵥx) →
      x ⬝ᵥ(M*ᵥx)≤K*(A*κ+R+Real.log (M.det/M₀.det)) →
      ‖WithLp.toLp 2 x‖^2≤B*(κ+R+Λ)/L := by
  let D:=(d:ℝ)*C*(1+1/a)
  let K₀:=1+K*(1+A+D)
  have hD : 0≤D:=by dsimp [D];positivity
  have hK₀ : 0<K₀:=by dsimp [K₀];positivity
  refine ⟨2*K₀/c,by positivity,?_⟩
  intro M₀ M x κ R Λ L t hM₀ hM hmono hκ hR hΛ hL ht hlower hupper hcoercive hLS
  have hL0 : 0<L:=zero_lt_one.trans_le hL
  have hΛ0 : 0≤Λ:=zero_le_one.trans hΛ
  have hd:=transition_log_determinant M₀ M hM₀ hM hmono (a*L) Λ t R C
    (mul_pos ha hL0) hΛ0 ht hR hC hlower hupper
  have hDa : (d:ℝ)*C≤D := by
    dsimp [D]
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hC) (div_nonneg (show (0:ℝ)≤1 by norm_num) ha.le)]
  have hDb : (d:ℝ)*C/a≤D := by
    dsimp [D]
    have he : (d:ℝ)*C*(1+1/a)=(d:ℝ)*C+(d:ℝ)*C/a := by ring
    rw [he]
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hC)
  have hlog : Real.log (M.det/M₀.det)≤D*(Λ+(t+R)/L) := by
    have hm₁:=mul_le_mul_of_nonneg_right hDa hΛ0
    have hm₂:=mul_le_mul_of_nonneg_right hDb (div_nonneg (add_nonneg ht hR) hL0.le)
    have he : (d:ℝ)*C*(Λ+(t+R)/(a*L))=(d:ℝ)*C*Λ+((d:ℝ)*C/a)*((t+R)/L) := by ring
    rw [he] at hd
    nlinarith only [hd,hm₁,hm₂]
  have hKA : K*A≤K₀ := by dsimp [K₀];nlinarith [mul_nonneg hK hD]
  have hKK : K≤K₀ := by dsimp [K₀];nlinarith [mul_nonneg hK hA,mul_nonneg hK hD]
  have hKD : K*D≤K₀ := by dsimp [K₀];nlinarith [mul_nonneg hK hA]
  have hV : x ⬝ᵥ(M*ᵥx)≤K₀*(κ+R+Λ+(t+R)/L) := by
    have hlogs:=mul_le_mul_of_nonneg_left hlog hK
    have hb₁:=mul_le_mul_of_nonneg_right hKA hκ
    have hb₂:=mul_le_mul_of_nonneg_right hKK hR
    have hb₃:=mul_le_mul_of_nonneg_right hKD hΛ0
    have hb₄:=mul_le_mul_of_nonneg_right hKD (div_nonneg (add_nonneg ht hR) hL0.le)
    nlinarith only [hLS,hlogs,hb₁,hb₂,hb₃,hb₄]
  exact transition_normalized_energy_bound c K₀ κ R Λ L t (x ⬝ᵥ(M*ᵥx)) ‖WithLp.toLp 2 x‖
    hc hK₀.le hκ hR hΛ hL ht hcoercive hV

end Paper002.Moment.BurstWindow
