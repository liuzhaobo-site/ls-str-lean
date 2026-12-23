import Paper.BurstCrossScales
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Filter Asymptotics
open scoped Topology
namespace Paper002.Moment.BurstWindow

theorem uniform_preburst_cross_square_small (k : ℕ) (a γ γ₁ C : ℝ)
    (hγ₁ : 0<γ₁) (ha : 1+2*a<2*γ₁) (hγ : 1+γ<2*γ₁) (hC : 0≤C) :
    ∀ε : ℝ,0<ε → ∀ᶠn : ℕ in atTop,∀(U X : ℝ),(n:ℝ)^γ₁≤U →
      X≤C*(1+(n:ℝ)^(1+2*a)+(n:ℝ)^(1+γ)) →
      X≤ε*(U/(Real.log (Real.exp 1+(n:ℝ)))^k)^2 := by
  intro ε hε
  let e:=ε/(3*(C+1))
  have he : 0<e:=by dsimp [e];positivity
  have h0:=uniform_burst_power_log_small (2*k) 0 0 (2*γ₁) (by linarith) e he
  have h1:=uniform_burst_power_log_small (2*k) 0 (1+2*a) (2*γ₁) ha e he
  have h2:=uniform_burst_power_log_small (2*k) 0 (1+γ) (2*γ₁) hγ e he
  filter_upwards [h0,h1,h2] with n hn0 hn1 hn2 U X hU hX
  have hn : 0≤(n:ℝ):=Nat.cast_nonneg n
  have hU0 : 0≤U:=(Real.rpow_nonneg hn γ₁).trans hU
  have hUsq : (n:ℝ)^(2*γ₁)≤U^2:=by
    rw [mul_comm (2:ℝ) γ₁,Real.rpow_mul hn,Real.rpow_two]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hn γ₁) hU 2
  have hJ : U^2/(Real.log (Real.exp 1+(n:ℝ)))^(2*k)=
      (U/(Real.log (Real.exp 1+(n:ℝ)))^k)^2:=by rw [div_pow,←pow_mul];congr 2;omega
  have hh0:=hn0 (U^2) hUsq
  have hh1:=hn1 (U^2) hUsq
  have hh2:=hn2 (U^2) hUsq
  simp only [Real.rpow_zero,pow_zero,mul_one,hJ] at hh0 hh1 hh2
  have hsum:=mul_le_mul_of_nonneg_left (add_le_add (add_le_add hh0 hh1) hh2) hC
  have heq : C*(3*e)≤ε:=by
    have heq : 3*(C+1)*e=ε:=by dsimp [e];field_simp
    nlinarith only [heq,he]
  have heps:=mul_le_mul_of_nonneg_right heq (sq_nonneg (U/(Real.log (Real.exp 1+(n:ℝ)))^k))
  nlinarith only [hX,hsum,heps]

end Paper002.Moment.BurstWindow
