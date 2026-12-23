import Paper.BurstScaleAbsorption
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Real Matrix Filter Asymptotics
open scoped BigOperators Topology
namespace Paper002.Moment.BurstWindow

-- latex/main.tex:1026-1055 and (4.8). Uniform in every selected input, without an upper bound on its size.
theorem uniform_burst_log_power_small (k r : ℕ) (γ₁ : ℝ) (hγ₁ : 0<γ₁) (hγ₁1 : γ₁<1) :
    ∀ ε : ℝ,0<ε → ∀ᶠ n in (atTop : Filter ℕ),∀ U : ℝ,((n:ℕ):ℝ)^γ₁≤U →
      (Real.log (Real.exp 1+((n:ℕ):ℝ)))^r≤
        ε*min ((n:ℕ):ℝ) (U/(Real.log (Real.exp 1+((n:ℕ):ℝ)))^k) := by
  intro ε hε
  have hg : 0<γ₁/2 := by linarith
  have hsmall:=shifted_log_power_absorption r 0 (γ₁/2) hg
  have hpower:=hsmall.bound zero_lt_one
  have hmin:=large_input_burst_noise_absorption k (γ₁/2) γ₁ ε 1 (by linarith) hγ₁1 hε zero_lt_one
  filter_upwards [hpower,hmin] with n hp hm U hU
  have hn : 0≤((n:ℕ):ℝ):=Nat.cast_nonneg _
  have hκ : 0≤Real.log (Real.exp 1+((n:ℕ):ℝ)):=Real.log_nonneg (by
    have he : 1≤Real.exp 1 := Real.one_le_exp (by norm_num)
    linarith)
  have hpow : (Real.log (Real.exp 1+((n:ℕ):ℝ)))^r≤((n:ℕ):ℝ)^(γ₁/2) := by
    simpa only [Real.rpow_zero,one_mul,Real.norm_of_nonneg (pow_nonneg hκ r),Real.norm_of_nonneg (Real.rpow_nonneg hn _)] using hp
  exact hpow.trans (by simpa only [one_mul] using hm U hU)

theorem transition_scale_numerator_bound (κ R : ℝ) (k : ℕ) (hκ : 1≤κ) (hR : 0≤R) :
    (κ^(2*k))^2*(κ+R+κ^(2*k))≤(2+R)*κ^(6*k+1) := by
  have hκ0 : 0≤κ:=zero_le_one.trans hκ
  have hp₁ : κ^(4*k+1)≤κ^(6*k+1):=pow_le_pow_right₀ hκ (by omega)
  have hp₂ : κ^(4*k)≤κ^(6*k+1):=pow_le_pow_right₀ hκ (by omega)
  have hp₃ : κ^(6*k)≤κ^(6*k+1):=pow_le_pow_right₀ hκ (by omega)
  have hm:=mul_le_mul_of_nonneg_left hp₂ hR
  have he : (κ^(2*k))^2*(κ+R+κ^(2*k))=κ^(4*k+1)+R*κ^(4*k)+κ^(6*k) := by
    simp only [mul_add,add_mul,←pow_add,←pow_mul]
    ring_nf
  rw [he]
  nlinarith only [hp₁,hp₃,hm]

theorem uniform_transition_scale_small (k : ℕ) (γ₁ R C : ℝ)
    (hγ₁ : 0<γ₁) (hγ₁1 : γ₁<1) (hR : 0≤R) (hC : 0<C) :
    ∀ ε : ℝ,0<ε → ∀ᶠ n in (atTop : Filter ℕ),∀ U : ℝ,((n:ℕ):ℝ)^γ₁≤U →
      let κ:=Real.log (Real.exp 1+((n:ℕ):ℝ))
      let Λ:=κ^(2*k)
      C*Λ^2*(κ+R+Λ)≤ε*min ((n:ℕ):ℝ) (U/κ^k) := by
  intro ε hε
  have hden : 0<C*(2+R):=by positivity
  have hs:=uniform_burst_log_power_small k (6*k+1) γ₁ hγ₁ hγ₁1 (ε/(C*(2+R))) (by positivity)
  filter_upwards [hs] with n hn U hU
  dsimp only
  let κ:=Real.log (Real.exp 1+((n:ℕ):ℝ))
  have hκ : 1≤κ := by
    dsimp [κ]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) n))
  have hb:=transition_scale_numerator_bound κ R k hκ hR
  have hm:=mul_le_mul_of_nonneg_left (hn U hU) hden.le
  have hc:=mul_le_mul_of_nonneg_left hb hC.le
  have he : (C*(2+R))*(ε/(C*(2+R)))=ε := mul_div_cancel₀ _ hden.ne'
  dsimp only [κ] at hc hm
  rw [←mul_assoc,he] at hm
  nlinarith only [hc,hm]

end Paper002.Moment.BurstWindow
