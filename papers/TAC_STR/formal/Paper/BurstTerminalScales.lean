import Paper.BurstTransitionScales
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real Matrix Filter Asymptotics
open scoped BigOperators Topology
namespace Paper002.Moment.BurstWindow

-- latex/main.tex:318-322,1034-1038. Constants are uniform over every selected burst amplitude.
theorem uniform_log_power_by_burst_rpow (k r : ℕ) (γ₁ a : ℝ)
    (hγ₁ : 0<γ₁) (hγ₁1 : γ₁<1) (ha : 0<a) :
    ∀ ε : ℝ,0<ε → ∀ᶠ n in (atTop : Filter ℕ),∀ U : ℝ,((n:ℕ):ℝ)^γ₁≤U →
      (Real.log (Real.exp 1+((n:ℕ):ℝ)))^r≤
        ε*(U/(Real.log (Real.exp 1+((n:ℕ):ℝ)))^k)^a := by
  intro ε hε
  let β:=γ₁/2
  have hβ : 0<β:=by dsimp [β];linarith
  have hβγ : β<γ₁:=by dsimp [β];linarith
  have hs:=shifted_log_power_absorption r 0 (β*a) (by positivity)
  have hlower:=large_input_burst_noise_absorption k β γ₁ 1 1 hβγ hγ₁1 zero_lt_one zero_lt_one
  filter_upwards [hs.bound hε,hlower] with n hn hlow U hU
  have hn0 : 0≤((n:ℕ):ℝ):=Nat.cast_nonneg n
  have hκ : 0≤Real.log (Real.exp 1+((n:ℕ):ℝ)):=Real.log_nonneg (by
    have he : 1≤Real.exp 1:=Real.one_le_exp (by norm_num)
    linarith)
  have hlog : (Real.log (Real.exp 1+((n:ℕ):ℝ)))^r≤ε*((n:ℕ):ℝ)^(β*a):=by
    simpa only [Real.rpow_zero,one_mul,Real.norm_of_nonneg (pow_nonneg hκ r),
      Real.norm_of_nonneg (Real.rpow_nonneg hn0 _)] using hn
  have hJ : ((n:ℕ):ℝ)^β≤U/(Real.log (Real.exp 1+((n:ℕ):ℝ)))^k:=by
    have hh:=hlow U hU
    have hhh : ((n:ℕ):ℝ)^β≤min ((n:ℕ):ℝ) (U/(Real.log (Real.exp 1+((n:ℕ):ℝ)))^k):=by simpa only [one_mul] using hh
    exact hhh.trans (min_le_right _ _)
  have hpower:=Real.rpow_le_rpow (Real.rpow_nonneg hn0 β) hJ ha.le
  rw [←Real.rpow_mul hn0] at hpower
  exact hlog.trans (mul_le_mul_of_nonneg_left hpower hε.le)

-- This scalar estimate keeps the true ceil endpoint T and avoids an upper bound on the selected J.
theorem clock_noise_power_ratio_bound (J Λ γ : ℝ) (T : ℕ)
    (hJ : 1≤J) (hΛ : 1≤Λ) (hγ : 0≤γ) (hγ1 : γ≤1) (hT : (T:ℝ)≤2*J*Λ) :
    (J+(T:ℝ))^γ/J≤3*Λ/J^(1-γ) := by
  have hJ0 : 0<J:=lt_of_lt_of_le zero_lt_one hJ
  have hΛ0 : 0≤Λ:=zero_le_one.trans hΛ
  have hsum : J+(T:ℝ)≤3*J*Λ:=by nlinarith only [hT,mul_le_mul_of_nonneg_left hΛ hJ0.le]
  have hr:=Real.rpow_le_rpow (by positivity : 0≤J+(T:ℝ)) hsum hγ
  have hthree : (3:ℝ)^γ≤3:=by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hγ1
  have hlam : Λ^γ≤Λ:=by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hΛ hγ1
  have hprod : (3*J*Λ)^γ≤3*J^γ*Λ:=by
    rw [Real.mul_rpow (by positivity : 0≤3*J) hΛ0,Real.mul_rpow (by norm_num : (0:ℝ)≤3) hJ0.le]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hthree (Real.rpow_nonneg hJ0.le _)) hlam
      (Real.rpow_nonneg hΛ0 _) (by positivity)
  have hratio : J^γ/J=1/J^(1-γ):=by
    have he : J^(1-γ)*J^γ=J:=by
      rw [←Real.rpow_add hJ0,sub_add_cancel,Real.rpow_one]
    have hpow : 0<J^(1-γ):=Real.rpow_pos_of_pos hJ0 _
    apply (eq_div_iff hpow.ne').mpr
    rw [div_mul_eq_mul_div,mul_comm (J^γ),he,div_self hJ0.ne']
  calc
    _≤(3*J^γ*Λ)/J:=div_le_div_of_nonneg_right (hr.trans hprod) hJ0.le
    _=3*Λ*(J^γ/J):=by ring
    _=3*Λ/J^(1-γ):=by rw [hratio];ring

theorem uniform_terminal_noise_clock_small (k : ℕ) (γ₁ γ : ℝ)
    (hγ₁ : 0<γ₁) (hγ₁1 : γ₁<1) (hγ : 0≤γ) (hγ1 : γ<1) :
    ∀ ε : ℝ,0<ε → ∀ᶠ n in (atTop : Filter ℕ),∀ U : ℝ,((n:ℕ):ℝ)^γ₁≤U →
      let κ:=Real.log (Real.exp 1+((n:ℕ):ℝ))
      let J:=U/κ^k
      let Λ:=κ^(2*k)
      ∀T : ℕ,(T:ℝ)≤2*J*Λ → 1≤J → (J+(T:ℝ))^γ/J≤ε := by
  intro ε hε
  have hs:=uniform_log_power_by_burst_rpow k (2*k) γ₁ (1-γ) hγ₁ hγ₁1 (by linarith) (ε/3) (by positivity)
  filter_upwards [hs] with n hn U hU
  dsimp only
  intro T hT hJ
  have hκ : 1≤Real.log (Real.exp 1+((n:ℕ):ℝ)):=by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) n))
  have hΛ : 1≤(Real.log (Real.exp 1+((n:ℕ):ℝ)))^(2*k):=one_le_pow₀ hκ
  have hb:=clock_noise_power_ratio_bound _ _ γ T hJ hΛ hγ hγ1.le hT
  have hpow : 0<(U/(Real.log (Real.exp 1+((n:ℕ):ℝ)))^k)^(1-γ):=Real.rpow_pos_of_pos (by linarith) _
  have hlog:=hn U hU
  have hc : 3*(Real.log (Real.exp 1+((n:ℕ):ℝ)))^(2*k)≤ε*(U/(Real.log (Real.exp 1+((n:ℕ):ℝ)))^k)^(1-γ):=by linarith
  exact hb.trans ((div_le_iff₀ hpow).mpr hc)

end Paper002.Moment.BurstWindow
