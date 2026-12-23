import Paper.BurstInformationApplication
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

-- Source: latex/main.tex:300-310,988-990. Arbitrary fixed logarithmic powers.
theorem shifted_log_power_absorption (k : ℕ) (a b : ℝ) (hab : a<b) :
    (fun n : ℕ => ((n:ℕ):ℝ)^a*(Real.log (Real.exp 1+((n:ℕ):ℝ)))^k)=o[atTop]
      (fun n : ℕ => ((n:ℕ):ℝ)^b) := by
  have hg := (isBigO_refl (fun x : ℝ => x^a) atTop).mul_isLittleO
    (isLittleO_log_rpow_rpow_atTop (k:ℝ) (sub_pos.mpr hab))
  have hg' : (fun x : ℝ => x^a*(Real.log x)^k)=o[atTop] (fun x : ℝ => x^b) := by
    apply hg.congr'
    · exact Filter.Eventually.of_forall (fun x => by
        change x^a*(Real.log x)^(k:ℝ)=x^a*(Real.log x)^k
        rw [Real.rpow_natCast])
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      rw [←Real.rpow_add hx]
      congr 1
      ring
  have hnat := hg'.comp_tendsto tendsto_natCast_atTop_atTop
  have hbound : (fun n : ℕ => ((n:ℕ):ℝ)^a*(Real.log (Real.exp 1+((n:ℕ):ℝ)))^k)=O[atTop]
      (fun n : ℕ => ((n:ℕ):ℝ)^a*(Real.log ((n:ℕ):ℝ))^k) := by
    apply IsBigO.of_bound ((2:ℝ)^k)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (Real.exp 1+2))] with n hn
    have hn0 : 0≤((n:ℕ):ℝ) := Nat.cast_nonneg n
    have hn1 : 1≤((n:ℕ):ℝ) := by linarith [Real.exp_pos 1]
    have hlog : 0≤Real.log ((n:ℕ):ℝ) := Real.log_nonneg hn1
    have hκ : 0≤Real.log (Real.exp 1+((n:ℕ):ℝ)) := by
      apply Real.log_nonneg
      linarith [Real.exp_pos 1]
    have harg : Real.exp 1+((n:ℕ):ℝ)≤((n:ℕ):ℝ)^2 := by
      nlinarith only [hn,Real.exp_pos 1,mul_nonneg hn0 (show 0≤((n:ℕ):ℝ)-2 by linarith [Real.exp_pos 1])]
    have hlogbound : Real.log (Real.exp 1+((n:ℕ):ℝ))≤2*Real.log ((n:ℕ):ℝ) := by
      simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity : 0<Real.exp 1+((n:ℕ):ℝ)) harg
    have hp := pow_le_pow_left₀ hκ hlogbound k
    rw [mul_pow] at hp
    have hm := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hn0 a)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hn0 a) (pow_nonneg hκ k)),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hn0 a) (pow_nonneg hlog k))]
    nlinarith only [hm]
  exact hbound.trans_isLittleO hnat

theorem large_input_burst_noise_absorption (k : ℕ) (γ γ₁ c C : ℝ)
    (hγ : γ<γ₁) (hγ₁ : γ₁<1) (hc : 0<c) (hC : 0<C) :
    ∀ᶠ n in (atTop : Filter ℕ),∀ U : ℝ,((n:ℕ):ℝ)^γ₁≤U →
      C*((n:ℕ):ℝ)^γ≤c*min ((n:ℕ):ℝ)
        (U/(Real.log (Real.exp 1+((n:ℕ):ℝ)))^k) := by
  have hplain := shifted_log_power_absorption 0 γ 1 (hγ.trans hγ₁)
  have hlog := shifted_log_power_absorption k γ γ₁ hγ
  filter_upwards [hplain.bound (div_pos hc hC),hlog.bound (div_pos hc hC),eventually_ge_atTop (1:ℕ)] with n hn1 hn2 hn U hU
  have hn0 : 0≤((n:ℕ):ℝ) := Nat.cast_nonneg n
  have hκ : 1≤Real.log (Real.exp 1+((n:ℕ):ℝ)) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1≤Real.exp 1+((n:ℕ):ℝ))
  have hp0 : 0<(Real.log (Real.exp 1+((n:ℕ):ℝ)))^k := pow_pos (lt_of_lt_of_le zero_lt_one hκ) k
  have hfirst : C*((n:ℕ):ℝ)^γ≤c*((n:ℕ):ℝ) := by
    have he : ((n:ℕ):ℝ)^γ≤(c/C)*((n:ℕ):ℝ) := by
      simpa only [pow_zero,mul_one,Real.rpow_one,Real.norm_of_nonneg (Real.rpow_nonneg hn0 γ),Real.norm_of_nonneg hn0] using hn1
    have hm := mul_le_mul_of_nonneg_left he hC.le
    have hcC : C*(c/C)=c := mul_div_cancel₀ _ hC.ne'
    nlinarith only [hm,hcC]
  have hsecond : C*((n:ℕ):ℝ)^γ≤c*(U/(Real.log (Real.exp 1+((n:ℕ):ℝ)))^k) := by
    have he : ((n:ℕ):ℝ)^γ*(Real.log (Real.exp 1+((n:ℕ):ℝ)))^k≤(c/C)*((n:ℕ):ℝ)^γ₁ := by
      simpa only [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hn0 γ) hp0.le),Real.norm_of_nonneg (Real.rpow_nonneg hn0 γ₁)] using hn2
    have hm := mul_le_mul_of_nonneg_left he hC.le
    have hcC : C*(c/C)=c := mul_div_cancel₀ _ hC.ne'
    have hu := mul_le_mul_of_nonneg_left hU hc.le
    rw [←mul_div_assoc]
    apply (le_div_iff₀ hp0).mpr
    have hm' : C*((n:ℕ):ℝ)^γ*(Real.log (Real.exp 1+((n:ℕ):ℝ)))^k≤c*((n:ℕ):ℝ)^γ₁ := by
      calc
        _=C*(((n:ℕ):ℝ)^γ*(Real.log (Real.exp 1+((n:ℕ):ℝ)))^k) := by ring
        _≤C*((c/C)*((n:ℕ):ℝ)^γ₁) := hm
        _=c*((n:ℕ):ℝ)^γ₁ := by rw [←mul_assoc,hcC]
    exact hm'.trans hu
  rcases le_total ((n:ℕ):ℝ) (U/(Real.log (Real.exp 1+((n:ℕ):ℝ)))^k) with h|h
  · simpa only [min_eq_left h] using hfirst
  · simpa only [min_eq_right h] using hsecond

end Paper002.Moment.BurstWindow
