import Paper.BurstBasicJoint
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

-- latex/main.tex:314-323,990: the logarithmic endpoint estimate is uniform in the selected input amplitude.
theorem burst_logarithmic_numerator_bound (k : ℕ) (C J κ : ℝ) (hC : 0≤C) (hJ : 1≤J) (hκ : 1≤κ) :
    C*κ+Real.log (Real.exp 1+C*J*κ^(2*k))≤
      (1+C+|Real.log (Real.exp 1+C)|+(2*k:ℕ))*κ+Real.log J := by
  have hJ0 : 0<J:=lt_of_lt_of_le zero_lt_one hJ
  have hκ0 : 0<κ:=lt_of_lt_of_le zero_lt_one hκ
  have hpow : 1≤κ^(2*k):=one_le_pow₀ hκ
  have hJpow : 1≤J*κ^(2*k):=by nlinarith only [hJ,hpow,mul_nonneg (sub_nonneg.mpr hJ) (sub_nonneg.mpr hpow)]
  have harg : Real.exp 1+C*J*κ^(2*k)≤(Real.exp 1+C)*J*κ^(2*k):=by
    have hh:=mul_le_mul_of_nonneg_left hJpow (Real.exp_nonneg 1)
    nlinarith only [hh]
  have hlog : Real.log (Real.exp 1+C*J*κ^(2*k))≤
      Real.log (Real.exp 1+C)+Real.log J+(2*k:ℕ)*Real.log κ := by
    have hh:=Real.log_le_log (by positivity : 0<Real.exp 1+C*J*κ^(2*k)) harg
    rw [Real.log_mul (by positivity : (Real.exp 1+C)*J≠0) (pow_pos hκ0 _).ne',
      Real.log_mul (by positivity : Real.exp 1+C≠0) hJ0.ne',Real.log_pow] at hh
    simpa only [mul_assoc] using hh
  have hlogκ : Real.log κ≤κ := (Real.log_le_sub_one_of_pos hκ0).trans (by linarith)
  have hcabs:=le_abs_self (Real.log (Real.exp 1+C))
  have hconst : |Real.log (Real.exp 1+C)|≤|Real.log (Real.exp 1+C)| *κ := by
    nlinarith only [mul_nonneg (abs_nonneg (Real.log (Real.exp 1+C))) (sub_nonneg.mpr hκ)]
  have hk:=mul_le_mul_of_nonneg_left hlogκ (Nat.cast_nonneg (α:=ℝ) (2*k))
  nlinarith only [hlog,hcabs,hconst,hk,hκ]

theorem uniform_burst_fir_ratio (k : ℕ) (γ₁ C : ℝ) (hγ₁ : 0<γ₁) (hγ₁1 : γ₁<1) (hC : 0≤C) :
    ∀ ε : ℝ,0<ε → ∀ᶠ n in (atTop : Filter ℕ),∀ U : ℝ,((n:ℕ):ℝ)^γ₁≤U →
      let κ:=Real.log (Real.exp 1+((n:ℕ):ℝ))
      let J:=U/κ^k
      C*κ+Real.log (Real.exp 1+C*J*κ^(2*k))≤ε*J := by
  intro ε hε
  let B:=1+C+|Real.log (Real.exp 1+C)|+(2*k:ℕ)
  have hB : 0<B:=by dsimp [B];positivity
  have hl : (fun x : ℝ=>Real.log x)=o[atTop] (fun x : ℝ=>x) := by
    simpa only [Real.rpow_one] using isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : (0:ℝ)<1)
  obtain ⟨L,hL⟩:=eventually_atTop.mp (hl.bound (by positivity : 0<ε/2))
  have hlarge:=large_input_burst_noise_absorption k 0 γ₁ 1 (1+|L|) hγ₁ hγ₁1 zero_lt_one (by positivity)
  have hp:=(shifted_log_power_absorption (k+1) 0 γ₁ hγ₁).bound (div_pos hε (by positivity : 0<2*B))
  filter_upwards [hlarge,hp,eventually_ge_atTop (1:ℕ)] with n hn hp hn1 U hU
  let κ:=Real.log (Real.exp 1+((n:ℕ):ℝ))
  let J:=U/κ^k
  have hκ : 1≤κ:=by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (by have hh:=Nat.cast_nonneg (α:=ℝ) n;linarith : Real.exp 1≤Real.exp 1+((n:ℕ):ℝ))
  have hκ0 : 0<κ:=lt_of_lt_of_le zero_lt_one hκ
  have hκp : 0<κ^k:=pow_pos hκ0 k
  have hJlarge : 1+|L|≤J := by
    have hh:=hn U hU
    simp only [Real.rpow_zero,mul_one,one_mul] at hh
    exact hh.trans (min_le_right _ _)
  have hJ : 1≤J := by linarith only [hJlarge,abs_nonneg L]
  have hJL : L≤J := by linarith only [hJlarge,le_abs_self L]
  have hlogJ : Real.log J≤(ε/2)*J := by
    have hh:=hL J hJL
    have hJ0:0≤J:=zero_le_one.trans hJ
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,abs_of_nonneg hJ0] using hh)
  have hpower : κ^(k+1)≤(ε/(2*B))*((n:ℕ):ℝ)^γ₁ := by
    have hp' : ‖κ^(k+1)‖≤(ε/(2*B))*‖((n:ℕ):ℝ)^γ₁‖ := by
      simpa only [Real.rpow_zero,one_mul] using hp
    simpa only [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hκ) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hp'
  have hbud : B*κ≤(ε/2)*J := by
    dsimp only [J]
    rw [←mul_div_assoc]
    apply (le_div_iff₀ hκp).mpr
    have hh:=mul_le_mul_of_nonneg_left hpower hB.le
    have hbu : B*(ε/(2*B))=ε/2:=by field_simp
    rw [←mul_assoc,hbu] at hh
    have hu:=mul_le_mul_of_nonneg_left hU (by positivity : 0≤ε/2)
    rw [pow_succ] at hh
    nlinarith only [hh,hu]
  have hh:=burst_logarithmic_numerator_bound k C J κ hC hJ hκ
  change C*κ+Real.log (Real.exp 1+C*J*κ^(2*k))≤ε*J
  nlinarith only [hh,hbud,hlogJ]

end Paper002.Moment.BurstWindow
