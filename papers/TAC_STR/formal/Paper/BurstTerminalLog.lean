import Paper.BurstTransitionScales
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Real Matrix Filter Asymptotics
open scoped BigOperators Topology
namespace Paper002.Moment.BurstWindow

-- latex/main.tex:1034-1038. The original information norm may grow with J; the normalized logarithm still has one uniform constant.
theorem terminal_logarithmic_budget_bound (r : ℕ) (c C : ℝ) (hc : 0<c) (hC : 0≤C) :
    ∃B : ℝ,0<B ∧ ∀(n J H : ℝ),0≤n → 1≤J → 0≤H →
      let κ:=Real.log (Real.exp 1+n)
      H≤C*(n+J)*κ^r → 1+Real.log (1+(1+H)/(c*J))≤B*κ := by
  let D:=(c+1+C)/c
  have hD : 0<D:=by dsimp [D];positivity
  let B:=2+|Real.log D|+(r:ℝ)
  refine ⟨B,by dsimp [B];positivity,?_⟩
  intro n J H hn hJ hH
  dsimp only
  let κ:=Real.log (Real.exp 1+n)
  intro hupper
  have hκ : 1≤κ:=by
    dsimp [κ]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hn)
  have hκ0 : 0<κ:=zero_lt_one.trans_le hκ
  have hp : 1≤κ^r:=one_le_pow₀ hκ
  have hJ0 : 0<J:=zero_lt_one.trans_le hJ
  have hnp : 0<n+1:=by linarith
  have hprod : 1≤(n+1)*κ^r:=by nlinarith only [hn,hp]
  have hJn : n+J≤J*(n+1):=by nlinarith only [mul_nonneg hn (sub_nonneg.mpr hJ)]
  have hhH : H≤C*J*((n+1)*κ^r):=hupper.trans (by
    have hh:=mul_le_mul_of_nonneg_left hJn (mul_nonneg hC (pow_nonneg hκ0.le r))
    nlinarith only [hh])
  have h₁:=mul_le_mul_of_nonneg_left hprod (mul_nonneg hc.le hJ0.le)
  have h₂ : 1≤J*((n+1)*κ^r):=by nlinarith only [hJ,hprod]
  have harg : 1+(1+H)/(c*J)≤D*(n+1)*κ^r:=by
    apply (le_of_mul_le_mul_right ?_ (mul_pos hc hJ0))
    have he : (1+(1+H)/(c*J))*(c*J)=c*J+1+H:=by field_simp;ring
    have heD : (D*(n+1)*κ^r)*(c*J)=(c+1+C)*J*((n+1)*κ^r):=by dsimp [D];field_simp
    rw [he,heD]
    nlinarith only [h₁,h₂,hhH]
  have hargpos : 0<1+(1+H)/(c*J):=by positivity
  have hlog:=Real.log_le_log hargpos harg
  rw [Real.log_mul (mul_pos hD hnp).ne' (pow_pos hκ0 r).ne',
    Real.log_mul hD.ne' hnp.ne',Real.log_pow] at hlog
  have hlogn : Real.log (n+1)≤κ:=by
    dsimp [κ]
    exact Real.log_le_log hnp (by have he : 1≤Real.exp 1:=Real.one_le_exp (by norm_num);linarith)
  have hlogκ : Real.log κ≤κ:=by have hh:=Real.log_le_sub_one_of_pos hκ0;linarith
  have hrlog:=mul_le_mul_of_nonneg_left hlogκ (Nat.cast_nonneg (α:=ℝ) r)
  have hdlog : Real.log D≤|Real.log D|:=le_abs_self _
  have hconst:=mul_le_mul_of_nonneg_left hκ (by positivity : 0≤1+|Real.log D|)
  dsimp only [B]
  nlinarith only [hlog,hlogn,hrlog,hdlog,hconst]

-- The entry denominator is the actual late information scale c*J, with constants fixed before all amplitudes.
theorem uniform_terminal_logarithmic_budget_small (k r : ℕ) (γ₁ c C : ℝ)
    (hγ₁ : 0<γ₁) (hγ₁1 : γ₁<1) (hc : 0<c) (hC : 0≤C) :
    ∀ε : ℝ,0<ε → ∀ᶠ n in (atTop : Filter ℕ),∀U : ℝ,((n:ℕ):ℝ)^γ₁≤U →
      let κ:=Real.log (Real.exp 1+((n:ℕ):ℝ))
      let J:=U/κ^k
      ∀H : ℝ,1≤J → 0≤H → H≤C*(((n:ℕ):ℝ)+J)*κ^r →
        1+Real.log (1+(1+H)/(c*J))≤ε*(c*J) := by
  intro ε hε
  obtain ⟨B,hB,hbudget⟩:=terminal_logarithmic_budget_bound r c C hc hC
  have hs:=uniform_burst_log_power_small k 1 γ₁ hγ₁ hγ₁1 (ε*c/B) (by positivity)
  filter_upwards [hs] with n hn U hU
  dsimp only
  intro H hJ hH hbound
  have hb:=hbudget ((n:ℕ):ℝ) _ H (Nat.cast_nonneg n) hJ hH hbound
  have hh : Real.log (Real.exp 1+((n:ℕ):ℝ))≤(ε*c/B)*(U/(Real.log (Real.exp 1+((n:ℕ):ℝ)))^k):=by
    have h :=hn U hU
    simp only [pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  have hm:=mul_le_mul_of_nonneg_left hh hB.le
  have he : B*(ε*c/B)=ε*c:=mul_div_cancel₀ _ hB.ne'
  have hm' : B*Real.log (Real.exp 1+((n:ℕ):ℝ))≤(ε*c)*(U/(Real.log (Real.exp 1+((n:ℕ):ℝ)))^k):=by
    simpa only [←mul_assoc,he] using hm
  exact hb.trans (by nlinarith only [hm'])

end Paper002.Moment.BurstWindow
