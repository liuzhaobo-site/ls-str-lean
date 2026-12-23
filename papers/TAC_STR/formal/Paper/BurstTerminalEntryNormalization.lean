import Paper.BurstInformationNorm
import Paper.BurstTerminalEnergy
import Paper.BurstTerminalLog
import Paper.BurstTerminalStateScale
set_option autoImplicit false
set_option maxHeartbeats 3200000
open Real Matrix Filter Asymptotics Paper002 Paper002.Moment
open scoped BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

-- latex/main.tex:1034-1055. The true ceil range and the same information matrix yield the original Entry budgets.
theorem uniform_terminal_original_entry (d k : ℕ) (a A C v c R Cstate ρ Y γclock γ₁ : ℝ)
    (ha : 0<a) (hA : 0≤A) (hC : 0≤C) (hv : 0≤v) (hc : 0<c) (hR : 0≤R)
    (hCs : 0≤Cstate) (hρ : 0≤ρ) (hρ1 : ρ<1) (hg : 0≤γclock) (hg1 : γclock<1)
    (hγ₁ : 0<γ₁) (hγ₁1 : γ₁<1) :
    ∀ζ : ℝ,0<ζ → ∀ᶠ (n : ℕ) in (atTop : Filter ℕ),∀U : ℝ,(n:ℝ)^γ₁≤U →
      let κ:=Real.log (Real.exp 1+(n:ℝ))
      let J:=U/κ^k
      let Λ:=κ^(2*k)
      let L:=min (n:ℝ) J
      ∀(M0 Mt : Mat d) (ec : Vec d) (T : ℕ) (I Afinal : ℝ),
      1≤J → M0.PosDef → Mt.PosDef → M0≤Mt → R≤J*Λ →
      J*Λ≤(T:ℝ) → (T:ℝ)≤2*J*Λ →
      (a*L) • (1:Mat d)≤M0 → Matrix.trace M0≤A*((n:ℝ)+J*Λ) →
      (∀x : Vec d,x ⬝ᵥ(Mt*ᵥx)≤(1+2*C*Λ)*(x ⬝ᵥ(M0*ᵥx))+2*C*((T:ℝ)+R)*‖WithLp.toLp 2 x‖^2) →
      (∀x : Vec d,c*(L+(T:ℝ)/(2*Λ))*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(Mt*ᵥx)) →
      ec ⬝ᵥ(Mt*ᵥec)≤2*(v+1)*(A*κ+R+Real.log (Mt.det/M0.det)) →
      0≤I → 0≤Afinal → I^2≤A*J*Λ →
      Afinal≤Cstate*ρ^T*I+Cstate*Real.sqrt (Y^2+(J+(T:ℝ))^γclock) →
      (∀x : Vec d,(c*J/2)*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(Mt*ᵥx)) ∧
      (ec ⬝ᵥ(Mt*ᵥec)+Afinal^2+1+Real.log (1+(1+‖GramCov.euclideanOperator Mt‖)/(c*J/2)))/(c*J/2)≤ζ := by
  intro ζ hζ
  obtain ⟨Bv,hBv,hV⟩:=transition_ls_energy_bound d a (2*C) A (2*(v+1)) ha (by positivity) hA (by positivity)
  obtain ⟨BM,hBM,hMnorm⟩:=GramCov.RecordMeasure.information_norm_burst_growth d k A (2*C) hA (by positivity)
  have hvsmall:=uniform_terminal_energy_small k γ₁ Bv R hγ₁ hγ₁1 hBv.le hR (ζ*c/6) (by positivity)
  have hastate:=uniform_terminal_state_small k γ₁ γclock Cstate ρ A Y hγ₁ hγ₁1 hg hg1 hCs hρ hρ1 hA (ζ*c/6) (by positivity)
  have hlog:=uniform_terminal_logarithmic_budget_small k (4*k) γ₁ (c/2) BM hγ₁ hγ₁1 (by positivity) hBM.le (ζ/3) (by positivity)
  filter_upwards [hvsmall,hastate,hlog,eventually_ge_atTop (1:ℕ)] with n hvsmall hastate hlog hn U hU
  dsimp only
  let κ:=Real.log (Real.exp 1+(n:ℝ))
  let J:=U/κ^k
  let Λ:=κ^(2*k)
  let L:=min (n:ℝ) J
  intro M0 Mt ec T I Afinal hJ hM0 hMt hmono hRJ hTlo hThi hprior htrace hupper hlower hLS hI hAf hinit hend
  have hnreal : (1:ℝ)≤(n:ℝ):=by exact_mod_cast hn
  have hL : 1≤L:=le_min hnreal hJ
  have hJ0 : 0<J:=zero_lt_one.trans_le hJ
  have hκ : 1≤κ:=by
    dsimp [κ]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) n))
  have hΛ : 1≤Λ:=one_le_pow₀ hκ
  have hΛ0 : 0<Λ:=zero_lt_one.trans_le hΛ
  have hupperOrder : Mt≤(1+(2*C)*Λ) • M0+((2*C)*((T:ℝ)+R)) • (1:Mat d):=by
    apply Matrix.le_iff.mpr
    refine ⟨((hM0.posSemidef.smul (by positivity)).1.add
      ((Matrix.PosSemidef.one.smul (by positivity)).1)).sub hMt.1,?_⟩
    intro x
    change 0≤x ⬝ᵥ(((1+(2*C)*Λ) • M0+((2*C)*((T:ℝ)+R)) • (1:Mat d)-Mt)*ᵥx)
    simp only [Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul]
    have hxx : x ⬝ᵥx=‖WithLp.toLp 2 x‖^2:=by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [dotProduct,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
      simp only [pow_two]
    rw [hxx]
    have hh:=hupper x
    nlinarith only [hh]
  have hVbound:=hV M0 Mt ec κ R Λ L (T:ℝ) hM0 hMt hmono (zero_le_one.trans hκ) hR hΛ hL
    (Nat.cast_nonneg T) hprior hupperOrder hLS
  have hVsmall:=hvsmall U hU T (ec ⬝ᵥ(Mt*ᵥec)) hJ hThi hVbound
  have hAsmall:=hastate U hU T I Afinal hTlo hThi hJ hI hAf hinit hend
  have hnorm:=hMnorm M0 Mt hM0.posSemidef hMt.posSemidef (n:ℝ) J κ (T:ℝ) R
    (Nat.cast_nonneg n) hJ0.le hκ (Nat.cast_nonneg T) hR hThi hRJ htrace hupper
  have hlogsmall:=hlog U hU ‖GramCov.euclideanOperator Mt‖ hJ (norm_nonneg _) hnorm
  have hden : 0<c*J/2:=by positivity
  refine ⟨?_,?_⟩
  · intro x
    have hratio : J/2≤(T:ℝ)/(2*Λ):=by
      apply (le_div_iff₀ (by positivity : 0<2*Λ)).mpr
      nlinarith only [hTlo]
    have hs:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show J/2≤L+(T:ℝ)/(2*Λ) by linarith only [hratio,hL]) hc.le)
      (sq_nonneg ‖WithLp.toLp 2 x‖)
    exact (by nlinarith only [hs] : (c*J/2)*‖WithLp.toLp 2 x‖^2≤c*(L+(T:ℝ)/(2*Λ))*‖WithLp.toLp 2 x‖^2).trans (hlower x)
  · apply (div_le_iff₀ hden).mpr
    have hlog' : 1+Real.log (1+(1+‖GramCov.euclideanOperator Mt‖)/(c*J/2))≤(ζ/3)*(c*J/2):=by
      change 1+Real.log (1+(1+‖GramCov.euclideanOperator Mt‖)/(c/2*J))≤(ζ/3)*(c/2*J) at hlogsmall
      rw [show c/2*J=c*J/2 by ring] at hlogsmall
      exact hlogsmall
    nlinarith only [hVsmall,hAsmall,hlog']

end Paper002.Moment.BurstWindow
