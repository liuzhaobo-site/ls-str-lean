import Paper.BurstTerminalScales
import Paper.BurstTransitionCeil
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Real Matrix Filter Asymptotics
open scoped BigOperators Topology
namespace Paper002.Moment.BurstWindow

theorem uniform_terminal_clock_failure_small (k : ℕ) (γ₁ s γ K η : ℝ)
    (hγ₁ : 0<γ₁) (hγ₁1 : γ₁<1) (hγs : 1<γ*s/2) (hK : 0≤K) (hη : 0<η) :
    ∀ᶠ (n : ℕ) in (atTop : Filter ℕ),∀U : ℝ,(n:ℝ)^γ₁≤U →
      let J:=U/(Real.log (Real.exp 1+(n:ℝ)))^k
      0<J → K*(1+1/(γ*s/2-1))/J^(γ*s/2-1)≤η := by
  let D:=K*(1+1/(γ*s/2-1))
  have hexp : 0<γ*s/2-1:=by linarith
  have hD : 0≤D:=by dsimp [D];positivity
  have hs:=uniform_log_power_by_burst_rpow k 0 γ₁ (γ*s/2-1) hγ₁ hγ₁1 (by linarith) (η/(D+1)) (by positivity)
  filter_upwards [hs] with n hn U hU
  dsimp only
  intro hJ
  let J:=U/(Real.log (Real.exp 1+(n:ℝ)))^k
  have hh : 1≤η/(D+1)*J^(γ*s/2-1):=by simpa only [pow_zero] using hn U hU
  have hm:=mul_le_mul_of_nonneg_right hh (by positivity : 0≤D+1)
  have he : (η/(D+1)*J^(γ*s/2-1))*(D+1)=η*J^(γ*s/2-1):=by field_simp
  rw [he] at hm
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hJ _)).mpr
  change D≤η*J^(γ*s/2-1)
  linarith only [hm]

-- All deterministic cutoffs are chosen before the probability space, selected burst and restart time.
theorem uniform_transition_initial_cutoffs (k N0 : ℕ) (γ₁ aprior D R δ B : ℝ)
    (hγ₁ : 0<γ₁) (hγ₁1 : γ₁<1) (ha : 0<aprior) (hD : 0≤D) (hR : 0≤R)
    (hδ : 0<δ) (hB : 0<B) :
    ∀ᶠ (n : ℕ) in (atTop : Filter ℕ),∀U : ℝ,(n:ℝ)^γ₁≤U →
      let κ:=Real.log (Real.exp 1+(n:ℝ))
      let J:=U/κ^k
      let Λ:=κ^(2*k)
      let L:=min (n:ℝ) J
      1≤κ ∧ 1≤J ∧ 1≤L ∧ R≤J*Λ ∧ D≤aprior*L/2 ∧
        B*(κ+R+2*Λ)/L<δ^2 ∧ N0≤Nat.ceil (J*Λ) := by
  let M:=1+R+2*D/aprior+(N0:ℝ)
  have hM : 0<M:=by dsimp [M];positivity
  have hlarge:=uniform_burst_log_power_small k 0 γ₁ hγ₁ hγ₁1 (1/M) (by positivity)
  have hsmall:=uniform_transition_scale_small k γ₁ R (2*B) hγ₁ hγ₁1 hR (by positivity) (δ^2/2) (by positivity)
  filter_upwards [hlarge,hsmall] with n hnlarge hnsmall U hU
  dsimp only
  let κ:=Real.log (Real.exp 1+(n:ℝ))
  let J:=U/κ^k
  let Λ:=κ^(2*k)
  let L:=min (n:ℝ) J
  have hκ : 1≤κ:=by
    dsimp [κ]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) n))
  have hΛ : 1≤Λ:=one_le_pow₀ hκ
  have hML : M≤L:=by
    have hh : 1≤1/M*L:=by simpa only [pow_zero] using hnlarge U hU
    have hm:=mul_le_mul_of_nonneg_right hh hM.le
    have he : (1/M*L)*M=L:=by field_simp
    rw [one_mul,he] at hm
    exact hm
  have hM1 : 1≤M:=by dsimp only [M];linarith [div_nonneg (by positivity : 0≤2*D) ha.le]
  have hMR : R≤M:=by dsimp only [M];linarith [div_nonneg (by positivity : 0≤2*D) ha.le,Nat.cast_nonneg (α:=ℝ) N0]
  have hMN : (N0:ℝ)≤M:=by dsimp only [M];linarith [div_nonneg (by positivity : 0≤2*D) ha.le]
  have hMD : 2*D≤aprior*M:=by
    have he : aprior*M=aprior*(1+R+(N0:ℝ))+2*D:=by dsimp [M];field_simp;ring
    rw [he]
    have hh : 0≤aprior*(1+R+(N0:ℝ)):=by positivity
    linarith only [hh]
  have hL : 1≤L:=hM1.trans hML
  have hJ : 1≤J:=hL.trans (min_le_right _ _)
  have hJΛ : J≤J*Λ:=by nlinarith only [mul_nonneg (zero_le_one.trans hJ) (sub_nonneg.mpr hΛ)]
  have hD' : D≤aprior*L/2:=by
    have hm:=mul_le_mul_of_nonneg_left hML ha.le
    linarith only [hm,hMD]
  have hsmall' : B*(κ+R+2*Λ)/L<δ^2:=by
    have hbound : 2*B*Λ^2*(κ+R+Λ)≤(δ^2/2)*L:=hnsmall U hU
    have hΛsq : 1≤Λ^2:=one_le_pow₀ hΛ
    have hnum : B*(κ+R+2*Λ)≤2*B*Λ^2*(κ+R+Λ):=by
      have hh:=mul_le_mul_of_nonneg_left hΛsq (by positivity : 0≤2*B*(κ+R+Λ))
      have hκR : 0≤κ+R:=by positivity
      nlinarith only [hh,mul_nonneg hB.le hκR]
    have hL0 : 0<L:=zero_lt_one.trans_le hL
    have hhalf : B*(κ+R+2*Λ)/L≤δ^2/2:=(div_le_iff₀ hL0).mpr (hnum.trans hbound)
    nlinarith only [hhalf,sq_pos_of_pos hδ]
  refine ⟨hκ,hJ,hL,hMR.trans (hML.trans ((min_le_right _ _).trans hJΛ)),hD',hsmall',?_⟩
  exact_mod_cast hMN.trans (hML.trans ((min_le_right _ _).trans (hJΛ.trans (Nat.le_ceil (J*Λ)))))

end Paper002.Moment.BurstWindow
