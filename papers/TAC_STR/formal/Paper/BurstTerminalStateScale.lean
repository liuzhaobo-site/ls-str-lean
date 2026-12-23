import Paper.BurstTerminalScales
import Mathlib.Analysis.SpecificLimits.Normed
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Real Matrix Filter Asymptotics
open scoped BigOperators Topology
namespace Paper002.Moment.BurstWindow

-- latex/main.tex:1034-1038. Deterministic normalization of the actual full-state endpoint on its noise-clock event.
theorem terminal_state_square_normalized_bound (C ρ A Y J Λ γ I x : ℝ) (T : ℕ)
    (hC : 0≤C) (hρ : 0≤ρ) (hA : 0≤A) (hJ : 0<J) (hΛ : 0≤Λ)
    (hI : 0≤I) (hx : 0≤x) (hinit : I^2≤A*J*Λ) (hΛT : Λ≤(T:ℝ))
    (hend : x≤C*ρ^T*I+C*Real.sqrt (Y^2+(J+(T:ℝ))^γ)) :
    x^2/J≤2*C^2*A*((T:ℝ)*(ρ^2)^T)+2*C^2*Y^2/J+2*C^2*((J+(T:ℝ))^γ/J) := by
  have hss : 0≤Y^2+(J+(T:ℝ))^γ:=by positivity
  have hh : 0≤C*ρ^T*I+C*Real.sqrt (Y^2+(J+(T:ℝ))^γ):=by positivity
  have hs: x^2≤2*((C*ρ^T*I)^2+(C*Real.sqrt (Y^2+(J+(T:ℝ))^γ))^2):=
    (pow_le_pow_left₀ hx hend 2).trans (add_sq_le)
  have hp : (ρ^T)^2=(ρ^2)^T:=by rw [←pow_mul,←pow_mul,Nat.mul_comm T 2]
  have he₁ : (C*ρ^T*I)^2=C^2*(ρ^2)^T*I^2:=by rw [mul_pow,mul_pow,hp]
  have he₂ : (C*Real.sqrt (Y^2+(J+(T:ℝ))^γ))^2=C^2*(Y^2+(J+(T:ℝ))^γ):=by rw [mul_pow,Real.sq_sqrt hss]
  rw [he₁,he₂] at hs
  have hi:=mul_le_mul_of_nonneg_left hinit (by positivity : 0≤C^2*(ρ^2)^T)
  have ht:=mul_le_mul_of_nonneg_left hΛT (by positivity : 0≤C^2*(ρ^2)^T*A*J)
  apply (div_le_iff₀ hJ).mpr
  have he : (2*C^2*A*((T:ℝ)*(ρ^2)^T)+2*C^2*Y^2/J+2*C^2*((J+(T:ℝ))^γ/J))*J=
      2*C^2*A*(T:ℝ)*(ρ^2)^T*J+2*C^2*Y^2+2*C^2*(J+(T:ℝ))^γ:=by field_simp
  rw [he]
  nlinarith only [hs,hi,ht]

theorem uniform_terminal_state_small (k : ℕ) (γ₁ γ C ρ A Y : ℝ)
    (hγ₁ : 0<γ₁) (hγ₁1 : γ₁<1) (hγ : 0≤γ) (hγ1 : γ<1)
    (hC : 0≤C) (hρ : 0≤ρ) (hρ1 : ρ<1) (hA : 0≤A) :
    ∀ ε : ℝ,0<ε → ∀ᶠ n in (atTop : Filter ℕ),∀ U : ℝ,((n:ℕ):ℝ)^γ₁≤U →
      let κ:=Real.log (Real.exp 1+((n:ℕ):ℝ))
      let J:=U/κ^k
      let Λ:=κ^(2*k)
      ∀(T : ℕ) (I x : ℝ),J*Λ≤(T:ℝ) → (T:ℝ)≤2*J*Λ → 1≤J →
        0≤I → 0≤x → I^2≤A*J*Λ →
        x≤C*ρ^T*I+C*Real.sqrt (Y^2+(J+(T:ℝ))^γ) → x^2≤ε*J := by
  intro ε hε
  let D:=1+2*C^2*(A+Y^2+1)
  have hD : 0<D:=by dsimp [D];positivity
  let e:=ε/(3*D)
  have he : 0<e:=by dsimp [e];positivity
  have hρsq : ρ^2<1:=by nlinarith
  have htend:=tendsto_self_mul_const_pow_of_lt_one (sq_nonneg ρ) hρsq
  have hevent : ∀ᶠ (T : ℕ) in (atTop : Filter ℕ),(T:ℝ)*(ρ^2)^T<e:=(tendsto_order.mp htend).2 e he
  obtain ⟨M,hM⟩:=eventually_atTop.1 hevent
  have hnclock:=uniform_terminal_noise_clock_small k γ₁ γ hγ₁ hγ₁1 hγ hγ1 e he
  have hJsmall:=uniform_burst_log_power_small k 0 γ₁ hγ₁ hγ₁1 e he
  have hJlarge:=uniform_burst_log_power_small k 0 γ₁ hγ₁ hγ₁1 (1/((M:ℝ)+1)) (by positivity)
  filter_upwards [hnclock,hJsmall,hJlarge] with n hnclock hnsmall hnlarge U hU
  dsimp only
  let κ:=Real.log (Real.exp 1+((n:ℕ):ℝ))
  let J:=U/κ^k
  let Λ:=κ^(2*k)
  intro T I x hTlo hThi hJ hI hx hinit hend
  have hJ0 : 0<J:=lt_of_lt_of_le zero_lt_one hJ
  have hκ : 1≤κ:=by
    dsimp [κ]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) n))
  have hΛ : 1≤Λ:=one_le_pow₀ hκ
  have hTJ : J≤(T:ℝ):=(by nlinarith : J≤J*Λ).trans hTlo
  have hΛT : Λ≤(T:ℝ):=(by nlinarith : Λ≤J*Λ).trans hTlo
  have hl : 1≤e*J:=by
    have hh : 1≤e*min ((n:ℕ):ℝ) J:=by simpa only [pow_zero] using hnsmall U hU
    exact hh.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) he.le)
  have hlarge : (M:ℝ)+1≤J:=by
    have hh : 1≤(1/((M:ℝ)+1))*J:=by
      have hh : 1≤(1/((M:ℝ)+1))*min ((n:ℕ):ℝ) J:=by simpa only [pow_zero] using hnlarge U hU
      exact hh.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    have hd : 0<(M:ℝ)+1:=by positivity
    have hhh:=mul_le_mul_of_nonneg_right hh hd.le
    field_simp at hhh
    nlinarith only [hhh]
  have hMT : M≤T:=by exact_mod_cast (show (M:ℝ)≤(T:ℝ) by linarith)
  have hg : (T:ℝ)*(ρ^2)^T≤e:=(hM T hMT).le
  have hn : (J+(T:ℝ))^γ/J≤e:=hnclock U hU T hThi hJ
  have hs:=terminal_state_square_normalized_bound C ρ A Y J Λ γ I x T hC hρ hA hJ0
    (zero_le_one.trans hΛ) hI hx hinit hΛT hend
  have h1 : 2*C^2*A*((T:ℝ)*(ρ^2)^T)≤2*C^2*A*e:=mul_le_mul_of_nonneg_left hg (by positivity)
  have h2 : 2*C^2*Y^2/J≤2*C^2*Y^2*e:=by
    apply (div_le_iff₀ hJ0).mpr
    have hh:=mul_le_mul_of_nonneg_left hl (by positivity : 0≤2*C^2*Y^2)
    nlinarith only [hh]
  have h3 : 2*C^2*((J+(T:ℝ))^γ/J)≤2*C^2*e:=mul_le_mul_of_nonneg_left hn (by positivity)
  have htotal : (2*C^2*A+2*C^2*Y^2+2*C^2)*e≤ε:=by
    have hd : 2*C^2*A+2*C^2*Y^2+2*C^2≤3*D:=by dsimp [D];nlinarith only [sq_nonneg C,mul_nonneg (sq_nonneg C) hA,mul_nonneg (sq_nonneg C) (sq_nonneg Y)]
    have hh:=mul_le_mul_of_nonneg_right hd he.le
    have heq : (3*D)*e=ε:=by dsimp [e];field_simp
    nlinarith only [hh,heq]
  apply (div_le_iff₀ hJ0).mp
  exact hs.trans (by nlinarith only [h1,h2,h3,htotal])

end Paper002.Moment.BurstWindow
