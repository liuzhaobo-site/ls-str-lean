import Paper.BurstTransitionNormalization
import Paper.BurstTransitionScales
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Real Matrix Polynomial Filter Asymptotics
open scoped BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
-- latex/main.tex:1026-1038. Retain the actual LS energy, not only its parameter-norm consequence.
theorem transition_ls_energy_bound (d : ℕ) (a C A K : ℝ)
    (ha : 0<a) (hC : 0≤C) (hA : 0≤A) (hK : 0≤K) :
    ∃B : ℝ,0<B ∧ ∀(M₀ M : Mat d) (x : Vec d) (κ R Λ L t : ℝ),
      M₀.PosDef → M.PosDef → M₀≤M → 0≤κ → 0≤R → 1≤Λ → 1≤L → 0≤t →
      (a*L) • (1:Mat d)≤M₀ → M≤(1+C*Λ) • M₀+(C*(t+R)) • (1:Mat d) →
      x ⬝ᵥ(M*ᵥx)≤K*(A*κ+R+Real.log (M.det/M₀.det)) →
      x ⬝ᵥ(M*ᵥx)≤B*(κ+R+Λ+(t+R)/L) := by
  let D:=(d:ℝ)*C*(1+1/a)
  let K₀:=1+K*(1+A+D)
  have hD : 0≤D:=by dsimp [D];positivity
  have hK₀ : 0<K₀:=by dsimp [K₀];positivity
  refine ⟨K₀,hK₀,?_⟩
  intro M₀ M x κ R Λ L t hM₀ hM hmono hκ hR hΛ hL ht hlower hupper hLS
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
  exact hV

-- Fixed energy constant first, then all sufficiently late selected amplitudes and true ceil endpoints.
theorem uniform_terminal_energy_small (k : ℕ) (γ₁ B R : ℝ)
    (hγ₁ : 0<γ₁) (hγ₁1 : γ₁<1) (hB : 0≤B) (hR : 0≤R) :
    ∀ε : ℝ,0<ε → ∀ᶠ n in (atTop : Filter ℕ),∀U : ℝ,((n:ℕ):ℝ)^γ₁≤U →
      let κ:=Real.log (Real.exp 1+((n:ℕ):ℝ))
      let J:=U/κ^k
      let Λ:=κ^(2*k)
      let L:=min ((n:ℕ):ℝ) J
      ∀(T : ℕ) (V : ℝ),1≤J → (T:ℝ)≤2*J*Λ →
      V≤B*(κ+R+Λ+((T:ℝ)+R)/L) → V≤ε*J := by
  intro ε hε
  let D:=1+B*(4+2*R)
  have hD : 0<D:=by dsimp [D];positivity
  let e:=ε/D
  have he : 0<e:=by dsimp [e];positivity
  have hsmall:=uniform_burst_log_power_small k (2*k+1) γ₁ hγ₁ hγ₁1 e he
  filter_upwards [hsmall,eventually_ge_atTop (1:ℕ)] with n hn hn1 U hU
  dsimp only
  let κ:=Real.log (Real.exp 1+((n:ℕ):ℝ))
  let J:=U/κ^k
  let Λ:=κ^(2*k)
  let L:=min ((n:ℕ):ℝ) J
  intro T V hJ hT hV
  have hJ0 : 0<J:=zero_lt_one.trans_le hJ
  have hnreal : (1:ℝ)≤((n:ℕ):ℝ):=by exact_mod_cast hn1
  have hL : 1≤L:=le_min hnreal hJ
  have hL0 : 0<L:=zero_lt_one.trans_le hL
  have hκ : 1≤κ:=by
    dsimp [κ]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) n))
  have hκ0 : 0≤κ:=zero_le_one.trans hκ
  have hpow : 1≤κ^(2*k+1):=one_le_pow₀ hκ
  have hκpow : κ≤κ^(2*k+1):=by simpa only [pow_one] using pow_le_pow_right₀ hκ (by omega : 1≤2*k+1)
  have hΛpow : Λ≤κ^(2*k+1):=pow_le_pow_right₀ hκ (by omega)
  have hp : κ^(2*k+1)≤e*L:=hn U hU
  have hpJ : κ^(2*k+1)≤e*J:=hp.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) he.le)
  have hRdiv : R/L≤R:=(div_le_iff₀ hL0).mpr (by nlinarith only [mul_nonneg hR (sub_nonneg.mpr hL)])
  have hTdiv : (T:ℝ)/L≤2*e*J:=by
    apply (div_le_iff₀ hL0).mpr
    have hh:=mul_le_mul_of_nonneg_left (hΛpow.trans hp) (by positivity : 0≤2*J)
    nlinarith only [hT,hh]
  have hnum : κ+2*R+Λ≤(2+2*R)*(e*J):=by
    have hRpow:=mul_le_mul_of_nonneg_left hpow hR
    have hh:=mul_le_mul_of_nonneg_left hpJ (by positivity : 0≤2+2*R)
    nlinarith only [hκpow,hΛpow,hRpow,hh]
  have hvb : V≤B*(4+2*R)*(e*J):=by
    rw [add_div] at hV
    have hm:=mul_le_mul_of_nonneg_left (show κ+R+Λ+(T:ℝ)/L+R/L≤(4+2*R)*(e*J) by nlinarith only [hnum,hTdiv,hRdiv]) hB
    nlinarith only [hV,hm]
  have hcoeff : B*(4+2*R)*e≤ε:=by
    have hh:=mul_le_mul_of_nonneg_right (show B*(4+2*R)≤D by dsimp [D];linarith) he.le
    have heq : D*e=ε:=by dsimp [e];field_simp
    rwa [heq] at hh
  have hh:=mul_le_mul_of_nonneg_right hcoeff hJ0.le
  nlinarith only [hvb,hh]

end Paper002.Moment.BurstWindow
