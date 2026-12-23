import Paper.BurstTransitionScales
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Real Matrix Filter Asymptotics
open scoped BigOperators Topology
namespace Paper002.Moment.BurstWindow

-- latex/main.tex:1051-1055 and (4.8). Uniform over all selected burst amplitudes.
theorem uniform_burst_power_log_small (k r : ℕ) (γ γ₁ : ℝ) (hγ : γ<γ₁) :
    ∀ε : ℝ,0<ε → ∀ᶠ n in (atTop : Filter ℕ),∀U : ℝ,((n:ℕ):ℝ)^γ₁≤U →
      ((n:ℕ):ℝ)^γ*(Real.log (Real.exp 1+((n:ℕ):ℝ)))^r≤
        ε*(U/(Real.log (Real.exp 1+((n:ℕ):ℝ)))^k) := by
  intro ε hε
  have hs:=shifted_log_power_absorption (r+k) γ γ₁ hγ
  filter_upwards [hs.bound hε] with n hn U hU
  have hn0 : 0≤((n:ℕ):ℝ):=Nat.cast_nonneg n
  have hκ : 1≤Real.log (Real.exp 1+((n:ℕ):ℝ)):=by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right hn0)
  have hκ0 : 0<Real.log (Real.exp 1+((n:ℕ):ℝ)):=lt_of_lt_of_le zero_lt_one hκ
  have hh : ((n:ℕ):ℝ)^γ*(Real.log (Real.exp 1+((n:ℕ):ℝ)))^(r+k)≤ε*((n:ℕ):ℝ)^γ₁:=by
    simpa only [Real.norm_of_nonneg (by positivity : 0≤((n:ℕ):ℝ)^γ*(Real.log (Real.exp 1+((n:ℕ):ℝ)))^(r+k)),
      Real.norm_of_nonneg (Real.rpow_nonneg hn0 γ₁)] using hn
  rw [←mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hκ0 k)).mpr
  rw [pow_add,←mul_assoc] at hh
  have hm:=mul_le_mul_of_nonneg_left hU hε.le
  simpa only [mul_assoc] using hh.trans hm

-- Original C.6 supplies Δ; no extra decay rate for the controller is assumed here.
theorem uniform_terminal_cross_scale_small (k : ℕ) (γ γ₁ d K B R : ℝ)
    (hγ : γ<γ₁) (hγ₁ : 0<γ₁) (hγ₁1 : γ₁<1) (hd : 0≤d) (hK : 0≤K) (hB : 0<B) (hR : 0≤R) :
    ∀ε : ℝ,0<ε → ∃ζ : ℝ,0<ζ ∧ ∀ᶠ n in (atTop : Filter ℕ),∀U : ℝ,((n:ℕ):ℝ)^γ₁≤U →
      let κ:=Real.log (Real.exp 1+((n:ℕ):ℝ))
      let J:=U/κ^k
      let Λ:=κ^(2*k)
      let L:=min ((n:ℕ):ℝ) J
      ∀(Δ Z0 X : ℝ),1≤J → 0≤Δ → Δ≤B*(κ+R+Λ)/L → Z0≤ζ*J^2 →
      X≤4*Z0+4*d*K*J*Λ+4*d*K^2*((n:ℕ):ℝ)^γ*J*Λ+16*d*K^2*Δ*J^2*Λ^2 → X≤ε*J^2 := by
  intro ε hε
  let D:=1+4+4*d*K+4*d*K^2+16*d*K^2
  have hD : 0<D:=by dsimp [D];positivity
  let e:=ε/D
  have he : 0<e:=by dsimp [e];positivity
  have hlog:=uniform_burst_log_power_small k (2*k) γ₁ hγ₁ hγ₁1 e he
  have hpower:=uniform_burst_power_log_small k (2*k) γ γ₁ hγ e he
  have hdelta:=uniform_transition_scale_small k γ₁ R B hγ₁ hγ₁1 hR hB e he
  refine ⟨e,he,?_⟩
  filter_upwards [hlog,hpower,hdelta,eventually_ge_atTop (1:ℕ)] with n hnlog hnpower hndelta hn U hU
  dsimp only
  let κ:=Real.log (Real.exp 1+((n:ℕ):ℝ))
  let J:=U/κ^k
  let Λ:=κ^(2*k)
  let L:=min ((n:ℕ):ℝ) J
  intro Δ Z0 X hJ hΔ hΔbound hZ hX
  have hJ0 : 0<J:=lt_of_lt_of_le zero_lt_one hJ
  have hn0 : (0:ℝ)<((n:ℕ):ℝ):=by exact_mod_cast hn
  have hL : 0<L:=lt_min hn0 hJ0
  have hκ : 1≤κ:=by
    dsimp [κ]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) n))
  have hΛ : 0≤Λ:=by dsimp [Λ];positivity
  have hΛsmall : Λ≤e*J:=by
    have hh : Λ≤e*L:=hnlog U hU
    exact hh.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) he.le)
  have hAΛ : ((n:ℕ):ℝ)^γ*Λ≤e*J:=hnpower U hU
  have hΛΔ : Λ^2*Δ≤e:=by
    have hh : B*Λ^2*(κ+R+Λ)≤e*L:=hndelta U hU
    have hm:=mul_le_mul_of_nonneg_left hΔbound (sq_nonneg Λ)
    have heq : Λ^2*(B*(κ+R+Λ)/L)=(B*Λ^2*(κ+R+Λ))/L:=by ring
    rw [heq] at hm
    exact hm.trans ((div_le_iff₀ hL).mpr hh)
  have h₀:=mul_le_mul_of_nonneg_left hZ (by norm_num : (0:ℝ)≤4)
  have h₁:=mul_le_mul_of_nonneg_left hΛsmall (by positivity : 0≤4*d*K*J)
  have h₂:=mul_le_mul_of_nonneg_left hAΛ (by positivity : 0≤4*d*K^2*J)
  have h₃:=mul_le_mul_of_nonneg_left hΛΔ (by positivity : 0≤16*d*K^2*J^2)
  have heq : D*e=ε:=by dsimp [e];field_simp
  have hcoeff : (4+4*d*K+4*d*K^2+16*d*K^2)*e≤ε:=by
    have hm:=mul_le_mul_of_nonneg_right (show 4+4*d*K+4*d*K^2+16*d*K^2≤D by dsimp [D];linarith) he.le
    rwa [heq] at hm
  have hh:=mul_le_mul_of_nonneg_right hcoeff (sq_nonneg J)
  nlinarith only [hX,h₀,h₁,h₂,h₃,hh]

end Paper002.Moment.BurstWindow
