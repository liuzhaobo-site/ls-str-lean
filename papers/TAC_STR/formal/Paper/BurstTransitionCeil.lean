import Paper.BurstKernelCombine
set_option autoImplicit false
open Real Matrix
open scoped BigOperators
namespace Paper002.Moment.BurstWindow

-- latex/main.tex:lemma5.2, T=ceil(JΛ). The extra endpoint is retained explicitly.
theorem transition_ceil_horizon (J Λ : ℝ) (hscale : 1≤J*Λ) :
    J*Λ≤(Nat.ceil (J*Λ):ℝ) ∧ (Nat.ceil (J*Λ):ℝ)≤2*J*Λ ∧ 1≤Nat.ceil (J*Λ) := by
  have hnonneg : 0≤J*Λ:=zero_le_one.trans hscale
  have hlo:=Nat.le_ceil (J*Λ)
  have hhi:=Nat.ceil_lt_add_one hnonneg
  refine ⟨hlo,by nlinarith only [hhi,hscale],?_⟩
  have h1 : (1:ℝ)≤Nat.ceil (J*Λ):=hscale.trans hlo
  exact_mod_cast h1

theorem transition_doubled_scale_lower (c L t Λ : ℝ) (hc : 0≤c) (hL : 0≤L) (hΛ : 0<Λ) :
    (c/2)*(L+t/Λ)≤c*(L+t/(2*Λ)) := by
  have he : c*(L+t/(2*Λ))-(c/2)*(L+t/Λ)=c*L/2 := by ring
  nlinarith only [he,mul_nonneg hc hL]

theorem transition_terminal_information_lower {d : ℕ} (M : Mat d) (c L J Λ : ℝ)
    (hc : 0≤c) (hL : 0≤L) (hΛ : 0<Λ)
    (hlower : ∀ x : Vec d,c*(L+(Nat.ceil (J*Λ):ℝ)/(2*Λ))*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M*ᵥx)) :
    ∀ x : Vec d,(c/2)*J*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M*ᵥx) := by
  intro x
  have ht:=Nat.le_ceil (J*Λ)
  have htime : J/2≤(Nat.ceil (J*Λ):ℝ)/(2*Λ) := by
    apply (le_div_iff₀ (show 0<2*Λ by positivity)).mpr
    nlinarith only [ht]
  have hcoef:=mul_le_mul_of_nonneg_left (htime.trans (le_add_of_nonneg_left hL)) hc
  have hm:=mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖WithLp.toLp 2 x‖)
  convert (hm.trans (hlower x)) using 1 <;> ring

end Paper002.Moment.BurstWindow
