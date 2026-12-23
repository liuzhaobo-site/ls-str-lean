import Paper.MatrixMaxDeterminant
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators MatrixOrder Matrix.Norms.Operator
namespace Paper002.Moment.BurstWindow

-- latex/main.tex:1026-1033. Derive determinant growth from the actual upper matrix sandwich, preserving the retained initial matrix.
theorem transition_log_determinant {d : ℕ} (M₀ M : Mat d) (hM₀ : M₀.PosDef) (hM : M.PosDef)
    (hmono : M₀≤M) (L Λ t R C : ℝ) (hL : 0<L) (hΛ : 0≤Λ) (ht : 0≤t) (hR : 0≤R) (hC : 0≤C)
    (hlower : L • (1:Mat d)≤M₀)
    (hupper : M≤(1+C*Λ) • M₀+(C*(t+R)) • (1:Mat d)) :
    Real.log (M.det/M₀.det)≤(d:ℝ)*C*(Λ+(t+R)/L) := by
  let u:=C*(t+R)
  have hu : 0≤u:=mul_nonneg hC (add_nonneg ht hR)
  have hscale : u • (1:Mat d)≤(u/L) • M₀ := by
    have hp:=(Matrix.le_iff.mp hlower).smul (div_nonneg hu hL.le)
    have he : (u/L)*L=u:=div_mul_cancel₀ _ hL.ne'
    simpa only [smul_sub,smul_smul,he] using hp
  have hrelative : M≤(1+C*Λ+u/L) • M₀ := by
    exact hupper.trans ((add_le_add_left hscale ((1+C*Λ) • M₀)).trans_eq (by simp only [add_smul]))
  have hs : 0<1+C*Λ+u/L := by positivity
  have hd:=GramCov.matrixmax_det_relative_upper M₀ M hM₀ hM hmono (1+C*Λ+u/L) hrelative
  have hratio : 0<M.det/M₀.det:=div_pos hM.det_pos hM₀.det_pos
  have hdiv: M.det/M₀.det≤(1+C*Λ+u/L)^d:=(div_le_iff₀ hM₀.det_pos).mpr hd
  have hlog:=Real.log_le_log hratio hdiv
  rw [Real.log_pow] at hlog
  have hslog:=Real.log_le_sub_one_of_pos hs
  have hm:=mul_le_mul_of_nonneg_left hslog (Nat.cast_nonneg (α:=ℝ) d)
  dsimp only [u] at hlog hm
  have he : (d:ℝ)*(C*Λ+C*(t+R)/L)=(d:ℝ)*C*(Λ+(t+R)/L) := by ring
  rw [←he]
  linarith only [hlog,hm]

-- This is t/(L+t/Λ)<=Λ with all original scale terms retained, rather than a pointwise replacement of t by the horizon.
theorem transition_normalized_energy_bound (c K κ R Λ L t V x : ℝ)
    (hc : 0<c) (hK : 0≤K) (hκ : 0≤κ) (hR : 0≤R) (hΛ : 1≤Λ) (hL : 1≤L) (ht : 0≤t)
    (hlower : c*(L+t/Λ)*x^2≤V)
    (hupper : V≤K*(κ+R+Λ+(t+R)/L)) :
    x^2≤(2*K/c)*(κ+R+Λ)/L := by
  let A:=κ+R+Λ
  have hL0 : 0<L:=zero_lt_one.trans_le hL
  have hΛ0 : 0<Λ:=zero_lt_one.trans_le hΛ
  have hA : 0≤A:=by dsimp [A];positivity
  have hAΛ : Λ≤A:=by dsimp [A];linarith
  have hAR : R≤A:=by dsimp [A];linarith
  have hRdiv : R/L≤R := (div_le_iff₀ hL0).mpr (by nlinarith [mul_nonneg hR (sub_nonneg.mpr hL)])
  have htime : t/L≤(A/L)*(t/Λ) := by
    have hm:=mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hAΛ hL0.le) (div_nonneg ht hΛ0.le)
    have he : (Λ/L)*(t/Λ)=t/L := by field_simp
    rw [he] at hm
    exact hm
  have hscaled : A+(t+R)/L≤(2*A/L)*(L+t/Λ) := by
    have he : (2*A/L)*(L+t/Λ)=2*A+2*(A/L)*(t/Λ) := by field_simp <;> ring
    rw [he,add_div]
    nlinarith [mul_nonneg (div_nonneg hA hL0.le) (div_nonneg ht hΛ0.le)]
  have hsum : c*(L+t/Λ)*x^2≤K*((2*A/L)*(L+t/Λ)) :=
    hlower.trans (hupper.trans (mul_le_mul_of_nonneg_left hscaled hK))
  have hden : 0<L+t/Λ := add_pos_of_pos_of_nonneg hL0 (div_nonneg ht hΛ0.le)
  have hcancel : c*x^2≤2*K*A/L := by
    apply (mul_le_mul_iff_right₀ hden).mp
    convert hsum using 1 <;> ring
  have he : (2*K/c)*(κ+R+Λ)/L=(2*K*A/L)/c := by dsimp [A];ring
  rw [he]
  exact (le_div_iff₀ hc).mpr (by nlinarith only [hcancel])

-- Original first-exit argument: only j<N is assumed in the ball, while the estimate includes the LS update at N.
theorem strict_prefix_nonexit (e : ℕ → ℝ) (δ : ℝ) (T : ℕ)
    (hprefix : ∀ N≤T,(∀ j<N,e j<δ) → e N<δ) :
    ∀ N≤T,e N<δ := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    exact hprefix N hN (fun j hj=>ih j hj (le_trans hj.le hN))

theorem transition_parameter_nonexit (e V : ℕ → ℝ) (T : ℕ) (c K κ R Λ L δ : ℝ)
    (hc : 0<c) (hK : 0≤K) (hκ : 0≤κ) (hR : 0≤R) (hΛ : 1≤Λ) (hL : 1≤L) (hδ : 0<δ)
    (hsmall : (2*K/c)*(κ+R+Λ)/L<δ^2)
    (hprefix : ∀ N≤T,(∀ j<N,e j<δ) →
      c*(L+(N:ℝ)/Λ)*(e N)^2≤V N ∧ V N≤K*(κ+R+Λ+((N:ℝ)+R)/L)) :
    ∀ N≤T,e N<δ := by
  apply strict_prefix_nonexit e δ T
  intro N hN hpast
  have he:=hprefix N hN hpast
  have hb:=transition_normalized_energy_bound c K κ R Λ L N (V N) (e N)
    hc hK hκ hR hΛ hL (Nat.cast_nonneg _) he.1 he.2
  nlinarith only [hb,hsmall,hδ]

end Paper002.Moment.BurstWindow
