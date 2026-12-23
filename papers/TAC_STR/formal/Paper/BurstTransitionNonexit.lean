import Paper.BurstTransitionLS
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Real Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.Operator
namespace Paper002.Moment.BurstWindow

-- latex/main.tex:1026-1038. Equivalent stopped-prefix proof under the original assumptions; no condition e_N in the ball is assumed for the update at N.
theorem transition_ls_prefix_nonexit (d : ℕ) (a c C A K : ℝ)
    (ha : 0<a) (hc : 0<c) (hC : 0≤C) (hA : 0≤A) (hK : 0≤K) :
    ∃ B : ℝ,0<B ∧ ∀ (M₀ : Mat d) (M : ℕ → Mat d) (e : ℕ → Vec d)
      (T : ℕ) (κ R Λ L δ : ℝ),
      M₀.PosDef → (∀ N≤T,(M N).PosDef) → (∀ N≤T,M₀≤M N) →
      0≤κ → 0≤R → 1≤Λ → 1≤L → 0<δ →
      (a*L) • (1:Mat d)≤M₀ → B*(κ+R+Λ)/L<δ^2 →
      (∀ N≤T,e N ⬝ᵥ(M N*ᵥe N)≤K*(A*κ+R+Real.log ((M N).det/M₀.det))) →
      (∀ N≤T,(∀ j<N,‖WithLp.toLp 2 (e j)‖<δ) →
        M N≤(1+C*Λ) • M₀+(C*((N:ℝ)+R)) • (1:Mat d) ∧
        c*(L+(N:ℝ)/Λ)*‖WithLp.toLp 2 (e N)‖^2≤e N ⬝ᵥ(M N*ᵥe N)) →
      ∀ N≤T,‖WithLp.toLp 2 (e N)‖<δ ∧
        ‖WithLp.toLp 2 (e N)‖^2≤B*(κ+R+Λ)/L := by
  obtain ⟨B,hB,hpoint⟩:=transition_ls_parameter_bound d a c C A K ha hc hC hA hK
  refine ⟨B,hB,?_⟩
  intro M₀ M e T κ R Λ L δ hM₀ hM hmono hκ hR hΛ hL hδ hlower hsmall hLS hpast
  have hbound (N : ℕ) (hN : N≤T) (hball : ∀ j<N,‖WithLp.toLp 2 (e j)‖<δ) :
      ‖WithLp.toLp 2 (e N)‖^2≤B*(κ+R+Λ)/L := by
    have hm:=hpast N hN hball
    exact hpoint M₀ (M N) (e N) κ R Λ L N hM₀ (hM N hN) (hmono N hN)
      hκ hR hΛ hL (Nat.cast_nonneg _) hlower hm.1 hm.2 (hLS N hN)
  have hnonexit : ∀ N≤T,‖WithLp.toLp 2 (e N)‖<δ := by
    apply strict_prefix_nonexit (fun N=>‖WithLp.toLp 2 (e N)‖) δ T
    intro N hN hball
    have hb:=hbound N hN hball
    nlinarith only [hb,hsmall,hδ]
  intro N hN
  exact ⟨hnonexit N hN,hbound N hN (fun j hj=>hnonexit j (le_trans hj.le hN))⟩

-- LS may itself be stopped at first parameter exit; only previous indices are assumed small.
theorem transition_ls_strict_prefix_nonexit (d : ℕ) (a c C A K : ℝ)
    (ha : 0<a) (hc : 0<c) (hC : 0≤C) (hA : 0≤A) (hK : 0≤K) :
    ∃ B : ℝ,0<B ∧ ∀ (M₀ : Mat d) (M : ℕ → Mat d) (e : ℕ → Vec d)
      (T : ℕ) (κ R Λ L δ : ℝ),
      M₀.PosDef → (∀ N≤T,(M N).PosDef) → (∀ N≤T,M₀≤M N) →
      0≤κ → 0≤R → 1≤Λ → 1≤L → 0<δ →
      (a*L) • (1:Mat d)≤M₀ → B*(κ+R+Λ)/L<δ^2 →
      (∀ N≤T,(∀ j<N,‖WithLp.toLp 2 (e j)‖<δ) →
        M N≤(1+C*Λ) • M₀+(C*((N:ℝ)+R)) • (1:Mat d) ∧
        c*(L+(N:ℝ)/Λ)*‖WithLp.toLp 2 (e N)‖^2≤e N ⬝ᵥ(M N*ᵥe N) ∧
        e N ⬝ᵥ(M N*ᵥe N)≤K*(A*κ+R+Real.log ((M N).det/M₀.det))) →
      ∀ N≤T,‖WithLp.toLp 2 (e N)‖<δ ∧
        ‖WithLp.toLp 2 (e N)‖^2≤B*(κ+R+Λ)/L := by
  obtain ⟨B,hB,hpoint⟩:=transition_ls_parameter_bound d a c C A K ha hc hC hA hK
  refine ⟨B,hB,?_⟩
  intro M₀ M e T κ R Λ L δ hM₀ hM hmono hκ hR hΛ hL hδ hlower hsmall hpast
  have hbound (N : ℕ) (hN : N≤T) (hball : ∀ j<N,‖WithLp.toLp 2 (e j)‖<δ) :
      ‖WithLp.toLp 2 (e N)‖^2≤B*(κ+R+Λ)/L := by
    have hm:=hpast N hN hball
    exact hpoint M₀ (M N) (e N) κ R Λ L N hM₀ (hM N hN) (hmono N hN)
      hκ hR hΛ hL (Nat.cast_nonneg _) hlower hm.1 hm.2.1 hm.2.2
  have hnonexit : ∀ N≤T,‖WithLp.toLp 2 (e N)‖<δ := by
    apply strict_prefix_nonexit (fun N=>‖WithLp.toLp 2 (e N)‖) δ T
    intro N hN hball
    have hb:=hbound N hN hball
    nlinarith only [hb,hsmall,hδ]
  intro N hN
  exact ⟨hnonexit N hN,hbound N hN (fun j hj=>hnonexit j (le_trans hj.le hN))⟩

end Paper002.Moment.BurstWindow
