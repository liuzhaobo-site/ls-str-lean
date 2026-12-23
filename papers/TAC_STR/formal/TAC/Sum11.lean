import TAC.Lower11
import TAC.Test11
import TAC.Two11
namespace TAC
open Paper002 Paper002.Moment.BurstWindow Matrix Finset Real
set_option maxHeartbeats 3200000

-- main.tex 380–489. Uniform absorption before the first exit, including its endpoint.
theorem sum11 (p q : ℕ) (hp : 0 < p) (θ : Vec (p+(q+1)))
    (hg : θ (Fin.natAdd p 0) ≠ 0)
    (hB : ∀z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q θ)).map Complex.ofRealHom).eval z≠0)
    (c : ℕ → ℝ) (hc : Summable fun n => |c n|)
    (hinv : (impulseInputPolynomial p q θ : PowerSeries ℝ) * PowerSeries.mk c = 1)
    (Y σ D : ℝ) (hσ : 0 < σ^2) :
    ∃ ε F : ℝ, 0 < ε ∧ 1 ≤ F ∧ ∀ (s : ClosedState p q), s.1.2.PosDef →
    ∀ (r w : ℕ → ℝ), (∀ j, |r j| ≤ Y) → ∀ (L : ℕ), 1 ≤ L →
    ∀ (δ : ℝ), 0 ≤ δ → δ ≤ 1 → δ ≤ ε →
    coordinateSquare (closedTrajectory p q θ s r w 0) ≤ L →
    ‖GramCov.euclideanOperator s.1.2‖ ≤ exp L →
    (∀ t, |∑ j ∈ range t, (w j^2-σ^2)| ≤ δ^2*((L:ℝ)+t)) →
    (∃ V, optimal9 p q θ V ∧ Blocks.mass σ L ⌈exp (L:ℝ)⌉₊ (test9 p q θ s r w L V)) →
    two11 p q θ s r w c L δ →
    let run := closedRun p q θ s r w
    let h := fun i => leverage (run i).1.2 (closedTrajectory p q θ s r w i)
    let e := closedResidual p q θ s r w
    let d := perturb11 p q θ c e
    let A := comparison9 p q θ s r L
    let P := fun t => ∀ i < t, h i < δ ∧ energy (A i) ((run i).1.1-θ) < δ^2*clock9 L i/4
    (∀ t, P t →
      (∑ j ∈ range t, h j * w j^2) ≤ D*clock9 L t ∧
      (∑ j ∈ range t, coordinateSquare (d j)) ≤ D*clock9 L t ∧
      coordinateSquare (∑ j ∈ range t, w j • d j) ≤ D*δ^6*(clock9 L t)^2 ∧
      energy (A t)⁻¹ ((run t).1.2 *ᵥ ((run t).1.1-θ)) ≤ δ^4*clock9 L t ∧
      (∑ j ∈ range t, e j^2) ≤ D*clock9 L t) →
    ∀ T, P T → clock9 L T ≤ F*(L + ∑ i ∈ range T, ‖Arx.nv p q θ ((run i).1.1-θ)‖^2) := by
  obtain ⟨C,hC,hu⟩ := test_energy11 p q hp θ hB Y σ
  let R := max C D
  have hr : C ≤ R := le_max_left _ _
  have hd : D ≤ R := le_max_right _ _
  obtain ⟨K,hK,h⟩ := Blocks.lower_on_energy p q hp θ hg c hinv hc R (hC.trans hr)
  let a := min (1/3) (σ^4/32*((1/4)/log 2)) / 4
  let B := (p+(q+1):ℕ)*(24*K*(1+2*K))
  have hk : 0 < K := by linarith
  have ha : 0 < a := by
    have h4 : 0 < σ^4 := by simpa [← pow_mul] using pow_pos hσ 2
    unfold a
    positivity
  have hb : 0 < B := by unfold B; positivity
  refine ⟨a/(2*K*B),max 1 (K/(a/2)),by positivity,le_max_left _ _,?_⟩
  intro s hi r w hy L hL δ hδ hδ1 hε h0 hM hw hm htwo run hh e d A P he T hT
  obtain ⟨V,hV,hW⟩ := hm
  have hl (i) : 0 < clock9 L i := lt_of_lt_of_le
    (by exact_mod_cast (show 0 < L by omega)) ((clock_bounds L).2 i).1
  have hpre (i) (hi : i ≤ T) : P i := fun j hj => hT j (hj.trans_le hi)
  let N := ⌈exp (L:ℝ)⌉₊
  have hn : 0 < N := Nat.ceil_pos.mpr (exp_pos _)
  have hsmall : 2*K*δ^2*B ≤ a := by
    have h1 : δ^2 ≤ δ := by nlinarith
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*K*B)).mp (h1.trans hε)]
  have H := h s hi r w L σ δ V hV N T hn hδ hδ1 hW (by
    intro i hi' _
    obtain ⟨ha,hb,hc⟩ := hu s hi r w hy L δ hδ hδ1 h0 hM hw V hV i hi'
    have hr' := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg i)
    exact ⟨fun x => (ha x).trans (mul_le_mul_of_nonneg_right hr'
      (sum_nonneg fun _ _ => sq_nonneg _)),hb.trans hr',hc.trans hr'⟩)
    (fun i hi' => (he i (hpre i hi')).2.1.trans (mul_le_mul_of_nonneg_right hd (hl i).le))
    (by
      intro i _ hi'
      obtain ⟨_,_,h1,h2,_⟩ := he i (hpre i hi'.le)
      have hp : 0 ≤ δ^4*clock9 L i := mul_nonneg (by positivity) (hl i).le
      have hp' : 0 ≤ δ^2*clock9 L i := mul_nonneg (by positivity) (hl i).le
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd
        (by positivity : 0 ≤ δ^6)) (sq_nonneg _)),h2,
        (htwo i).2.trans (by linarith only [hp]),(hT i hi').2.le.trans (by linarith only [hp']),hl i⟩)
    hsmall
  let S := ∑ i ∈ range T, ‖Arx.nv p q θ ((run i).1.1-θ)‖^2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hH : a/2*clock9 L T ≤ (L:ℝ)+K*S := H
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity : 0 ≤ (L:ℝ)+S))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < a/2)]
  linarith only [hH,le_mul_of_one_le_left (Nat.cast_nonneg L : (0:ℝ) ≤ L) hK]
end TAC
