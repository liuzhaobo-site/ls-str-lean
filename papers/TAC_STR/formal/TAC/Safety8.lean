import TAC.Exit8
namespace TAC
open Paper002 Paper002.Moment.BurstWindow Matrix MeasureTheory Filter
open scoped ProbabilityTheory
set_option maxHeartbeats 1800000
-- main.tex 561–577. Conditions at a single restart, allowing a random history.
def stopped_bounds (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (r w : ℕ → ℝ) (J δ σ L : ℝ) (ℓ : ℕ → ℝ) (A : ℕ → Mat (p+(q+1))) : Prop :=
    let run := closedRun p q θ s r w
    let M := fun t => (run t).1.2
    let e := fun t => (run t).1.1 - θ
    let φ := closedTrajectory p q θ s r w
    let u : ClosedState p q := ((θ,s.1.2),s.2)
    let z := closedTrajectory p q θ u r 0
    let h := fun t => leverage (M t) (φ t)
    let N := fun v => coordinateSquare (coeffVector (p+q) (symbolMap p q θ v - impulseInputPolynomial p q v))
    let P := fun t => ∀ i < t, h i < δ ∧ energy (A i) (e i) < δ^2*ℓ i/4
    0 ≤ L ∧ σ^2 ≤ δ^2*L ∧ Monotone ℓ ∧ (∀ t, 0 < ℓ t) ∧
    (∀ t, (A t).PosDef) ∧
    (∀ t, P t → ∀ v, energy (A t) v ≤ J*energy (M t) v ∧
      ℓ t*coordinateSquare v ≤ energy (A t) v ∧
      (L+t)*N v ≤ J*energy (A t) v ∧ (z t ⬝ᵥ v)^2 ≤ J*δ^2*energy (A t) v) ∧
    (∀ t, P t → energy (A t)⁻¹ (M t *ᵥ e t) ≤ δ^4*ℓ t) ∧
    (∀ t, P t → |∑ i ∈ Finset.range t, (w i^2-σ^2)| ≤ δ^2*(L+t))

-- main.tex 196–206, 562. Local estimates need only hold on the moment level.
theorem safe_intersection (p q : ℕ) (θ : Vec (p+(q+1)))
    (hg : θ (Fin.natAdd p 0) ≠ 0)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z (impulseInputPolynomial p q θ) ≠ 0)
    (J : ℝ) (hj : 0 < J) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (n : ℕ)
    (s : Ω → ClosedState p q) (r w : Ω → ℕ → ℝ) (δ σ : ℝ)
    (E B C G I : Set Ω), 0 < δ → K*δ^2 < 1/4 → K*δ < 1/2 → K*δ^4 ≤ 1/2 →
    MeasurableSet E → MeasurableSet B → MeasurableSet C →
    (∀ᵐ ω ∂μ, ω ∈ I → 3/4 ≤ μ[E.indicator (fun _ => (1:ℝ)) | F n] ω) →
    (∀ᵐ ω ∂μ, ω ∈ I → μ[(E \ B).indicator (fun _ => (1:ℝ)) | F n] ω ≤ 1/8) →
    (∀ᵐ ω ∂μ, ω ∈ I → μ[((E ∩ B) \ C).indicator (fun _ => (1:ℝ)) | F n] ω ≤ 1/8) →
    (∀ᵐ ω ∂μ, ω ∈ E ∩ B ∩ C → ω ∈ G → (s ω).1.2.PosDef ∧
      (∀ i, closedGain p q (closedRun p q θ (s ω) (r ω) (w ω) i) ≠ 0) ∧
      ∃ L ℓ A, stopped_bounds p q θ (s ω) (r ω) (w ω) J δ σ L ℓ A) →
    ∃ S : Set Ω, MeasurableSet S ∧
      (∀ᵐ ω ∂μ, ω ∈ S → ω ∈ G → ∀ i, leverage
        (closedRun p q θ (s ω) (r ω) (w ω) i).1.2
        (closedTrajectory p q θ (s ω) (r ω) (w ω) i) < δ) ∧
      (∀ᵐ ω ∂μ, ω ∈ I → 1/2 ≤ μ[S.indicator (fun _ => (1:ℝ)) | F n] ω) := by
  obtain ⟨K,hk,ha⟩ := physical_nonexit p q θ hg hB J hj
  refine ⟨K,hk,?_⟩
  intro Ω m μ inst F n s r w δ σ E B C G I hd h1 h2 h3 he hb hc h4 h5 h6 hu
  refine ⟨E ∩ B ∩ C,(he.inter hb).inter hc,?_,?_⟩
  · filter_upwards [hu] with ω hx
    intro hω hw i
    obtain ⟨hi,hd',L,ℓ,A,hL,hs,hl,hlp,hA,hg',hsc,hn⟩ := hx hω hw
    exact (ha (s ω) (r ω) (w ω) hi hd' δ σ L ℓ A hd hL hs hl hlp h1 h2 h3 hA hg' hsc hn i).1
  · filter_upwards [h4,h5,h6,arx_conditional_loss μ F n E B he hb,
      arx_conditional_loss μ F n (E ∩ B) C (he.inter hb) hc] with ω h4' h5' h6' h7 h8
    intro hi
    linarith [h4' hi,h5' hi,h6' hi]
end TAC
