import TAC.Safety8
import TAC.SafeLimit
namespace TAC
open Paper002 Paper002.Moment.BurstWindow MeasureTheory Filter
open scoped ProbabilityTheory
set_option maxHeartbeats 1800000

-- main.tex 196–206. Restart with the full controller and plant history.
theorem run_tail (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (r w : ℕ → ℝ) (n i : ℕ) :
    closedRun p q θ (closedRun p q θ s r w n) (fun j => r (n+j)) (fun j => w (n+j)) i =
      closedRun p q θ s r w (n+i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [closedRun,ih,Nat.add_succ]; rfl

-- main.tex 196–206, 561–577. No independence or measurability of G at n.
theorem restart_safe (p q : ℕ) (θ : Vec (p+(q+1)))
    (hg : θ (Fin.natAdd p 0) ≠ 0)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z (impulseInputPolynomial p q θ) ≠ 0)
    (J : ℝ) (hj : 0 < J) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (n : ℕ)
    (s : ClosedState p q) (r w : ℕ → Ω → ℝ) (δ σ : ℝ)
    (E B C G I : Set Ω),
    let run := fun ω => closedRun p q θ s (fun j => r j ω) (fun j => w j ω)
    let v := fun ω => closedTrajectory p q θ s (fun j => r j ω) (fun j => w j ω)
    s.1.2.PosDef → (∀ᵐ ω ∂μ, ∀ j, closedGain p q (run ω j) ≠ 0) →
    0 < δ → K*δ^2 < 1/4 → K*δ < 1/2 → K*δ^4 ≤ 1/2 →
    MeasurableSet E → MeasurableSet B → MeasurableSet C →
    (∀ᵐ ω ∂μ, ω ∈ I → 3/4 ≤ μ[E.indicator (fun _ => (1:ℝ)) | F n] ω) →
    (∀ᵐ ω ∂μ, ω ∈ I → μ[(E \ B).indicator (fun _ => (1:ℝ)) | F n] ω ≤ 1/8) →
    (∀ᵐ ω ∂μ, ω ∈ I → μ[((E ∩ B) \ C).indicator (fun _ => (1:ℝ)) | F n] ω ≤ 1/8) →
    (∀ᵐ ω ∂μ, ω ∈ E ∩ B ∩ C → ω ∈ G →
      ∃ L ℓ A, stopped_bounds p q θ (run ω n) (fun j => r (n+j) ω) (fun j => w (n+j) ω) J δ σ L ℓ A) →
    ∃ S : Set Ω, MeasurableSet S ∧
      (∀ᵐ ω ∂μ, ω ∈ S → ω ∈ G → ∀ t, leverage (run ω (n+t)).1.2 (v ω (n+t)) ≤ δ) ∧
      (∀ᵐ ω ∂μ, ω ∈ I → 1/2 ≤ μ[S.indicator (fun _ => (1:ℝ)) | F n] ω) := by
  obtain ⟨K,hk,ha⟩ := safe_intersection p q θ hg hB J hj
  refine ⟨K,hk,?_⟩
  intro Ω m μ inst F n s r w δ σ E B C G I run v hi hd hd0 h1 h2 h3 he hb hc h4 h5 h6 hu
  obtain ⟨S,hs,hv,hp⟩ := ha μ F n (fun ω => run ω n) (fun ω j => r (n+j) ω)
    (fun ω j => w (n+j) ω) δ σ E B C G I hd0 h1 h2 h3 he hb hc h4 h5 h6 (by
      filter_upwards [hu,hd] with ω h hx
      intro hω hG
      refine ⟨closed_information_positive p q θ s hi _ _ n,?_,h hω hG⟩
      intro j
      unfold run
      rw [run_tail]
      exact hx _)
  refine ⟨S,hs,?_,hp⟩
  filter_upwards [hv] with ω hx
  intro he' hg' t
  have ht := (hx he' hg' t).le
  simp only [run,closedTrajectory,run_tail] at ht
  exact ht

universe u
-- main.tex 196–206, 261–272, 561–577, 618–662. Conditional reduction only.
theorem performance_from_stopped (estimates :
    ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q : ℕ) (truth : Vec (p+(q+1)))
    (hPlantMin : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s_init : Paper002.ClosedState p q) (hI : s_init.1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hmean : ∀j,μ[w j|Paper002.fullReferenceFiltration r w hr hw j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (|w j ω|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (hdefined : ∀ᵐω∂μ,∀j,Paper002.closedGain p q
      (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) j)≠0),
    let run := fun n ω => closedRun p q truth s_init (fun j => r j ω) (fun j => w j ω) n
    let v := fun ω => closedTrajectory p q truth s_init (fun j => r j ω) (fun j => w j ω)
    let F := fullReferenceFiltration r w hr hw
    let V := fun ω n => energy (run n ω).1.2 ((run n ω).1.1-truth)
    let h := fun ω n => leverage (run n ω).1.2 (v ω n)
    let M := fun ω => information s_init.1.2 (v ω)
    let L := fun ω n => Paper002.Moment.BurstWindow.smallestEigenvalue (by omega)
      (M ω n) (information_positive_all _ (v ω) hI n).isHermitian
    let D := fun ω n => Real.log (1+‖GramCov.euclideanOperator (M ω n)‖ / L ω n)

    let G := levels μ r w hr hw ν
    (∀ k, ∃ c : ℝ, 0 < c ∧ ∀ n, ∀ j : ℕ,
      let U := {ω | ω ∈ G k ∧ (j:ℝ) ≤ L ω n ∧ L ω n < (j:ℝ)+1}
      let I := {ω | ω ∈ U ∧ 1+V ω n+coordinateSquare (v ω n)+D ω n ≤ c*L ω n}
      (p = 0 → ∃ K : ℝ, ∀ N : ℕ, ∃ S : Set Ω, MeasurableSet S ∧
        (∀ᵐ ω ∂μ, ω ∈ S → ω ∈ U → ∀ t < N, h ω (n+t) ≤ K) ∧
        (∀ᵐ ω ∂μ, ω ∈ I → 1/2 ≤ μ[S.indicator (fun _ => (1:ℝ)) | F n] ω)) ∧
      (0 < p → ∃ J : ℝ, 0 < J ∧ ∀ K : ℝ, 0 < K →
        ∃ (δ : ℝ) (E B C : Set Ω), 0 < δ ∧ K*δ^2 < 1/4 ∧ K*δ < 1/2 ∧ K*δ^4 ≤ 1/2 ∧
        MeasurableSet E ∧ MeasurableSet B ∧ MeasurableSet C ∧
        (∀ᵐ ω ∂μ, ω ∈ I → 3/4 ≤ μ[E.indicator (fun _ => (1:ℝ)) | F n] ω) ∧
        (∀ᵐ ω ∂μ, ω ∈ I → μ[(E \ B).indicator (fun _ => (1:ℝ)) | F n] ω ≤ 1/8) ∧
        (∀ᵐ ω ∂μ, ω ∈ I → μ[((E ∩ B) \ C).indicator (fun _ => (1:ℝ)) | F n] ω ≤ 1/8) ∧
        (∀ᵐ ω ∂μ, ω ∈ E ∩ B ∩ C → ω ∈ U →
          ∃ l ℓ A, stopped_bounds p q truth (run n ω) (fun i => r (n+i) ω)
            (fun i => w (n+i) ω) J δ σ l ℓ A)))) : Performance.{u} := by
  apply performance_from_finite_strata
  intro Ω m μ inst p q θ hB s hi r w hr hw σ ν hσ hν hm hv hh href hd run v F V h M L D G k
  obtain ⟨c,hc,hu⟩ := estimates μ p q θ hB s hi r w hr hw σ ν hσ hν hm hv hh href hd k
  refine ⟨c,hc,?_⟩
  intro n j
  obtain ⟨hf,ha⟩ := hu n j
  rcases Nat.eq_zero_or_pos p with hp|hp
  · obtain ⟨K,hh'⟩ := hf hp
    refine ⟨K,fun N => ?_⟩
    obtain ⟨S,hs,ht,hy⟩ := hh' N
    exact ⟨S,hs,ht.mono fun _ h0 hx hl hr hg => h0 hx ⟨hg,hl,hr⟩,
      hy.mono fun _ h0 hg he hl hr => h0 ⟨⟨hg,hl,hr⟩,he⟩⟩
  obtain ⟨J,hj,he⟩ := ha hp
  have hb : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z (impulseInputPolynomial p q θ) ≠ 0 := by
    intro z hz
    simpa only [Polynomial.eval_map,Polynomial.aeval_def,GramCov.GrowthState.trueInputCoefficients,
      input_polynomial_ofFn] using hB z hz
  have hg : θ (Fin.natAdd p 0) ≠ 0 := by
    have h0 := hb 0 (by simp)
    simpa [impulseInputPolynomial,Fin.sum_univ_succ] using h0
  obtain ⟨K,hk,ht⟩ := restart_safe p q θ hg hb J hj
  obtain ⟨δ,E,B,C,hδ,h1,h2,h3,hm1,hm2,hm3,h4,h5,h6,h7⟩ := he K hk
  obtain ⟨S,hs,h8,h9⟩ := ht μ F n s r w δ σ E B C _ _ hi hd hδ h1 h2 h3 hm1 hm2 hm3 h4 h5 h6 h7
  exact ⟨δ,fun _ => ⟨S,hs,h8.mono fun _ h0 hx hl hr hg t _ => h0 hx ⟨hg,hl,hr⟩ t,
    h9.mono fun _ h0 hg he hl hr => h0 ⟨⟨hg,hl,hr⟩,he⟩⟩⟩
end TAC
