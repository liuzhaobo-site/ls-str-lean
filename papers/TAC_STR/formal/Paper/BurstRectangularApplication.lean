import Paper.BurstRectangularCoordinates
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GenuineNoise GuoGlobal GuoEndpoint GrowthNoise EndpointFinal FirStoppedScore
universe u

theorem source_rectangular_burst_information_lower (guo : GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Vec (p+(q+1))) (m : ℕ) (e : Fin m ≃ Fin (p+(q+1)))
    (Γ : Matrix (Fin (p+(q+1))) (Fin m) ℝ)
    (hΓ : Function.Injective (fun x : Vec m => Γ*ᵥx))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState p q) (hs₀ : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ) (hr : ∀ n,Measurable[F 0] (r n)) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hS : ∀ ω,(s₀ ω).1.2.PosDef) (σ ν γ γ₁ : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hγ : 2/ν<γ) (hγγ₁ : γ<γ₁) (hγ₁ : γ₁<1)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ] fun _ => 0)
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐ ω ∂μ,∃ Y : ℝ,∀ n,|r n ω|≤Y)
    (hdefined : ∀ᵐ ω ∂μ,∀ n,closedGain p q
      (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)≠0) :
    let Γs := Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let P := Matrix.reindex e.symm e.symm (rangeProjection (actualImpulseGram p q truth Γs (p+(q+1)))
      (actual_impulse_gram_positive p q truth Γs (p+(q+1))))
    ∀ᵐ ω ∂μ,∃ c : ℝ,0<c ∧ ∀ᶠ n in atTop,
      |truth (Fin.natAdd p 0)|/2≤|closedGain p q
        (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)-truth (Fin.natAdd p 0)| →
      ((n:ℕ):ℝ)^γ₁≤(closedInput p q
        (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2 →
      (∑ j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2 →
      let J := (closedInput p q (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2/
        (Real.log (Real.exp 1+((n:ℕ):ℝ)))^((p+(q+1))-1)
      ∀ v : Vec m,
      c*(min ((n:ℕ):ℝ) J*‖WithLp.toLp 2 v‖^2+J*(v ⬝ᵥ(P*ᵥv)))≤
        v ⬝ᵥ((Γᵀ*(closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.2*Γ)*ᵥv) := by
  dsimp only
  let Γs := Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  have hΓs := reindexed_rectangular_injective e Γ hΓ
  have hsource := source_burst_information_lower guo p q truth Γs hΓs hB μ F s₀ hs₀ r w hr hw hS σ ν γ γ₁
    hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdefined
  filter_upwards [hsource] with ω hω
  obtain ⟨c,hc,hbound⟩ := hω
  refine ⟨c,hc,?_⟩
  filter_upwards [hbound] with n hn hb hu hg v
  let J := (closedInput p q (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2/
    (Real.log (Real.exp 1+((n:ℕ):ℝ)))^((p+(q+1))-1)
  exact rectangular_burst_lower_transfer e Γ
    (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.2
    (rangeProjection (actualImpulseGram p q truth Γs (p+(q+1)))
      (actual_impulse_gram_positive p q truth Γs (p+(q+1)))) c (min ((n:ℕ):ℝ) J) J (hn hb hu hg) v

end Paper002.Moment.BurstWindow
