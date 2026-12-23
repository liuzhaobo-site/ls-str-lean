import Paper.BurstRectangularApplication
import Paper.SourceCoordinateMatrix
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GenuineNoise GuoGlobal GuoEndpoint GrowthNoise EndpointFinal FirStoppedScore
universe u

theorem source_actual_coordinate_burst_information (guo : GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Vec (p+(q+1))) (m k : ℕ) (Ac Bc : ℝ[X])
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hAdegr : Ac=0 ∨ Ac.natDegree+k≤p) (hBdegr : Bc.natDegree+k<q+1)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q+1)
    (hsize : m+k+1=p+(q+1))
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hRightInv : (GramCov.SourceWeak.numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W)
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
    let Γ := GramCov.LocalEnergy.sourceCoordinateMatrix p q m k Ac Bc S W
    let e : Fin (m+(k+1)) ≃ Fin (p+(q+1)) := finCongr (by omega)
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
      ∀ v : Vec (m+(k+1)),
      c*(min ((n:ℕ):ℝ) J*‖WithLp.toLp 2 v‖^2+J*(v ⬝ᵥ(P*ᵥv)))≤
        v ⬝ᵥ((Γᵀ*(closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.2*Γ)*ᵥv) := by
  dsimp only
  have hbij := GramCov.FrozenTracking.actual_parameter_map_bijective p q m k Ac Bc
    hcop hAc hBc hAdegr hBdegr htight hsize S hRightInv W hW
  have hΓ := (GramCov.LocalEnergy.source_coordinate_bijective p q m k Ac Bc S W hbij).1
  exact source_rectangular_burst_information_lower guo p q truth (m+(k+1))
    (finCongr (by omega)) (GramCov.LocalEnergy.sourceCoordinateMatrix p q m k Ac Bc S W) hΓ hB
    μ F s₀ hs₀ r w hr hw hS σ ν γ γ₁ hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdefined

end Paper002.Moment.BurstWindow
