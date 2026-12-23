import Paper.BurstOriginalWholeProbability
import Paper.SourceFixedTransientData
import Paper.CommonStability
set_option autoImplicit false
set_option maxHeartbeats 16000000
namespace GramCov.GlobalActual
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Asymptotics Paper002 Paper002.Moment
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy GramCov.FrozenDerivative GramCov.FrozenTracking
  GramCov.CanonicalNoise GramCov.GrowthState Paper002.Moment.BurstWindow Paper002.Moment.GuoGlobal
open scoped BigOperators ProbabilityTheory ENNReal Topology
attribute [local instance] sign_path_probability
universe u
-- main.tex340-347,350-366,995-1055. Actual Guo burst data and countable noise restoration discharge every initial budget.
theorem source_original_transition_probability (guo : GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Vec (p+(q+1))) (hp : 1≤p) (a k : ℕ) (Ac Bc D : ℝ[X])
    (hfactorA : 1-impulseOutputPolynomial p q truth=1+D*Ac) (hdk : D.natDegree≤k)
    (hfactor : impulseInputPolynomial p q truth=D*Bc)
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hAdegr : Ac=0 ∨ Ac.natDegree+k≤p) (hBdegr : Bc.natDegree+k<q+1)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q+1)
    (hsize : (a+1)+k+1=p+(q+1))
    (S : (Fin (a+1)→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hRightInv : (GramCov.SourceWeak.numeratorCoefficientMap p (q+1) (a+1) Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat (a+1)) (hW : IsUnit W)
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (cP : Fin (a+1)→ℕ→ℝ)
    (hcPlaw : ∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=
      (sourceWhitenedTransferNumerator p (q+1) (a+1) D S W i:PowerSeries ℝ))
    : ∃Mlyap δlyap Clyap κlyap : ℝ,1≤Mlyap ∧ 0<δlyap ∧ 0<Clyap ∧ 0<κlyap ∧ κlyap<1 ∧
      (∀(state : Paper002.ClosedState p q)(rr ww : ℝ),Paper002.closedGain p q state≠0 →
        ‖WithLp.toLp 2 (state.1.1-truth)‖≤δlyap →
        trueplantStateEnergy p q truth hB Mlyap (Paper002.closedStep p q truth state rr ww)≤
          κlyap*trueplantStateEnergy p q truth hB Mlyap state+Clyap*(rr^2+ww^2)) ∧
      ∀{Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s₀ : Paper002.ClosedState p q)
    (r w : ℕ → Ω → ℝ) (hr : ∀ n,Measurable (r n)) (hw : ∀ n,Measurable (w n))
    (hI : s₀.1.2.PosDef) (σ ν γ γ₁ : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hγ : 2/ν<γ) (hγ1 : γ<1) (hγγ₁ : (1+γ)/2<γ₁) (hγ₁ : γ₁<1)
    (hmean : ∀ n,μ[w n|Paper002.fullReferenceFiltration r w hr hw n]=ᵐ[μ] fun _ => 0)
    (hvar : ∀ n,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐ ω ∂μ,∃ Y : ℝ,∀ n,|r n ω|≤Y)
    (hdefined : ∀ᵐ ω ∂μ,∀ n,Paper002.closedGain p q
      (Paper002.closedRun p q truth s₀ (fun j => r j ω) (fun j => w j ω) n)≠0)
    (Zprior : Matrix (Fin (a+1)) (Fin (k+1)) ℝ)
    (Lstar ζentry : ℝ) (hζ : 0<ζentry),
    let χ:=fun n=>GramCov.InitialTransient.actualTransientRow p q (a+1) k truth Ac Bc S W cP s₀ 0 0 n
    let Tfilter:=sourceWhitenedTransferNumerator p (q+1) (a+1) D S W
    let b:=Polynomial.toFn (a+1) Bc
    let Fz:=conjugateState (-W) (companionMatrix b)
    let cz:=(-W)*ᵥinputImpulse b
    let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
    let e : Fin ((a+1)+(k+1))≃Fin (p+(q+1)):=finCongr (by omega)
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let P:=Matrix.reindex e.symm e.symm (rangeProjection (actualImpulseGram p q truth Γs (p+(q+1)))
      (actual_impulse_gram_positive p q truth Γs (p+(q+1))))
    let hbij:=actual_parameter_map_bijective p q (a+1) k Ac Bc hcop hAc hBc hAdegr hBdegr htight hsize S hRightInv W hW
    let F:=Paper002.fullReferenceFiltration r w hr hw
    let Gn:=fun n=>{ω | (∑j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2}
    let Target:=fun n=>{ω | sourceWholeTransitionSuccess p q (a+1) k truth Ac Bc S W hbij Tfilter cP Fz cz
      (Γ*(1-P)) s₀ hI r w χ Zprior δlyap Lstar ζentry γ₁ n ω}
    (∀ω,GramCov.InitialTransient.actualTransientRows p q (a+1) k truth Ac Bc S W cP s₀
      (fun j=>r j ω) (fun j=>w j ω) χ) ∧
    ∀ᵐω∂μ,∀ᶠn in atTop,ω∈sourceBurstEligible p q truth s₀ r w γ₁ n→ω∈Gn n→
      (3/4:ℝ)≤μ[(Target n).indicator (fun _=>(1:ℝ))|F (n+(p+(q+1)))] ω := by
  obtain ⟨Mlyap,δlyap,Clyap,κlyap,hMlyap,hδlyap,hClyap,hκlyap,hκlyap1,hcommon⟩:=
    actual_common_stable_energy p q truth hB
  refine ⟨Mlyap,δlyap,Clyap,κlyap,hMlyap,hδlyap,hClyap,hκlyap,hκlyap1,hcommon,?_⟩
  intro Ω mΩ μ hμ s₀ r w hr hw hI σ ν γ γ₁ hσ hν hγ hγ1 hγγ₁ hγ₁ hmean hvar hhigh href hdefined Zprior Lstar ζentry hζ
  let χ:=fun n=>GramCov.InitialTransient.actualTransientRow p q (a+1) k truth Ac Bc S W cP s₀ 0 0 n
  have hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z (impulseInputPolynomial p q truth)≠0:=by
    intro z hz
    simpa only [input_polynomial_ofFn,GramCov.GrowthState.trueInputCoefficients,Polynomial.eval_map,
      Polynomial.aeval_def] using hB z hz
  have hminDBc : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z (D*Bc)≠0:=by
    simpa only [←hfactor] using hmin
  obtain ⟨ρ,Cξ,hρ,hρ1,hCξ,hχ,hident⟩:=GramCov.InitialTransient.source_actual_transient_fixed_data.{u}
    p q a k truth D Ac Bc hp hfactorA hfactor hminDBc hAc hAdegr hBdegr hsize S hRightInv W hW cP hcPlaw s₀
  have hprob:=source_original_whole_transition_probability guo p q truth hp a k Ac Bc D hfactorA hdk hfactor hcop hAc hBc
    hAdegr hBdegr htight hsize S hRightInv W hW hB cP hcPlaw
    Mlyap δlyap Clyap κlyap hMlyap hδlyap hClyap hκlyap hκlyap1 hcommon
    μ s₀ r w hr hw hI σ ν γ γ₁ hσ hν hγ hγ1 hγγ₁ hγ₁ hmean hvar hhigh href hdefined
    χ Cξ ρ hρ.le hρ1 hCξ hχ Zprior Lstar ζentry hζ
  refine ⟨?_,hprob⟩
  intro ω n i
  have hBcmin:=(factored_minimum_phase _ D Bc hfactor hmin).2
  have heq:=GramCov.InitialTransient.source_actual_transient_row_independent p q a k truth D Ac Bc hp
    hfactorA hfactor hBcmin hAc hAdegr hBdegr hsize S hRightInv W hW cP hcPlaw s₀
    (fun j=>r j ω) (fun j=>w j ω) 0 0 n
  have hi:=congrFun heq i
  dsimp only [GramCov.InitialTransient.actualTransientRow] at hi
  change _=_+_+GramCov.InitialTransient.actualTransientRow p q (a+1) k truth Ac Bc S W cP s₀ 0 0 n i
  dsimp only [GramCov.InitialTransient.actualTransientRow]
  linarith only [hi]
end GramCov.GlobalActual
