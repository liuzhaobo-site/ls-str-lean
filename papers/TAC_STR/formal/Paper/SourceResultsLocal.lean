import Paper.LiteratureMatrixStopping
import Paper.LiteratureGuoBounds
import Paper.SourceGuoFixedPriorAdapter
import LegacyPaper002.GuoBurstsFinal
import Paper.OuterSource
import LegacyPaper002.FirGuoApplication
import LegacyPaper002.EndpointFinal
import Paper.BurstWhole
import Paper.SourceAnnihilatorComplete
import Paper.SourceGlobalB3Complete
import Paper.SourceNonexitFull
import Paper.SourceOriginalFirCoolingAndBudget
import Paper.BurstOriginalTransition
set_option autoImplicit false
set_option maxHeartbeats 5000000

-- Original results with the locally proved LS and bounded matrix consequences supplied internally.
-- Original hypotheses and the order of all constants are retained.
-- This module does not claim the full original Guo or Tropp statements.
namespace Paper002.Moment.GuoBurstsFinal
open Paper002
open Paper002.Moment
open Paper002.Moment.GuoBurstsFinal
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ENNReal ProbabilityTheory Topology MatrixOrder BigOperators
open FirStoppedScore GuoGlobal GuoBursts GrowthProduct GrowthRLS GrowthApplication GrowthNoise
universe u
theorem original_bursts_local : (∀ 
    (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState p q) (hs₀ : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ) (hr : ∀ n,Measurable[F 0] (r n)) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hS : ∀ ω,(s₀ ω).1.2.PosDef) (σ ν γ : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hγ : 2/ν<γ) (hγ1 : γ<1)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ] fun _ => 0)
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐ ω ∂μ,∃ Y : ℝ,∀ n,|r n ω|≤Y)
    (hdefined : ∀ᵐ ω ∂μ,∀ n,closedGain p q
      (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)≠0) ,

    ∀ᵐ ω ∂μ,
      (¬(fun N => ∑ j ∈ Finset.range N,(closedResidual p q truth (s₀ ω)
        (fun j => r j ω) (fun j => w j ω) j)^2)=o[atTop] (fun n : ℕ => (n:ℝ))) →
      ∃ᶠ n in atTop,
        |closedGain p q (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)-truth (Fin.natAdd p 0)|≥
          |truth (Fin.natAdd p 0)|/2 ∧
        (n:ℝ)^γ≤(closedInput p q
          (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2) := by
  exact @Paper002.Moment.GuoBurstsFinal.original_bursts GramCov.LiteratureGuo.guo_regularized_bounds
end Paper002.Moment.GuoBurstsFinal


namespace GramCov
open GramCov
open Matrix RLS MeasureTheory Filter
open scoped MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology ENNReal
universe u
theorem source_outer_comparison_constants_local : (∀ (d b : ℕ) (M s K σ2 : ℝ)
    (hM : 0≤M) (hs : 2<s) (hK : 0≤K) (hσ : 0<σ2) ,

    ∃ c : ℝ, 0<c ∧ ∀ η : ℝ, 0<η → ∃ R : ℝ, 0≤R ∧
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℕ mΩ) 
      (W : ℕ → Ω → Vec b) (hW : ∀ n, StronglyMeasurable[ℱ (n+1)] (W n))
      (v : ℕ → Ω → Vec d) (F : ℕ → Ω → Matrix (Fin d) (Fin b) ℝ)
      (hv : ∀ n i, StronglyMeasurable[ℱ n] (fun ω => v n ω i))
      (hF : ∀ n i j, StronglyMeasurable[ℱ n] (fun ω => F n ω i j))
      (hvb : ∀ n ω, innovationSize (v n ω)≤M)
      (hFb : ∀ n ω, ‖euclideanOperator (F n ω)‖≤M)
      (hMoment : ∀ n, Paper002.positiveConditionalMoment (ℱ n) μ
        (fun ω => ENNReal.ofReal (innovationSize (W n ω)^s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K)
      (hmean : ∀ n i, μ[fun ω => W n ω i | ℱ n] =ᵐ[μ] fun _ => 0)
      (hcov : ∀ n i j, μ[fun ω => W n ω i*W n ω j | ℱ n] =ᵐ[μ]
        fun _ => σ2*(1:Mat b) i j),
      (fun _ => 1-η) ≤ᵐ[μ]
        μ[({ω | ∀ n, c •
          (∑ j ∈ Finset.range n, (vecMulVec (v j ω) (v j ω) + F j ω*(F j ω)ᵀ))
          -(∑ j ∈ Finset.range n,
            vecMulVec (v j ω + F j ω *ᵥ W j ω) (v j ω + F j ω *ᵥ W j ω)) ≤
          R • (1:Mat d)}.indicator (fun _ => (1:ℝ))) | ℱ 0]) := by
  have h := @GramCov.source_outer_comparison_constants
  simpa only [GramCov.LiteratureMatrixStopping.normalized_matrix_lower_bound, forall_true_left, forall_true_iff] using h
end GramCov


namespace Paper002.Moment.FirStoppedScore
open Paper002
open Paper002.Moment
open Paper002.Moment.FirStoppedScore
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ENNReal ProbabilityTheory Topology MatrixOrder
universe u
theorem fir_bounded_with_accepted_guo_local : (∀ {q : ℕ} 
    (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0) ,

    ∃ δ : ℝ, 0 < δ ∧ ∀ M Y s Ks : ℝ, 0 ≤ M → 0 ≤ Y →
      2 < s → s < 3 → 0 ≤ Ks →
      ∃ C L₀ : ℝ, 0 ≤ C ∧ 0 < L₀ ∧
        FirNonexitStatement.{u} b δ M Y s Ks C L₀ ∧ FirAcceptedPost.{u} b δ M Y s Ks) := by
  intro q
  exact @Paper002.Moment.FirStoppedScore.fir_bounded_with_accepted_guo q (GramCov.GlobalActual.guo_fixed_prior_of_original GramCov.LiteratureGuo.guo_regularized_bounds)
end Paper002.Moment.FirStoppedScore


namespace Paper002.Moment.EndpointFinal
open Paper002
open Paper002.Moment
open Paper002.Moment.EndpointFinal
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ENNReal ProbabilityTheory Topology MatrixOrder BigOperators
open FirStoppedScore GuoGlobal GuoBursts GrowthProduct GrowthRLS GrowthApplication GrowthNoise
open GuoEndpoint EndpointProduct EndpointState EndpointApplication EndpointRates EndpointClosure GenuineNoise
universe u
theorem original_guo_applicability_local : (∀ 
    (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState p q) (hs₀ : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ) (hr : ∀ n,Measurable[F 0] (r n)) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hS : ∀ ω,(s₀ ω).1.2.PosDef) (σ ν γ η : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hγ : 2/ν<γ) (hγ1 : γ<1) (hη : 0<η)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ] fun _ => 0)
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐ ω ∂μ,∃ Y : ℝ,∀ n,|r n ω|≤Y)
    (hdefined : ∀ᵐ ω ∂μ,∀ n,closedGain p q
      (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)≠0) ,

    ∀ᵐ ω ∂μ,
      let φ := closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω)
      let run := fun n => closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let residual := closedResidual p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω)
      let V := fun n => energy (run n).1.2 ((run n).1.1-truth)
      let l := atTop ⊓ 𝓟 {N | η≤|closedGain p q (run N)-truth (Fin.natAdd p 0)|}
      (∀ n,(run n).1.2 *ᵥ ((run n).1.1-truth)=
        (s₀ ω).1.2 *ᵥ ((s₀ ω).1.1-truth)+∑ j ∈ Finset.range n,w j ω • φ j) ∧
      (∀ n,V (n+1)=V n+w n ω^2-(residual n+w n ω)^2/(1+leverage (run n).1.2 (φ n))) ∧
      ((fun n => V n+coordinateSquare (run n).1.1)=O[atTop]
        (fun n => Real.log (Real.exp 1+regressorEnergy φ n))) ∧
      ((fun N => ∑ j ∈ Finset.range N,residual j^2/(1+leverage (run j).1.2 (φ j)))=O[atTop]
        (fun n => Real.log (Real.exp 1+regressorEnergy φ n))) ∧
      (regressorEnergy φ =O[l] (fun n : ℕ => (n:ℝ))) ∧
      ((fun N => ∑ j ∈ Finset.range N,residual j^2)=O[l] (fun n : ℕ => (n:ℝ)^γ)) ∧
      (prefixSquareMax φ =O[l] (fun n : ℕ => (n:ℝ)^γ)) ∧
      (V =O[l] (fun n : ℕ => Real.log (n:ℝ)))) := by
  exact @Paper002.Moment.EndpointFinal.original_guo_applicability GramCov.LiteratureGuo.guo_regularized_bounds
end Paper002.Moment.EndpointFinal


namespace Paper002.Moment.BurstWindow
open Paper002
open Paper002.Moment
open Paper002.Moment.BurstWindow
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
open GenuineNoise GuoGlobal GuoEndpoint GrowthNoise EndpointFinal FirStoppedScore
open GramCov.RecordMeasure
universe u
theorem source_burstinfo_complete_local : (∀ 
    (p q : ℕ) (truth : Vec (p+(q+1))) (m k : ℕ) (Ac Bc D : ℝ[X])
    (hfactorA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hfactorB : impulseInputPolynomial p q truth=D*Bc)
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
      (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)≠0) ,

    (1≤p →
    let Tfilter:=GramCov.SourceWeak.sourceWhitenedTransferNumerator p (q+1) m D S W
    let b:=Polynomial.toFn m Bc
    let Fz:=sourceNoiseTransition m Bc W
    let cz:=sourceNoiseInput m Bc W
    ∃ cP : Fin m → ℕ → ℝ,(∀ i,Summable (fun j : ℕ=>|cP i j|)) ∧
      (∀ i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=(Tfilter i:PowerSeries ℝ)) ∧
    (∀ n : ℕ,MeasurableSet[F (n+(p+(q+1)))] {ω | (∑ j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2}) ∧
    let Γ := GramCov.LocalEnergy.sourceCoordinateMatrix p q m k Ac Bc S W
    let e : Fin (m+(k+1)) ≃ Fin (p+(q+1)) := finCongr (by omega)
    let Γs := Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let P := Matrix.reindex e.symm e.symm (rangeProjection (actualImpulseGram p q truth Γs (p+(q+1)))
      (actual_impulse_gram_positive p q truth Γs (p+(q+1))))
    let VK:=Γ*(1-P)
    ∀ᵐ ω ∂μ,(∀ n : ℕ,(3:ℝ)/4≤μ[({x | (∑ j∈Finset.range (p+(q+1)),w (n+j) x^2)≤
      4*((p+(q+1):ℕ):ℝ)*σ^2}.indicator (fun _ => (1:ℝ)))|F n] ω) ∧
      ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ᶠ n in atTop,
      |truth (Fin.natAdd p 0)|/2≤|closedGain p q
        (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)-truth (Fin.natAdd p 0)| →
      ((n:ℕ):ℝ)^γ₁≤(closedInput p q
        (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2 →
      (∑ j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2 →
      let J := (closedInput p q (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2/
        (Real.log (Real.exp 1+((n:ℕ):ℝ)))^((p+(q+1))-1)
      let Λ := (Real.log (Real.exp 1+((n:ℕ):ℝ)))^(2*((p+(q+1))-1))
      (∀ v : Vec (m+(k+1)),c*(min ((n:ℕ):ℝ) J*‖WithLp.toLp 2 v‖^2+J*(v ⬝ᵥ(P*ᵥv)))≤
        v ⬝ᵥ((Γᵀ*(closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.2*Γ)*ᵥv)) ∧
      energy (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.2
        ((closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.1-truth)≤
          C*Real.log (Real.exp 1+((n:ℕ):ℝ)) ∧
      GuoBursts.physicalHistorySquare p q (closedRun p q truth (s₀ ω)
        (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1))))≤C*J*Λ ∧
      Matrix.trace (Γᵀ*(closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.2*Γ)≤
        C*(((n:ℕ):ℝ)+J*Λ) ∧
      ‖WithLp.toLp 2 (actualFullExpandedState p q m k (m+(k+1)) truth Ac Bc
        Tfilter cP Fz cz VK (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (n+(p+(q+1))))‖^2≤C*J*Λ) ∧
    (∀ (truthF : Vec (0+(q+1))) (sF : Ω → ClosedState 0 q),Measurable[F 0] sF →
      ∀ hSF : (∀ ω,(sF ω).1.2.PosDef),
      (∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
        (GramCov.GrowthState.trueInputCoefficients 0 q truthF)).map Complex.ofRealHom).eval z≠0) →
      (∀ᵐ ω ∂μ,∀ n,closedGain 0 q (closedRun 0 q truthF (sF ω) (fun j=>r j ω) (fun j=>w j ω) n)≠0) →
      FirBurstConclusion (GramCov.LiteratureGuo.guo_regularized_bounds.{u}) q truthF μ F sF r w hSF σ ν γ γ₁)) := by
  exact @Paper002.Moment.BurstWindow.source_burstinfo_complete GramCov.LiteratureGuo.guo_regularized_bounds
end Paper002.Moment.BurstWindow


namespace GramCov.LocalEnergy
open GramCov
open GramCov.LocalEnergy
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open GramCov.GrowthState GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators ENNReal ProbabilityTheory Classical
open Paper002.Moment.BurstWindow
universe u
theorem source_annihilator_complete_local : (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q m k : ℕ) (hp : 1≤p) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc) (hDdeg : D.natDegree≤k)
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q+1)
    (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) (Y : ℝ) (hY : 0≤Y) (κ s K γ : ℝ)
    (hκ : 0<κ) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hγ : γ<1) (hγs : 1<γ*s/2) ,

    let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let Tmap:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
    ∃δcov cr Cr cs Cs cw Cw Mnoise Kprior C Cd cjoint cg δcomp : ℝ,∃Rslow : ℝ→ℝ,0<δcov ∧ 0<cr ∧ 0<Cr ∧ 0<cs ∧ 0<Cs ∧ 0<cw ∧ 0<Cw ∧ 0<Mnoise ∧ 1≤Kprior ∧ 0≤C ∧ 0≤Cd ∧ 0<cjoint ∧ 0<cg ∧ 0<δcomp ∧ Measurable Rslow ∧
      (∀x,0≤Rslow x) ∧ Filter.Tendsto Rslow Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun x=>Rslow x/x) Filter.atTop (nhds 0) ∧
      (∀e : Coordinates m (k+1),‖e‖≤δcov→
      ‖euclideanOperator (frozenComparisonNoise p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (coordinateVector e))‖≤Mnoise ∧
      let f:=coordinateVector e
      let C:=frozenComparisonNoise p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap f
      let Q:=C*Cᵀ
      (cr*‖e.1‖^2≤f ⬝ᵥ(Q*ᵥf) ∧ f ⬝ᵥ(Q*ᵥf)≤Cr*‖e.1‖^2) ∧
      (∀x : EuclideanSpace ℝ (Fin m),cs*‖x‖^2≤Fin.append (WithLp.ofLp x) 0 ⬝ᵥ(Q*ᵥFin.append (WithLp.ofLp x) 0) ∧
        Fin.append (WithLp.ofLp x) 0 ⬝ᵥ(Q*ᵥFin.append (WithLp.ofLp x) 0)≤Cs*‖x‖^2) ∧
      (∀y : EuclideanSpace ℝ (Fin (k+1)),cw*‖e.1‖^2*‖y‖^2≤Fin.append 0 (WithLp.ofLp y) ⬝ᵥ(Q*ᵥFin.append 0 (WithLp.ofLp y)) ∧
        Fin.append 0 (WithLp.ofLp y) ⬝ᵥ(Q*ᵥFin.append 0 (WithLp.ofLp y))≤Cw*‖e.1‖^2*‖y‖^2)) ∧
      (∀(r : ℕ→ℝ) (n : ℕ),
    let rr:=fun j=>(sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
    frozenComparisonReference p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (natInnovationSignal r) (n:ℤ)=
      fun i=>polynomialFilter (D*Bc) (natInnovationSignal (fun j=>rr j i)) (n:ℤ)) ∧
      ∀c0 : ℝ,0<c0→∃δbase σ : ℝ,0<δbase ∧ 0<σ ∧ σ<1 ∧
      let δ:=min δbase δcov
      ∀ε ηprob : ℝ,0<ε→0<ηprob→
      ∃Lstar ζentry : ℝ,Kprior≤Lstar ∧ 0<ζentry ∧
      ∀(F : Filtration ℕ mΩ),
      
      ∀(E : Set Ω) (s₀ : Ω→Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ) (H L : Ω→ℝ),
      MeasurableSet[F 0] E→(∀ω∈E,(s₀ ω).1.2.PosDef)→Measurable[F 0] s₀→
      (∀j,Measurable[F 0] (r j))→(∀j ω,|r j ω|≤Y)→
      (∀j,Measurable[F (j+1)] (w j))→(∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)→
      (∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>κ)→
      (∀j,positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)→
      Measurable[F 0] H→Measurable[F 0] L→(∀ω∈E,Kprior≤L ω)→(∀ω∈E,L ω≤H ω)→
      let run:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let e:=fun j ω=>canonicalError p q m k truth (run j ω).1.1 Ac Bc S W hbij
      let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
      let M:=fun j ω=>Γᵀ*(run j ω).1.2*Γ
      let φ:=fun j ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)
      let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
      let V:=fun j ω=>coordinateVector (e j ω) ⬝ᵥ(M j ω*ᵥcoordinateVector (e j ω))
      let hh:=fun j ω=>Paper002.leverage (Paper002.information (A0 ω) (fun i=>φ i ω) j) (φ j ω)
      let eps:=fun j ω=>Paper002.closedResidual p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let eta:=fun j ω=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j-
        Paper002.closedPhi p q (fixedStateRun p q truth (run j ω).1.1 (fun i=>r i ω) (fun i=>w i ω) j) (r j ω))
      let z:=fun j ω=>linearNoiseRun (GramCov.RecordMeasure.sourceNoiseMatrix m Bc W)
        (GramCov.RecordMeasure.sourceNoiseImpulse m Bc W) (fun i (_ : Unit)=>w i ω) j ()
      let drow:=fun j ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j-
        (strongEmbedding m (k+1)*ᵥz j ω+rr j ω)
      let Mstar:=fun ω=>‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2
      let D0:=fun ω=>1+V 0 ω+Mstar ω+Rslow (L ω)+Real.log (H ω/L ω)
      let Entry : Set Ω:={ω | ω∈E ∧ Lstar≤L ω ∧ D0 ω/L ω≤ζentry}
      let zeta:=fun t ω=>actualAnnihilatorRemainderPair p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (fun j=>coordinateVector (e j ω))
        (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
        (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) (natInnovationSignal (fun i=>r i ω)) t
      let mref:=fun t ω=>frozenComparisonReference p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (natInnovationSignal (fun i=>r i ω)) (t:ℤ)
      let CC:=fun t ω=>frozenComparisonNoise p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (coordinateVector (e (t-(p+(q+1)-1)) ω))
      let Prefix:=fun N ω=>(∀j<N,‖e j ω‖≤δ) ∧ (∀j<N,Paper002.closedGain p q (run j ω)≠0) ∧
        (∀j<N,∀x : Vec (m+(k+1)),c0*(x ⬝ᵥ(referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))
      let PrefixBase:=fun N ω=>(∀j<N,‖e j ω‖≤δbase) ∧ (∀j<N,Paper002.closedGain p q (run j ω)≠0) ∧
        (∀j<N,∀x : Vec (m+(k+1)),c0*(x ⬝ᵥ(referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))
      let zetaEnergy:=fun t ω=>(zeta t ω).2^2+∑i,(zeta t ω).1 i^2
      let Bzeta:=prefixErrorBudget PrefixBase zetaEnergy (2*(p+(q+1)))
      let Bmatrix:=matrixComparisonBudget (m+(k+1)+1) (2*(p+(q+1)))
        (sourceFrozenComparisonRow p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (2*δcomp) cjoint
          (fun z ω=>natInnovationSignal (fun i=>r i ω) z) (fun j ω=>WithLp.toLp 2 (coordinateVector (e j ω))) w)
      let EL:=fun ω=>Bmatrix ω/2+Bzeta ω
      (∀ω∈E,∀x,L ω*coordinateSquare x≤x ⬝ᵥ(A0 ω*ᵥx))→
      Measurable EL ∧ (∀ω,0≤EL ω) ∧
      (∀t : ℕ,2*(p+(q+1))≤t→
        Measurable[F (t-(p+(q+1)-1))] (fun ω (i : Fin (m+(k+1))) (j : Fin (p+(q+1)-1))=>CC t ω i j) ∧ Measurable[F 0] (mref t) ∧
        ∀ω : Ω,
        actualFilteredCoordinate p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (fun j=>coordinateVector (e j ω))
          (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
          (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) t=
          mref t ω+CC t ω*ᵥ(fun i : Fin (p+(q+1)-1)=>w (t-(p+(q+1)-1)+i.val) ω)+(zeta t ω).1 ∧
        actualFilteredResidual p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (fun j=>coordinateVector (e j ω))
          (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
          (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) (natInnovationSignal (fun i=>r i ω)) t=
          -(coordinateVector (e (t-(p+(q+1)-1)) ω) ⬝ᵥ(mref t ω+CC t ω*ᵥ(fun i : Fin (p+(q+1)-1)=>w (t-(p+(q+1)-1)+i.val) ω)))+(zeta t ω).2) ∧
      ∃G : Set Ω,MeasurableSet G ∧ MeasurableSet[F 0] Entry ∧
        (∀ᵐω∂μ,ω∈Entry→1-ηprob≤μ[G.indicator (fun _=>(1:ℝ))|F 0] ω) ∧
        (∀ᵐω∂μ,ω∈Entry→μ[({v | ∃N : ℕ,Prefix N v ∧ ε*L v<(∑t∈Finset.Ico (2*(p+(q+1))) N,zetaEnergy t v)}).indicator (fun _=>(1:ℝ))|F 0] ω≤ηprob) ∧
        ∀ᵐω∂μ,ω∈G→ω∈Entry→EL ω≤ε*L ω ∧ (∀N : ℕ,
          (∀j<N,‖e j ω‖≤δ)→(∀j<N,Paper002.closedGain p q (run j ω)≠0)→
          (∀j<N,∀x : Vec (m+(k+1)),c0*(x ⬝ᵥ(referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))→
          ((∀T≤N,V T ω+(∑j∈Finset.range T,(eps j ω)^2)≤2*C*(D0 ω+Real.log (1+(T:ℝ)/H ω)) ∧
            (∑j∈Finset.range T,coordinateSquare (drow j ω))≤Cd*(1+2*C)*(D0 ω+Real.log (1+(T:ℝ)/H ω)) ∧
            (∑j∈Finset.range T,coordinateSquare (eta j ω))≤ε*L ω ∧
            (∑j∈Finset.range (T-1),coordinateSquare (coordinateVector (e (j+1) ω-e j ω)))≤ε ∧
            (∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j ω)*ᵥcoordinateVector (e (j+1) ω-e j ω))*(noiseEnvelope σ w (j+(p+(q+1)-1)) ω)^2)≤ε*L ω) ∧
          (∀j<N,‖(e j ω).1‖^2≤C*(D0 ω+Real.log (1+(j:ℝ)/H ω))/(c0*(L ω+(j:ℝ))) ∧ hh j ω≤ε)) ∧
          (∑t∈Finset.Ico (2*(p+(q+1))) N,zetaEnergy t ω)≤Bzeta ω ∧
          actualJointPrincipalStatement p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (fun j=>coordinateVector (e j ω))
            (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
            (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) (natInnovationSignal (fun i=>r i ω))
            cjoint (Bmatrix ω) (2*(p+(q+1))) N ∧
          (∀x : Vec (m+(k+1)),(cjoint/2)*(∑t∈Finset.Ico (2*(p+(q+1))) N,((x ⬝ᵥmref t ω)^2+x ⬝ᵥ((CC t ω*(CC t ω)ᵀ)*ᵥx)))-EL ω*coordinateSquare x≤
            ∑t∈Finset.Ico (2*(p+(q+1))) N,(x ⬝ᵥactualFilteredCoordinate p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (fun j=>coordinateVector (e j ω))
              (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
              (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) t)^2) ∧
          cg*(∑t∈Finset.Ico (2*(p+(q+1))) N,‖(e (t-(p+(q+1)-1)) ω).1‖^2)-EL ω≤
            ∑t∈Finset.Ico (2*(p+(q+1))) N,(actualFilteredResidual p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (fun j=>coordinateVector (e j ω))
              (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
              (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) (natInnovationSignal (fun i=>r i ω)) t)^2) ∧ ((∀N : ℕ,Prefix N ω)→
          Summable (fun t=>if 2*(p+(q+1))≤t then zetaEnergy t ω else 0) ∧
          (∑'t,if 2*(p+(q+1))≤t then zetaEnergy t ω else 0)≤Bzeta ω)) := by
  intro Ω mΩ μ hμ
  have h := @GramCov.LocalEnergy.source_annihilator_complete Ω mΩ μ hμ
  simpa only [GramCov.LiteratureMatrixStopping.normalized_matrix_lower_bound, forall_true_left, forall_true_iff] using h
end GramCov.LocalEnergy


namespace GramCov.RecordMeasure
open GramCov
open GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState GramCov.AuxiliaryScore MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal ProbabilityTheory Classical Topology
open Paper002.Moment.BurstWindow
universe u
theorem source_global_record_b3_probability_with_record_constant_local : (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q a k : ℕ) (hp : 1≤p) (truth : Vec (p+(q+1)))
    (D Ac Bc : ℝ[X]) (hD : D≠0) (hDdeg : D.natDegree≤k)
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q+1)
    (hsize : (a+1)+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin (a+1)→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) (a+1) Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat (a+1)) (hW : IsUnit W) (Y : ℝ) (hY : 0≤Y)
    (s_init : Paper002.ClosedState p q) (hInit : s_init.1.2.PosDef) (K0 : ℝ)
    (κ s K γ η0 : ℝ) (hκ : 0<κ) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K)
    (hγ : γ<1) (hγs : 1<γ*s/2) (hη0 : 0<η0) ,

    let hbij:=actual_parameter_map_bijective p q (a+1) k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
    let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
    let ES:=strongEmbedding (a+1) (k+1)
    let P:=sourceWhitenedTransferNumerator p (q+1) (a+1) D S W
    let ef : Fin (a+1)⊕Fin (k+1)≃Fin ((a+1)+(k+1)):=finSumFinEquiv
    let originalPrior:=Matrix.reindex ef.symm ef.symm (Γᵀ*s_init.1.2*Γ)
    let Fn:=sourceNoiseMatrix (a+1) Bc W
    let cn:=sourceNoiseImpulse (a+1) Bc W
    ∃cP : Fin (a+1)→ℕ→ℝ,∃Kinv Cb ρ Kprior U l c1 C1 : ℝ,∃Rslow : ℝ→ℝ,
      0≤Kinv ∧ 0≤Cb ∧ 0<ρ ∧ ρ<1 ∧
      (∀i,Summable (fun n=>|cP i n|)) ∧ (∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=(P i:PowerSeries ℝ)) ∧
      1≤Kprior ∧ 0<U ∧ 0<l ∧ 0<c1 ∧ 0<C1 ∧ Measurable Rslow ∧
      (∀x,0≤Rslow x) ∧ Tendsto Rslow atTop atTop ∧ Tendsto (fun x=>Rslow x/x) atTop (nhds 0) ∧
      ∀c0 : ℝ,0<c0→∃δ : ℝ,0<δ ∧
      ∀(Fglobal : Filtration ℕ mΩ)(rglobal wglobal : ℕ→Ω→ℝ),
      (∀j,Measurable[Fglobal 0] (rglobal j))→(∀j ω,|rglobal j ω|≤Y)→
      (∀j,Measurable[Fglobal (j+1)] (wglobal j))→(∀j,μ[wglobal j|Fglobal j]=ᵐ[μ]fun _=>0)→
      (∀j,μ[(fun ω=>(wglobal j ω)^2)|Fglobal j]=ᵐ[μ]fun _=>κ)→
      (∀j,positiveConditionalMoment (Fglobal j) μ (fun ω=>ENNReal.ofReal (|wglobal j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)→
      ∃ξ : ℕ→Ω→Vec (a+1),∃Cξ : Ω→ℝ,(∀ω,0≤Cξ ω) ∧ (∀n ω,‖WithLp.toLp 2 (ξ n ω)‖≤Cξ ω*ρ^n) ∧
      (∀n : ℕ,∀ω,∀i : Fin (a+1),
        (Γᵀ*ᵥPaper002.closedTrajectory p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω) n) (Fin.castAdd (k+1) i)=
        linearNoiseRun Fn cn (fun j (_ : Unit)=>wglobal j ω) n () i+
        preservedResponse (-(k:ℤ)) (polynomialFilter Bc (actualInputSignal p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω))-
          polynomialFilter Ac (actualOutputSignal p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω))) (cP i) (n:ℤ)+ξ n ω i) ∧
      ∀(Nglobal kernelDim : ℕ)(Vk : Matrix (Fin (p+(q+1))) (Fin kernelDim) ℝ),
      let ℱ:=GramCov.shiftedFiltration Fglobal Nglobal
      let s₀:=fun ω=>Paper002.closedRun p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω) Nglobal
      let r:=fun j ω=>rglobal (Nglobal+j) ω
      let w:=fun j ω=>wglobal (Nglobal+j) ω
      let H:=fun ω=>1+‖euclideanOperator (Γᵀ*(s₀ ω).1.2*Γ)‖
      
      ∀(E : Set Ω)(L : Ω→ℝ),MeasurableSet[ℱ 0] E→Measurable[ℱ 0] L→
      (∀ω∈E,Kprior≤L ω)→(∀ω∈E,L ω≤H ω)→
      let run:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let ee:=fun j ω=>canonicalError p q (a+1) k truth (run j ω).1.1 Ac Bc S W hbij
      let e:=fun j ω=>coordinateVector (ee j ω)
      let M0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
      let M:=fun j ω=>Γᵀ*(run j ω).1.2*Γ
      let V:=fun j ω=>e j ω ⬝ᵥ(M j ω*ᵥe j ω)
      let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)
      let BB:=fun j ω=>referenceEnvelope (M0 ω) (ES*ESᵀ) (fun i=>rr i ω) (H ω) j
      let D0:=fun ω=>1+V 0 ω+‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2+Rslow (L ω)+Real.log (H ω/L ω)
      let qsig:=fun ω=>polynomialFilter Bc (actualInputSignal p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω))-
        polynomialFilter Ac (actualOutputSignal p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω))
      let aN:=fun ω=>actualFullExpandedState p q (a+1) k kernelDim truth Ac Bc P cP Fn cn Vk s_init
        (fun j=>rglobal j ω) (fun j=>wglobal j ω) Nglobal
      let Z:=fun ω=>originalPrior.toBlocks₁₂+∑n∈Finset.range Nglobal,Matrix.vecMulVec
        (linearNoiseRun Fn cn (fun j (_ : Unit)=>wglobal j ω) n ()+ξ n ω)
        (fun i : Fin (k+1)=>qsig ω ((n:ℤ)-(i:ℤ)))
      (∀ω∈E,∀x,L ω*coordinateSquare x≤x ⬝ᵥ(M0 ω*ᵥx))→
      (∀ω∈E,(V 0 ω+‖WithLp.toLp 2 (aN ω)‖^2+1+Real.log (1+H ω/L ω))/L ω≤1/(2*(Cb+1)))→
      (∀ω∈E,‖euclideanOperator (Z ω)‖≤K0*L ω)→
      ∃Eβ : Ω→ℝ,Measurable Eβ ∧ (∀ω,0≤Eβ ω) ∧
      ∀ε η : ℝ,0<ε→0<η→∃Lstar ζ : ℝ,Kprior≤Lstar ∧ 0<ζ ∧
      let Entry : Set Ω:={ω|ω∈E ∧ Lstar≤L ω ∧ D0 ω/L ω≤ζ}
      ∃Gbudget : Set Ω,MeasurableSet Gbudget ∧
      (∀ᵐω∂μ,ω∈Entry→1-η≤μ[Gbudget.indicator (fun _=>(1:ℝ))|ℱ 0] ω) ∧
      (∀ᵐω∂μ,ω∈Gbudget→ω∈Entry→Eβ ω≤ε*L ω) ∧
      ∃G : Set Ω,MeasurableSet G ∧ MeasurableSet[ℱ 0] Entry ∧
      (∀ᵐω∂μ,ω∈Entry→1-(η0+η)≤μ[G.indicator (fun _=>(1:ℝ))|ℱ 0] ω) ∧
      ∀ᵐω∂μ,ω∈G→ω∈Entry→Eβ ω≤ε*L ω ∧ ∀N : ℕ,
        (∀j<N,‖WithLp.toLp 2 (e j ω)‖≤δ)→(∀j<N,Paper002.closedGain p q (run j ω)≠0)→
        (∀j<N,∀x,c0*(x ⬝ᵥ(BB j ω*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))→
        (l*Real.log (1+(N:ℝ)/H ω)-Eβ ω≤∑j∈Finset.range N,‖WithLp.toLp 2 (ESᵀ*ᵥe j ω)‖^2 ∧
        (∑j∈Finset.range N,‖WithLp.toLp 2 (ESᵀ*ᵥe j ω)‖^2)≤U*Real.log (1+(N:ℝ)/H ω)+Eβ ω) ∧
        ∀x,c1*(x ⬝ᵥ(BB N ω*ᵥx))≤x ⬝ᵥ(M N ω*ᵥx) ∧ x ⬝ᵥ(M N ω*ᵥx)≤C1*(x ⬝ᵥ(BB N ω*ᵥx))) := by
  intro Ω mΩ μ hμ
  have h := @GramCov.RecordMeasure.source_global_record_b3_probability_with_record_constant Ω mΩ μ hμ
  simpa only [GramCov.LiteratureMatrixStopping.normalized_matrix_lower_bound, forall_true_left, forall_true_iff] using h
end GramCov.RecordMeasure


namespace GramCov.RecordMeasure
open GramCov
open GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState GramCov.AuxiliaryScore MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped BigOperators ENNReal ProbabilityTheory Classical Topology
open Paper002.Moment.BurstWindow
universe u
theorem source_original_nonexit_complete_local : (∀  {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q a k : ℕ) (hp : 1≤p) (truth : Vec (p+(q+1)))
    (D Ac Bc : ℝ[X]) (hD : D≠0) (hDdeg : D.natDegree≤k)
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q+1)
    (hsize : (a+1)+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin (a+1)→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) (a+1) Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat (a+1)) (hW : IsUnit W) (Y : ℝ) (hY : 0≤Y)
    (s_init : Paper002.ClosedState p q) (hInit : s_init.1.2.PosDef) (K0 : ℝ)
    (κ s K γ : ℝ) (hκ : 0<κ) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K)
    (hγ : γ<1) (hγs : 1<γ*s/2) ,

    let hbij:=actual_parameter_map_bijective p q (a+1) k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
    let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
    let ES:=strongEmbedding (a+1) (k+1)
    let P:=sourceWhitenedTransferNumerator p (q+1) (a+1) D S W
    let ef : Fin (a+1)⊕Fin (k+1)≃Fin ((a+1)+(k+1)):=finSumFinEquiv
    let originalPrior:=Matrix.reindex ef.symm ef.symm (Γᵀ*s_init.1.2*Γ)
    let Fn:=sourceNoiseMatrix (a+1) Bc W
    let cn:=sourceNoiseImpulse (a+1) Bc W
    ∃cP : Fin (a+1)→ℕ→ℝ,∃Kinv Cb ρ Kprior U l c1 C1 : ℝ,∃Rslow : ℝ→ℝ,
      0≤Kinv ∧ 0≤Cb ∧ 0<ρ ∧ ρ<1 ∧
      (∀i,Summable (fun n=>|cP i n|)) ∧ (∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=(P i:PowerSeries ℝ)) ∧
      1≤Kprior ∧ 0<U ∧ 0<l ∧ 0<c1 ∧ 0<C1 ∧ Measurable Rslow ∧
      (∀x,0≤Rslow x) ∧ Tendsto Rslow atTop atTop ∧ Tendsto (fun x=>Rslow x/x) atTop (nhds 0) ∧
      ∀δtarget : ℝ,0<δtarget→∃δ : ℝ,0<δ ∧ δ≤δtarget ∧
      ∃Lstar ζ : ℝ,Kprior≤Lstar ∧ 0<ζ ∧
      ∀(Fglobal : Filtration ℕ mΩ)(rglobal wglobal : ℕ→Ω→ℝ),
      (∀j,Measurable[Fglobal 0] (rglobal j))→(∀j ω,|rglobal j ω|≤Y)→
      (∀j,Measurable[Fglobal (j+1)] (wglobal j))→(∀j,μ[wglobal j|Fglobal j]=ᵐ[μ]fun _=>0)→
      (∀j,positiveConditionalMoment (Fglobal j) μ (fun ω=>ENNReal.ofReal ((wglobal j ω)^2))=ᵐ[μ]fun _=>ENNReal.ofReal κ)→
      (∀j,positiveConditionalMoment (Fglobal j) μ (fun ω=>ENNReal.ofReal (|wglobal j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)→
      (∀ᵐω∂μ,∀n,Paper002.closedGain p q (Paper002.closedRun p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω) n)≠0)→
      ∃ξ : ℕ→Ω→Vec (a+1),∃Cξ : Ω→ℝ,(∀ω,0≤Cξ ω) ∧ (∀n ω,‖WithLp.toLp 2 (ξ n ω)‖≤Cξ ω*ρ^n) ∧
      (∀n : ℕ,∀ω,∀i : Fin (a+1),
        (Γᵀ*ᵥPaper002.closedTrajectory p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω) n) (Fin.castAdd (k+1) i)=
        linearNoiseRun Fn cn (fun j (_ : Unit)=>wglobal j ω) n () i+
        preservedResponse (-(k:ℤ)) (polynomialFilter Bc (actualInputSignal p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω))-
          polynomialFilter Ac (actualOutputSignal p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω))) (cP i) (n:ℤ)+ξ n ω i) ∧
      (∀ᵐω∂μ,∀N0 : ℕ,
        let sN:=Paper002.closedRun p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω) N0
        let rN:=fun j=>rglobal (N0+j) ω
        let wN:=fun j=>wglobal (N0+j) ω
        (∀j,‖WithLp.toLp 2 (coordinateVector (canonicalError p q (a+1) k truth
          (Paper002.closedRun p q truth sN rN wN j).1.1 Ac Bc S W hbij))‖<δ)→
        ((fun N=>∑j∈Finset.range N,(Paper002.closedResidual p q truth sN rN wN j)^2)=o[atTop] (fun N=>(N:ℝ))) ∧
        (regressorEnergy (Paper002.closedTrajectory p q truth sN rN wN)=O[atTop] (fun N=>(N:ℝ)))) ∧
      ∀(Nglobal kernelDim : ℕ)(Vk : Matrix (Fin (p+(q+1))) (Fin kernelDim) ℝ),
      let ℱ:=GramCov.shiftedFiltration Fglobal Nglobal
      let s₀:=fun ω=>Paper002.closedRun p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω) Nglobal
      let r:=fun j ω=>rglobal (Nglobal+j) ω
      let w:=fun j ω=>wglobal (Nglobal+j) ω
      let H:=fun ω=>1+‖euclideanOperator (Γᵀ*(s₀ ω).1.2*Γ)‖
      
      ∀(E : Set Ω)(L : Ω→ℝ),MeasurableSet[ℱ 0] E→Measurable[ℱ 0] L→
      (∀ω∈E,Lstar≤L ω)→(∀ω∈E,L ω≤H ω)→
      let run:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let ee:=fun j ω=>canonicalError p q (a+1) k truth (run j ω).1.1 Ac Bc S W hbij
      let e:=fun j ω=>coordinateVector (ee j ω)
      let M0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
      let M:=fun j ω=>Γᵀ*(run j ω).1.2*Γ
      let V:=fun j ω=>e j ω ⬝ᵥ(M j ω*ᵥe j ω)
      let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)
      let BB:=fun j ω=>referenceEnvelope (M0 ω) (ES*ESᵀ) (fun i=>rr i ω) (H ω) j
      let D0:=fun ω=>1+V 0 ω+‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2+Rslow (L ω)+Real.log (H ω/L ω)
      let qsig:=fun ω=>polynomialFilter Bc (actualInputSignal p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω))-
        polynomialFilter Ac (actualOutputSignal p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω))
      let aN:=fun ω=>actualFullExpandedState p q (a+1) k kernelDim truth Ac Bc P cP Fn cn Vk s_init
        (fun j=>rglobal j ω) (fun j=>wglobal j ω) Nglobal
      let Z:=fun ω=>originalPrior.toBlocks₁₂+∑n∈Finset.range Nglobal,Matrix.vecMulVec
        (linearNoiseRun Fn cn (fun j (_ : Unit)=>wglobal j ω) n ()+ξ n ω)
        (fun i : Fin (k+1)=>qsig ω ((n:ℤ)-(i:ℤ)))
      (∀ω∈E,∀x,L ω*coordinateSquare x≤x ⬝ᵥ(M0 ω*ᵥx))→
      (∀ω∈E,(V 0 ω+‖WithLp.toLp 2 (aN ω)‖^2+1+Real.log (1+H ω/L ω))/L ω≤ζ)→
      (∀ω∈E,‖euclideanOperator (Z ω)‖≤K0*L ω)→
      MeasurableSet {ω|∀N : ℕ,‖WithLp.toLp 2 (e N ω)‖<δ} ∧
      (∀ᵐω∂μ,ω∈E→(1/2:ℝ)≤μ[{ω|∀N : ℕ,‖WithLp.toLp 2 (e N ω)‖<δ}.indicator (fun _=>(1:ℝ))|ℱ 0] ω)) := by
  intro Ω mΩ μ hμ
  have h := @GramCov.RecordMeasure.source_original_nonexit_complete GramCov.LiteratureGuo.guo_regularized_bounds Ω mΩ μ hμ
  simpa only [GramCov.LiteratureMatrixStopping.normalized_matrix_lower_bound, forall_true_left, forall_true_iff] using h
end GramCov.RecordMeasure


namespace GramCov.FirCooling
open GramCov
open GramCov.FirCooling
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter Asymptotics Set Paper002 Paper002.Moment
open GramCov.GrowthState Paper002.Moment.FirStoppedScore Paper002.Moment.BurstWindow Paper002.Moment.GuoGlobal
open scoped ProbabilityTheory ENNReal Topology BigOperators Classical
universe u
theorem source_original_fir_cooling_and_budget_local : (
    (∀ {q : ℕ} (b : Vec (q+1))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0)
    (Y s Ks : ℝ) (hY : 0≤Y) (hs : 2<s) (hs3 : s<3) (hKs : 0≤Ks),
∃D : FirFilterData b hB,∃δsmall δ CB MY C Lstar : ℝ,0<δsmall ∧ 0<δ ∧ δ≤D.radius ∧ δsmall<δ ∧ 0<CB ∧ 0≤MY ∧ 0≤C ∧ 1≤Lstar ∧
      ∀{Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
      (s₀ : Ω→Paper002.ClosedState 0 q) (hsm : Measurable[F 0] s₀) (hI : ∀ω,(s₀ ω).1.2.PosDef)
      (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
      (hrb : ∀j ω,|r j ω|≤Y) (κ : ℝ) (hκ : 0<κ)
      (hmean : ∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)
      (hvar : ∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>κ)
      (hhigh : ∀j,positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal Ks)
      (N : ℕ) (L : Ω→ℝ) (hLm : Measurable[F N] L) (E : Set Ω) (hE : MeasurableSet[F N] E)
      (hLarge : ∀ω∈E,Lstar≤L ω)
      (hprior : ∀ω∈E,∀x : Vec (0+(q+1)),L ω*coordinateSquare x≤x ⬝ᵥ
        ((Paper002.closedRun 0 q (Fin.append (fun i : Fin 0=>Fin.elim0 i) b) (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).1.2*ᵥx)),
      let truth:=Fin.append (fun i : Fin 0=>Fin.elim0 i) b
      let run:=fun n ω=>Paper002.closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
      let V:=fun n ω=>sourceEnergy 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
      let T:=fun ω=>q+1+⌈CB*Real.log (Real.exp 1+‖WithLp.toLp 2 (physicalHistory 0 q (run N ω))‖^2)⌉₊
      let BadCool : Set Ω:={ω | (∃n : ℕ,n≤T ω ∧ δsmall≤‖WithLp.toLp 2 ((run (N+n) ω).1.1-truth)‖) ∨ δsmall^2*L ω/16<V (N+T ω) ω}
      let BadFuture : Set Ω:={ω | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal (‖WithLp.toLp 2 ((run (N+(T ω+n)) ω).1.1-truth)‖)}
      let Fail : Set Ω:={ω | ¬(Paper002.regressorEnergy
          (Paper002.closedTrajectory 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))
            =O[Filter.atTop] (fun n=>(n:ℝ)) ∧
        (fun n=>∑j∈Finset.range n,(Paper002.closedResidual 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) j)^2)
          =o[Filter.atTop] (fun n=>(n:ℝ)))}
      Measurable[F N] T ∧ MeasurableSet (BadCool∪BadFuture) ∧
      (∀ᵐω∂μ,ω∈E→μ[(BadCool∪BadFuture).indicator (fun _=>(1:ℝ))|F N] ω≤
        32*(V N ω+κ*(T ω:ℝ))/(δsmall^2*L ω)+C*(L ω)^(-(s-2)/4)) ∧
      (∀ω∉BadCool∪BadFuture,(∀n : ℕ,‖WithLp.toLp 2 ((run (N+n) ω).1.1-truth)‖<δ) ∧
        V (N+T ω) ω≤δsmall^2*L ω/16 ∧
        (∀i : Fin q,|(run (N+T ω) ω).2.2 i|≤MY) ∧
        ‖WithLp.toLp 2 (physicalHistory 0 q (run (N+T ω) ω))‖≤(q:ℝ)*MY) ∧
      (∀ᵐω∂μ,ω∉BadCool∪BadFuture→ω∉Fail) ∧ MeasurableSet Fail ∧
      ∀ᵐω∂μ,ω∈E→μ[Fail.indicator (fun _=>(1:ℝ))|F N] ω≤
        32*(V N ω+κ*(T ω:ℝ))/(δsmall^2*L ω)+C*(L ω)^(-(s-2)/4)) ∧
    (∀ (q : ℕ) (truth : Paper002.Vec (0+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients 0 q truth)).map Complex.ofRealHom).eval z≠0)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → Paper002.ClosedState 0 q) (hs₀ : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ) (hr : ∀ n,Measurable[F 0] (r n)) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hS : ∀ ω,(s₀ ω).1.2.PosDef) (σ ν γ γ₁ : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hγ : 2/ν<γ) (hγγ₁ : γ<γ₁) (hγ₁ : γ₁<1)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ] fun _ => 0)
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐ ω ∂μ,∃ Y : ℝ,∀ n,|r n ω|≤Y)
    (hdefined : ∀ᵐ ω ∂μ,∀ n,Paper002.closedGain 0 q
      (Paper002.closedRun 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)≠0)
    (CB κ δ C s : ℝ) (hCB : 0≤CB) (hκ : 0≤κ) (hδ : 0<δ) (hs : 2<s),
∀ᵐω∂μ,
      let run:=fun N=>Paper002.closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (N+(q+1))
      let L:=fun N=>smallestEigenvalue (show 0<0+(q+1) by omega) (run N).1.2
        (Paper002.closed_information_positive 0 q truth (s₀ ω) (hS ω) (fun j=>r j ω) (fun j=>w j ω) (N+(q+1))).isHermitian
      let V:=fun N=>Paper002.energy (run N).1.2 ((run N).1.1-truth)
      let M:=fun N=>‖WithLp.toLp 2 (GramCov.GrowthState.physicalHistory 0 q (run N))‖
      let l:=atTop ⊓ Filter.principal {n : ℕ | |truth (Fin.natAdd 0 0)|/2≤|Paper002.closedGain 0 q
        (Paper002.closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n)-truth (Fin.natAdd 0 0)| ∧
        (n:ℝ)^γ₁≤(Paper002.closedInput 0 q
          (Paper002.closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n) (r n ω))^2 ∧
        (∑j∈Finset.range (q+1),w (n+j) ω^2)≤4*((q+1:ℕ):ℝ)*σ^2}
      Tendsto (fun n=>32*(V n+κ*((q+1+⌈CB*Real.log (Real.exp 1+(M n)^2)⌉₊:ℕ):ℝ))/(δ^2*L n)+
        C*(L n)^(-(s-2)/4)) l (𝓝 0))) := by
  exact @GramCov.FirCooling.source_original_fir_cooling_and_budget GramCov.LiteratureGuo.guo_regularized_bounds
end GramCov.FirCooling


namespace GramCov.GlobalActual
open GramCov
open GramCov.GlobalActual
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Asymptotics Paper002 Paper002.Moment
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy GramCov.FrozenDerivative GramCov.FrozenTracking GramCov.CanonicalNoise GramCov.GrowthState Paper002.Moment.BurstWindow Paper002.Moment.GuoGlobal
open scoped BigOperators ProbabilityTheory ENNReal Topology
universe u
theorem source_original_transition_probability_local : (∀ 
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
    ,
 ∃Mlyap δlyap Clyap κlyap : ℝ,1≤Mlyap ∧ 0<δlyap ∧ 0<Clyap ∧ 0<κlyap ∧ κlyap<1 ∧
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
      (3/4:ℝ)≤μ[(Target n).indicator (fun _=>(1:ℝ))|F (n+(p+(q+1)))] ω) := by
  exact @GramCov.GlobalActual.source_original_transition_probability GramCov.LiteratureGuo.guo_regularized_bounds
end GramCov.GlobalActual
