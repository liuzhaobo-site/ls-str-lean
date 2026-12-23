import Paper.SourceBurstReadyData
import Paper.SourceTolerantConfidenceStage
set_option autoImplicit false
set_option maxHeartbeats 10000000
namespace GramCov.GlobalActual
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Asymptotics Paper002 Paper002.Moment
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy GramCov.FrozenDerivative GramCov.FrozenTracking Paper002.Moment.BurstWindow Paper002.Moment.GuoGlobal
open scoped BigOperators ProbabilityTheory ENNReal Topology
universe u
-- main.tex298–317,350–366. Actual original Guo burst data supplies the countable cells and their known 17/24 first stage.
theorem source_actual_countable_first_stage (guo : GuoRegularizedLSBounds.{u})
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
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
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
    (ξ : ℕ→Ω→Vec (a+1)) (Cξ : Ω→ℝ) (ρ : ℝ) (hρ : 0≤ρ) (hρ1 : ρ<1)
    (hCξ : ∀ω,0≤Cξ ω) (hξ : ∀n ω,‖WithLp.toLp 2 (ξ n ω)‖≤Cξ ω*ρ^n)
    (Zprior : Matrix (Fin (a+1)) (Fin (k+1)) ℝ)
    (hξm : ∀n,Measurable[Paper002.fullReferenceFiltration r w hr hw n] (ξ n))
    (hCξm : Measurable[Paper002.fullReferenceFiltration r w hr hw 0] Cξ)
    (s : ℝ) (hs : 0≤s) (hsν : s≤ν)
    (tol : (ℕ×ℕ)→ℕ→ℝ) (htol : ∀i j,0<tol i j) :
    let Tfilter:=sourceWhitenedTransferNumerator p (q+1) (a+1) D S W
    let b:=Polynomial.toFn (a+1) Bc
    let Fz:=GramCov.CanonicalNoise.conjugateState (-W) (GramCov.CanonicalNoise.companionMatrix b)
    let cz:=(-W)*ᵥGramCov.CanonicalNoise.inputImpulse b
    let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
    let e : Fin ((a+1)+(k+1))≃Fin (p+(q+1)):=finCongr (by omega)
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let P:=Matrix.reindex e.symm e.symm (rangeProjection (actualImpulseGram p q truth Γs (p+(q+1)))
      (actual_impulse_gram_positive p q truth Γs (p+(q+1))))
    let RawG:=fun n : ℕ=>{ω | (∑j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2}
    let F:=Paper002.fullReferenceFiltration r w hr hw
    let Data:=sourceBurstData p q (a+1) k truth P Γ Ac Bc Tfilter cP Fz cz s₀ r w ξ Cξ ρ γ Zprior
    let N1:=fun n=>n+(p+(q+1))
    let B : ((ℕ×ℕ)×(ℕ×ℕ))→Set Ω:=fun i=>{ω | ∀n,i.2.2≤n→
      ω∈sourceBurstEligible p q truth s₀ r w γ₁ n→ω∈RawG n→
        Data (1/((i.2.1:ℝ)+1)) ((i.2.1:ℝ)+1) (tol i.1 i.2.1) n ω}
    let D:=fun i=>Paper002.jointLocalization μ F r w s i.1∩B i
    let A:=fun i n=>if i.2.2≤n then
      sourceBurstEligible p q truth s₀ r w γ₁ n∩
        ({ω | ∀j,|r j ω|≤(i.1.1:ℝ)}∩{ω | (23/24:ℝ)≤(μ[(D i).indicator (fun _=>(1:ℝ))|F n]) ω}) else ∅
    let GG:=fun i n=>RawG n∩(sourceBurstEligible p q truth s₀ r w γ₁ n∩
      ({ω | Data (1/((i.2.1:ℝ)+1)) ((i.2.1:ℝ)+1) (tol i.1 i.2.1) n ω}∩
      (sourceMomentPrefixKeep μ F w s i.1.2 (N1 n)∩{ω | ∀j,|r j ω|≤(i.1.1:ℝ)})))
    (∀i,MeasurableSet[⨆n,F n] (D i)) ∧
      (∀i,∀ω∈D i,ω∈Paper002.jointLocalization μ F r w s i.1) ∧
      (∀ᵐω∂μ,∃i,ω∈D i) ∧
      (∀i n,MeasurableSet[F n] (A i n)) ∧ (∀i n,MeasurableSet[F (N1 n)] (GG i n)) ∧
      (∀i n,∀ᵐω∂μ,ω∈A i n→(17/24:ℝ)≤(μ[(GG i n).indicator (fun _=>(1:ℝ))|F n]) ω) ∧
      (∀i,∀ᵐω∂μ,ω∈D i→∀ᶠn in atTop,
        ω∈sourceBurstEligible p q truth s₀ r w γ₁ n→ω∈A i n) := by
  classical
  dsimp only
  let F:=Paper002.fullReferenceFiltration r w hr hw
  let Tfilter:=sourceWhitenedTransferNumerator p (q+1) (a+1) D S W
  let b:=Polynomial.toFn (a+1) Bc
  let Fz:=GramCov.CanonicalNoise.conjugateState (-W) (GramCov.CanonicalNoise.companionMatrix b)
  let cz:=(-W)*ᵥGramCov.CanonicalNoise.inputImpulse b
  let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
  let e : Fin ((a+1)+(k+1))≃Fin (p+(q+1)):=finCongr (by omega)
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let P:=Matrix.reindex e.symm e.symm (rangeProjection (actualImpulseGram p q truth Γs (p+(q+1)))
    (actual_impulse_gram_positive p q truth Γs (p+(q+1))))
  let RawG:=fun n : ℕ=>{ω | (∑j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2}
  let Data:=sourceBurstData p q (a+1) k truth P Γ Ac Bc Tfilter cP Fz cz s₀ r w ξ Cξ ρ γ Zprior
  have hrF (j : ℕ):=Paper002.full_reference_measurable r w hr hw j 0
  have hwF (j : ℕ):=Paper002.full_reference_innovation_measurable r w hr hw j
  have hrdy:=source_actual_burst_ready_data guo p q truth hp a k Ac Bc D hfactorA hdk hfactor hcop hAc hBc
    hAdegr hBdegr htight hsize S hRightInv W hW hB cP hcPlaw μ F s₀ r w hrF hwF hI σ ν γ γ₁ hσ hν hγ hγ1 hγγ₁ hγ₁
    hmean hvar hhigh href hdefined ξ Cξ ρ hρ hρ1 hCξ hξ Zprior
  have hprobG (n : ℕ) : (fun _=>(3/4:ℝ))≤ᵐ[μ]μ[(RawG n).indicator (fun _=>(1:ℝ))|F n]:=
    hrdy.2.mono (fun ω hh=>hh.1 n)
  exact source_tolerant_confidence_first_stage μ p q truth s₀ r w hr hw s ν γ₁ hs hsν href hhigh
    (fun n=>n+(p+(q+1))) (fun n=>Nat.le_add_right n _) RawG hrdy.1 Data
    (fun c C ε n=>source_burst_data_adapted F p q (a+1) k truth P Γ Ac Bc hAc Tfilter cP Fz cz s₀ r w hrF hwF
      ξ hξm Cξ hCξm ρ γ Zprior c C ε n)
    (fun ω n ε c C d DD _ hdc hCD=>source_burst_data_monotone p q (a+1) k truth P Γ Ac Bc Tfilter cP Fz cz
      s₀ r w ξ Cξ ρ γ Zprior n ω c C d DD ε hdc hCD)
    (hrdy.2.mono (fun ω hh=>hh.2)) hprobG tol htol

end GramCov.GlobalActual
