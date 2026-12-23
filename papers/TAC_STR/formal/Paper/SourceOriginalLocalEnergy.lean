import Paper.SourceLocalSingleBudget
import Paper.SourceEntryBudget
import Paper.SourceNoiseBoundary

set_option autoImplicit false
set_option maxHeartbeats 8000000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking GramCov.GrowthState Paper002.Moment.BurstWindow
open scoped BigOperators ENNReal ProbabilityTheory
namespace GramCov.LocalEnergy

theorem source_local_dimension_cases (p q m k : ℕ) (Ac Bc : ℝ[X])
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q+1)
    (hsize : m+k+1=p+(q+1)) : m=0 ∨ 1≤p := by
  by_cases hp : p=0
  · left
    have hAz : Ac=0:=hA.elim id (fun hn=>by
      have hd : Ac.natDegree≤0:=by omega
      have he:=Polynomial.eq_C_of_natDegree_le_zero hd
      simpa only [hAc,Polynomial.C_0] using he)
    have hunit : IsUnit Bc:=isCoprime_zero_left.mp (by simpa only [hAz] using hcop)
    have hdeg:=Polynomial.natDegree_eq_zero_of_isUnit hunit
    have ht:=htight.resolve_left (fun h=>h.1 hAz)
    omega
  · right;omega

theorem source_original_local_energy_single_budget {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q+1)
    (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) (Y : ℝ) (hY : 0≤Y) (κ s K γ : ℝ)
    (hκ : 0<κ) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hγ : γ<1) (hγs : 1<γ*s/2)
     :
    let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    ∃Kprior C Cd : ℝ,∃Rslow : ℝ→ℝ,1≤Kprior ∧ 0≤C ∧ 0≤Cd ∧ Measurable Rslow ∧
      (∀x,0≤Rslow x) ∧ Filter.Tendsto Rslow Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun x=>Rslow x/x) Filter.atTop (nhds 0) ∧
      ∀c : ℝ,0<c→∃δ σ : ℝ,0<δ ∧ 0<σ ∧ σ<1 ∧
        ∀ε ηprob : ℝ,0<ε→0<ηprob→∃Lstar ζentry : ℝ,Kprior≤Lstar ∧ 0<ζentry ∧
      ∀(F : Filtration ℕ mΩ) (s₀ : Ω→Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ) (H L : Ω→ℝ),
      (∀ω,(s₀ ω).1.2.PosDef)→Measurable[F 0] s₀→
      (∀j,Measurable[F 0] (r j))→(∀j ω,|r j ω|≤Y)→
      (∀j,Measurable[F (j+1)] (w j))→(∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)→
      (∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>κ)→
      (∀j,positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)→
      (∀ᵐω∂μ,∀j,Paper002.closedGain p q (Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j)≠0)→
      Measurable[F 0] H→Measurable[F 0] L→(∀ω,Kprior≤L ω)→(∀ω,L ω≤H ω)→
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
      let Entry : Set Ω:={ω | Lstar≤L ω ∧ D0 ω/L ω≤ζentry}
      (∀ω x,L ω*coordinateSquare x≤x ⬝ᵥ(A0 ω*ᵥx))→∀b : ℕ,
      ∃G : Set Ω,MeasurableSet G ∧ MeasurableSet[F 0] Entry ∧
        (∀ᵐω∂μ,ω∈Entry→1-ηprob≤μ[G.indicator (fun _=>(1:ℝ))|F 0] ω) ∧
        ∀ᵐω∂μ,ω∈G→ω∈Entry→∀N : ℕ,
          (∀j<N,‖e j ω‖≤δ)→(∀j<N,Paper002.closedGain p q (run j ω)≠0)→
          (∀j<N,∀x : Vec (m+(k+1)),c*(x ⬝ᵥ(referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))→
          (∀T≤N,V T ω+(∑j∈Finset.range T,(eps j ω)^2)≤2*C*(D0 ω+Real.log (1+(T:ℝ)/H ω)) ∧
            (∑j∈Finset.range T,coordinateSquare (drow j ω))≤Cd*(1+2*C)*(D0 ω+Real.log (1+(T:ℝ)/H ω)) ∧
            (∑j∈Finset.range T,coordinateSquare (eta j ω))≤ε*L ω ∧
            (∑j∈Finset.range (T-1),coordinateSquare (coordinateVector (e (j+1) ω-e j ω)))≤ε ∧
            (∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j ω)*ᵥcoordinateVector (e (j+1) ω-e j ω))*(noiseEnvelope σ w (j+b) ω)^2)≤ε*L ω) ∧
          (∀j<N,‖(e j ω).1‖^2≤C*(D0 ω+Real.log (1+(j:ℝ)/H ω))/(c*(L ω+(j:ℝ))) ∧ hh j ω≤ε) := by
  classical
  have hBfn : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0:=by
    intro z hz
    have hh:=hmin z hz
    rw [←hmodelB,input_polynomial_ofFn] at hh
    exact hh
  have hb : truth (Fin.natAdd p 0)≠0:=by
    have hz:=hBfn 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero,trueInputCoefficients] using hz
  have hminaeval : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z (D*Bc)≠0:=by
    intro z hz
    simpa only [Polynomial.aeval_def,Polynomial.eval_map] using hmin z hz
  have hp:=source_local_dimension_cases p q m k Ac Bc hcop hAc hA htight hsize
  have hbridge (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (n : ℕ):=
    GramCov.RecordMeasure.source_actual_deviation_noise_bridge p q m k truth D Ac Bc (D*Bc) hp
      hmodelA hmodelB rfl hminaeval hb hAc hA hB hsize S hS W hW s₀ r w n
  have hwhole:=source_local_energy_single_budget_probability μ p q m k truth D Ac Bc
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW Y hY κ s K γ hκ hs hs4 hK hγ hγs
  dsimp only at hbridge hwhole ⊢
  simp_rw [hbridge] at hwhole
  exact hwhole

end GramCov.LocalEnergy
