import Paper.SourceOriginalPreburstSmall
import Paper.SourcePathwiseKnownCross
set_option autoImplicit false
set_option maxHeartbeats 10000000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Asymptotics Paper002 Paper002.Moment
open scoped BigOperators Topology ProbabilityTheory ENNReal
namespace GramCov.RecordMeasure
open GramCov.SourceWeak Paper002.Moment.BurstWindow
universe u

theorem source_original_scale_preburst_cross_small
    (guo : Paper002.Moment.GuoGlobal.GuoRegularizedLSBounds.{u})
    (p q k m scaleOrder : ℕ) (truth : Paper002.Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hD : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z D≠0) (hdk : D.natDegree≤k) (hAc : Ac.coeff 0=0)
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (F : GramCov.RLS.Mat m) (cn : Paper002.Vec m)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (hc : ∀i,Summable (fun j=>|((F^j)*ᵥcn) i|))
    (Z : Matrix (Fin m) (Fin (k+1)) ℝ) (s₀ : Paper002.ClosedState p q) (hI : s₀.1.2.PosDef)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (fil : Filtration ℕ mΩ) (r w : ℕ→Ω→ℝ) (σ ν γ γ₁ η : ℝ)
    (hσ : 0<σ^2) (hν : 2<ν) (hγ : 2/ν<γ) (hγ1 : γ<1)
    (hγ₁ : (1+γ)/2<γ₁) (hη : 0<η)
    (hr : ∀j,Measurable[fil 0] (r j)) (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (hw : ∀j,Measurable[fil (j+1)] (w j)) (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,positiveConditionalMoment (fil j) μ (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,positiveConditionalMoment (fil j) μ
      (fun x=>ENNReal.ofReal (|w j x|^ν)) ω≤ENNReal.ofReal K)
    (hdefined : ∀ᵐω∂μ,∀n,Paper002.closedGain p q
      (Paper002.closedRun p q truth s₀ (fun j=>r j ω) (fun j=>w j ω) n)≠0)
    (ξ : ℕ→Ω→Fin m→ℝ) (Cξ : Ω→ℝ) (ρ : ℝ) (hρ : 0≤ρ) (hρ1 : ρ<1)
    (hCξ : ∀ω,0≤Cξ ω) (hξ : ∀n ω,‖WithLp.toLp 2 (ξ n ω)‖≤Cξ ω*ρ^n) :
    ∀ᵐω∂μ,
      let qsig:=polynomialFilter Bc (actualInputSignal p q truth s₀ (fun j=>r j ω) (fun j=>w j ω))-
        polynomialFilter Ac (actualOutputSignal p q truth s₀ (fun j=>r j ω) (fun j=>w j ω))
      let l:=atTop ⊓ Filter.principal {N : ℕ|η≤|Paper002.closedGain p q
        (Paper002.closedRun p q truth s₀ (fun j=>r j ω) (fun j=>w j ω) N)-truth (Fin.natAdd p 0)|}
      ∀ε : ℝ,0<ε→∀ᶠN : ℕ in l,∀U : ℝ,(N:ℝ)^γ₁≤U→
        ‖GramCov.euclideanOperator (Z+∑t∈Finset.range N,Matrix.vecMulVec
          (GramCov.linearNoiseRun F cn (fun j (_ : Unit)=>w j ω) t ()+ξ t ω)
          (fun i : Fin (k+1)=>qsig ((t:ℤ)-(i:ℤ))))‖^2≤
        ε*(U/(Real.log (Real.exp 1+(N:ℝ)))^scaleOrder)^2 := by
  have hγ0 : 0≤γ:=(div_nonneg (by norm_num) (by linarith : 0≤ν)).trans hγ.le
  have hγ₁0 : 0<γ₁:=by linarith
  let a:=(γ₁-1/2)/2
  have ha : 0<a:=by dsimp [a];linarith
  obtain ⟨cD,hcD,hinv,happly⟩:=source_actual_preburst_cross_rate p q k truth D Ac Bc hmodelA hmodelB hD hdk
  have hi (n : ℕ):=GenuineNoise.genuine_variance_integrable μ fil (w n)
    ((hw n).mono (fil.le (n+1)) le_rfl) n σ (hvar n)
  have hv (n : ℕ) : μ[(fun ω=>w n ω*w n ω)|fil n]=ᵐ[μ]fun _=>σ^2:=by
    have hh:=positive_constant_to_condExp (fil n) μ (fil.le n) (fun ω=>w n ω^2)
      (((hw n).mono (fil.le (n+1)) le_rfl).pow_const 2) (hi n).2
      (ae_of_all μ (fun _=>sq_nonneg _)) (σ^2) (sq_nonneg _) (hvar n)
    simpa only [pow_two] using hh
  have hknown:=source_pathwise_known_cross_square_rate μ fil p q k m truth s₀ D Ac Bc hAc cD hcD hdk
    F cn hF r w (σ^2) a (sq_nonneg _) ha hr hw
    (fun n=>(memLp_two_iff_integrable_sq (((hw n).mono (fil.le (n+1)) le_rfl).aestronglyMeasurable)).mpr (hi n).2) hmean hv href
  have hnoise:=GenuineNoise.genuine_noise_square_strong_law μ fil w hw σ ν hσ hν hvar hhigh
  have hexception:=EndpointFinal.original_exception guo p q truth hB μ fil (fun _=>s₀) measurable_const r w hr hw
    (fun _=>hI) σ ν γ η hσ hν hγ hγ1 hη hmean hvar hhigh
    href hdefined
  filter_upwards [hknown,hnoise,hexception,hdefined,href] with ω hk hn he hd hRef
  obtain ⟨Y,hY⟩:=hRef
  dsimp only
  let l : Filter ℕ:=atTop ⊓ Filter.principal {N : ℕ|η≤|Paper002.closedGain p q
    (Paper002.closedRun p q truth s₀ (fun j=>r j ω) (fun j=>w j ω) N)-truth (Fin.natAdd p 0)|}
  obtain ⟨Kr,hKr,hres⟩:=he.2.1.exists_nonneg
  have hres' : ∀ᶠN : ℕ in l,(∑t∈Finset.range N,(Paper002.closedResidual p q truth s₀ (fun j=>r j ω) (fun j=>w j ω) t)^2)≤Kr*(N:ℝ)^γ:=by
    simpa only [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _=>sq_nonneg _)),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hres.bound
  obtain ⟨K,hK,hbound⟩:=happly m Z F cn hc (fun n=>ξ n ω) (Cξ ω) ρ (hCξ ω) hρ hρ1 (fun n=>hξ n ω)
    s₀ (fun j=>r j ω) (fun j=>w j ω) Y γ a l inf_le_left hd (fun n=>hY n) hγ0
    (normalized_prefix_limit_upper _ _ hn) ⟨Kr,hKr,hres'⟩ ⟨((2:ℝ)^(1/2+a))^2,sq_nonneg _,hk⟩
  intro ε hε
  have hs:=uniform_preburst_cross_square_small scaleOrder a γ γ₁ K hγ₁0 (by dsimp [a];linarith) (by linarith) hK ε hε
  filter_upwards [hbound,hs.filter_mono (show l≤atTop from inf_le_left)] with N hb hs U hU
  exact hs U _ hU hb

end GramCov.RecordMeasure
