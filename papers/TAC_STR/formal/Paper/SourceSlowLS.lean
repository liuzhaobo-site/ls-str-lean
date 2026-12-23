import Paper.SourceUniformLS
import Paper.SlowBudget

set_option autoImplicit false
set_option maxHeartbeats 5000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking GramCov.GrowthState
open scoped BigOperators ENNReal ProbabilityTheory Topology MatrixOrder
namespace GramCov.LocalEnergy

theorem source_coordinate_weighted_slow_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q m k : ℕ) (truth : Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Y v s K : ℝ) (hv : 0<v) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    ∃Kprior δ C : ℝ,∃Rslow : ℝ→ℝ,1≤Kprior ∧ 0<δ ∧ 0≤C ∧ Measurable Rslow ∧
      (∀x,0≤Rslow x) ∧ Tendsto Rslow atTop atTop ∧ Tendsto (fun x=>Rslow x/x) atTop (𝓝 0) ∧
      ∀ηprob : ℝ,0<ηprob→∃Lstar : ℝ,
      ∀(F : Filtration ℕ mΩ) (s₀ : Ω→Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ),
      (∀ω,(s₀ ω).1.2.PosDef)→Measurable[F 0] s₀→
      (∀j,Measurable[F 0] (r j))→(∀j ω,|r j ω|≤Y)→
      (∀j,Measurable[F (j+1)] (w j))→(∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)→
      (∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>v)→
      (∀j,positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)→
      (∀ᵐω∂μ,∀j,Paper002.closedGain p q (Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j)≠0)→
      let run:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let e:=fun j ω=>canonicalError p q m k truth (run j ω).1.1 Ac Bc S W hbij
      let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
      let φ:=fun j ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let hh:=fun j ω=>Paper002.leverage (Paper002.information (A0 ω) (fun i=>φ i ω) j) (φ j ω)
      let ε:=fun j ω=>Paper002.closedResidual p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let V:=fun j ω=>coordinateVector (e j ω) ⬝ᵥ((Γᵀ*(run j ω).1.2*Γ)*ᵥcoordinateVector (e j ω))
      ∃G : Set Ω,MeasurableSet G ∧ ((fun _=>1-ηprob)≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|F 0]) ∧
        ∀ω∈G,∀(L H : ℝ) (N : ℕ),Kprior≤L→Lstar≤L→L≤H→
          (∀x : Vec (m+(k+1)),L*coordinateSquare x≤x ⬝ᵥ(A0 ω*ᵥx))→
          (∀j<N,Paper002.closedGain p q (run j ω)≠0)→(∀j<N,‖e j ω‖≤δ)→
          V N ω+(∑j∈Finset.range N,(ε j ω)^2/(1+hh j ω))≤
            C*(1+V 0 ω+‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2+Rslow L+
              Real.log (H/L)+Real.log (1+(N:ℝ)/H)) := by
  classical
  dsimp only
  obtain ⟨Kprior,δ,C,hKprior,hδ,hC,hUniform⟩:=source_coordinate_weighted_uniform_probability μ p q m k truth Ac Bc S W hbij hB Y v s K hv hs hs4 hK
  have hpositive (n : ℕ) : 0<1/(n+1:ℝ):=by positivity
  choose R hR hApply using (fun n : ℕ=>hUniform (1/(n+1:ℝ)) (hpositive n))
  refine ⟨Kprior,δ,C,slowBudget R,hKprior,hδ,hC,slow_budget_measurable R,slow_budget_nonnegative R,
    slow_budget_tendsto_atTop R,slow_budget_ratio_zero R,?_⟩
  intro ηprob hη
  obtain ⟨n,hn⟩:=exists_nat_one_div_lt hη
  obtain ⟨Lstar,hLstar⟩:=eventually_atTop.mp (slow_budget_eventually_dominates R n)
  refine ⟨Lstar,?_⟩
  intro F s₀ r w hI hs₀ hr hrb hw hmean hvar hhigh hdefined
  obtain ⟨G,hG,hp,hbound⟩:=hApply n F s₀ r w hI hs₀ hr hrb hw hmean hvar hhigh hdefined
  refine ⟨G,hG,?_,?_⟩
  · filter_upwards [hp] with ω hpω
    linarith only [hn,hpω]
  · intro ω hω L H N hLK hlarge hLH hprior hgain hsmall
    have hh:=hbound ω hω L H N hLK hLH hprior hgain hsmall
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hLstar L hlarge]) hC)

end GramCov.LocalEnergy
