import Paper.SourceOriginalFirCoolingComplete
import Paper.SourceOriginalFirBudget
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter Asymptotics Set Paper002 Paper002.Moment
open GramCov.GrowthState Paper002.Moment.FirStoppedScore Paper002.Moment.BurstWindow Paper002.Moment.GuoGlobal
open scoped ProbabilityTheory ENNReal Topology BigOperators Classical
namespace GramCov.FirCooling
universe u
-- main.tex:355-363. One complete statement retains cooling/restart probability and the actual original-burst limit; the p>=1 tower sentence is outside this FIR claim.
theorem source_original_fir_cooling_and_budget
    (guo : Paper002.Moment.GuoGlobal.GuoRegularizedLSBounds.{u}) :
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
        C*(L n)^(-(s-2)/4)) l (𝓝 0)) := by
  exact ⟨source_original_fir_cooling_complete guo,source_original_fir_cooling_budget_limit guo⟩
end GramCov.FirCooling
