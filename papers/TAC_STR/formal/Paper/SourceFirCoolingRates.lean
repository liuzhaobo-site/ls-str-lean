import Paper.SourceFirCoolingNonexit
import Paper.SourceFirPostRates
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open GramCov.GrowthState Paper002.Moment.FirStoppedScore
open scoped BigOperators ENNReal ProbabilityTheory Classical
namespace GramCov.FirCooling
universe u

theorem source_fir_cooling_and_accepted_rates (guo : GuoRegularizedFixedPrior.{u}) {q : ℕ} (b : Vec (q+1))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0)
    (D : FirFilterData b hB) (Y s Ks : ℝ) (hY : 0≤Y) (hs : 2<s) (hs3 : s<3) (hKs : 0≤Ks) :
    ∃δsmall δ CB MY C Lstar : ℝ,0<δsmall ∧ 0<δ ∧ δ≤D.radius ∧ δsmall<δ ∧ 0<CB ∧ 0≤MY ∧ 0≤C ∧ 1≤Lstar ∧
      ∀{Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
      (s₀ : Ω→Paper002.ClosedState 0 q) (hsm : Measurable[F 0] s₀) (hI : ∀ω,(s₀ ω).1.2.PosDef)
      (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
      (hrb : ∀j ω,|r j ω|≤Y) (κ : ℝ) (hκ : 0<κ)
      (hmean : ∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)
      (hvar : ∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>κ)
      (hhigh : ∀j,positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal Ks)
      (L : Ω→ℝ) (hLm : Measurable[F 0] L) (E : Set Ω) (hE : MeasurableSet[F 0] E)
      (hLarge : ∀ω∈E,Lstar≤L ω)
      (hprior : ∀ω∈E,∀x : Vec (0+(q+1)),L ω*coordinateSquare x≤x ⬝ᵥ((s₀ ω).1.2*ᵥx)),
      let truth:=Fin.append (fun i : Fin 0=>Fin.elim0 i) b
      let run:=fun n ω=>Paper002.closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
      let V:=fun n ω=>sourceEnergy 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
      let T:=fun ω=>q+1+⌈CB*Real.log (Real.exp 1+‖WithLp.toLp 2 (physicalHistory 0 q (s₀ ω))‖^2)⌉₊
      let BadCool : Set Ω:={ω | (∃n : ℕ,n≤T ω ∧ δsmall≤‖WithLp.toLp 2 ((run n ω).1.1-truth)‖) ∨ δsmall^2*L ω/16<V (T ω) ω}
      let BadFuture : Set Ω:={ω | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal (‖WithLp.toLp 2 ((run (T ω+n) ω).1.1-truth)‖)}
      let φ:=fun ω=>Paper002.closedTrajectory 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω)
      let ε:=fun ω=>Paper002.closedResidual 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω)
      Measurable[F 0] T ∧ MeasurableSet (BadCool∪BadFuture) ∧
      (∀ᵐω∂μ,ω∈E→μ[(BadCool∪BadFuture).indicator (fun _=>(1:ℝ))|F 0] ω≤
        32*(V 0 ω+κ*(T ω:ℝ))/(δsmall^2*L ω)+C*(L ω)^(-(s-2)/4)) ∧
      (∀ω∉BadCool∪BadFuture,(∀n : ℕ,‖WithLp.toLp 2 ((run n ω).1.1-truth)‖<δ) ∧
        V (T ω) ω≤δsmall^2*L ω/16 ∧
        (∀i : Fin q,|(run (T ω) ω).2.2 i|≤MY) ∧
        ‖WithLp.toLp 2 (physicalHistory 0 q (run (T ω) ω))‖≤(q:ℝ)*MY) ∧
      ∀ᵐω∂μ,ω∉BadCool∪BadFuture→
        regressorEnergy (φ ω)=O[Filter.atTop] (fun n=>(n:ℝ)) ∧
        (∃K : ℝ,∀n,leverage (run n ω).1.2 (φ ω n)≤K) ∧
        (fun n=>∑j∈Finset.range n,(ε ω j)^2)=O[Filter.atTop] (fun n : ℕ=>Real.log n) := by
  obtain ⟨δsmall,δ,CB,MY,C,Lstar,hsml,hδ,hδD,hsd,hCB,hMY,hC,hLstar,hApply⟩:=
    source_fir_cooling_then_nonexit.{u} b hB D Y s Ks hY hs hs3 hKs
  refine ⟨δsmall,δ,CB,MY,C,Lstar,hsml,hδ,hδD,hsd,hCB,hMY,hC,hLstar,?_⟩
  intro Ω mΩ μ inst F s₀ hsm hI r w hr hw hrb κ hκ hmean hvar hhigh L hLm E hE hLarge hprior
  dsimp only
  have hApp:=hApply μ F s₀ hsm hI r w hr hw hrb κ hκ hmean hvar hhigh L hLm E hE hLarge hprior
  dsimp only at hApp
  refine ⟨hApp.1,hApp.2.1,hApp.2.2.1,hApp.2.2.2,?_⟩
  have hRates:=source_fir_nonexit_arbitrary_initial_history guo b hB D δ Y s Ks κ hδD hY hs hκ
    μ F s₀ hsm r w hr hw hI hrb hmean hvar hhigh
  dsimp only at hRates
  filter_upwards [hRates] with ω hp hg
  apply hp
  intro n
  have hn:=(hApp.2.2.2 ω hg).1 n
  rw [fir_physical_error_norm] at hn
  exact hn.le
end GramCov.FirCooling
