import Paper.SourceCoolingProbability
import Paper.SourceFirOriginalHorizon
set_option autoImplicit false
set_option maxHeartbeats 8000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open scoped BigOperators ENNReal ProbabilityTheory
namespace GramCov.FirCooling

theorem source_fir_cooling_high_probability {q : ℕ} (truth : Vec (0+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (fun i=>truth (Fin.natAdd 0 i))).map Complex.ofRealHom).eval z≠0)
    (Y : ℝ) (hY : 0≤Y) :
    ∃δ CB MY : ℝ,0<δ ∧ 0<CB ∧ 0≤MY ∧
      ∀{Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
      (s₀ : Ω→Paper002.ClosedState 0 q) (hs : Measurable[F 0] s₀) (hI : ∀ω,(s₀ ω).1.2.PosDef)
      (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hrb : ∀j ω,|r j ω|≤Y)
      (hw : ∀j,Measurable[F (j+1)] (w j)) (κ : ℝ) (hκ : 0<κ)
      (hvar : ∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>κ)
      (L : Ω→ℝ) (hLm : Measurable[F 0] L) (E : Set Ω) (hE : MeasurableSet[F 0] E)
      (hL : ∀ω∈E,1≤L ω)
      (hprior : ∀ω∈E,∀x : Vec (0+(q+1)),L ω*coordinateSquare x≤x ⬝ᵥ((s₀ ω).1.2*ᵥx)),
      let T:=fun ω=>q+1+⌈CB*Real.log (Real.exp 1+‖WithLp.toLp 2 (GramCov.GrowthState.physicalHistory 0 q (s₀ ω))‖^2)⌉₊
      let run:=fun n ω=>Paper002.closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
      let V:=fun n ω=>sourceEnergy 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
      Measurable[F 0] T ∧
      (∀(τ : Ω→ℕ),Measurable τ→positiveConditionalMoment (F 0) μ
        (fun ω=>ENNReal.ofReal (V (min (T ω) (τ ω)) ω))≤ᵐ[μ]fun ω=>ENNReal.ofReal (V 0 ω+κ*(T ω:ℝ))) ∧
      ∃G : Set Ω,MeasurableSet G ∧
      (∀ᵐω∂μ,ω∈E→1-16*(V 0 ω+κ*(T ω:ℝ))/(δ^2*L ω)≤μ[G.indicator (fun _=>(1:ℝ))|F 0] ω) ∧
      ∀ω∈G,(∀n≤T ω,‖WithLp.toLp 2 ((run n ω).1.1-truth)‖<δ) ∧
        V (T ω) ω≤δ^2*L ω/16 ∧
        (∀i : Fin q,|(run (T ω) ω).2.2 i|≤MY) ∧
        ‖WithLp.toLp 2 (GramCov.GrowthState.physicalHistory 0 q (run (T ω) ω))‖≤(q:ℝ)*MY := by
  let b : Vec (q+1):=fun i=>truth (Fin.natAdd 0 i)
  obtain ⟨δ,CB,MY,hδ,hCB,hMY,hCooling⟩:=source_fir_cooling_original_horizon b hB Y hY
  refine ⟨δ,CB,MY,hδ,hCB,hMY,?_⟩
  intro Ω mΩ μ inst F s₀ hs hI r w hr hrb hw κ hκ hvar L hLm E hE hL hprior
  dsimp only
  let T:=fun ω=>q+1+⌈CB*Real.log (Real.exp 1+‖WithLp.toLp 2 (GramCov.GrowthState.physicalHistory 0 q (s₀ ω))‖^2)⌉₊
  let run:=fun n ω=>Paper002.closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
  let V:=fun n ω=>sourceEnergy 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
  have hT : Measurable[F 0] T:=@source_fir_cooling_original_horizon_measurable Ω (F 0) q CB s₀ hs
  let Bad : Set Ω:={ω | (∃n : ℕ,n≤T ω ∧ δ≤‖WithLp.toLp 2 ((run n ω).1.1-truth)‖) ∨ δ^2*L ω/16<V (T ω) ω}
  let G : Set Ω:=Badᶜ
  have hErr (n : ℕ) : Measurable (fun ω=>‖WithLp.toLp 2 ((run n ω).1.1-truth)‖):=by
    have hrun:=(GramCov.LocalEnergy.source_closed_run_adapted F 0 q truth s₀ hs r w hr hw n).mono (F.le n) le_rfl
    exact euclidean_norm_measurable _ (hrun.fst.fst.sub measurable_const)
  have hBad : MeasurableSet Bad:=by
    simp only [Bad,Set.setOf_or,Set.setOf_exists,Set.setOf_and]
    exact (MeasurableSet.iUnion (fun n=>(measurableSet_le measurable_const (hT.mono (F.le 0) le_rfl)).inter
      (measurableSet_le measurable_const (hErr n)))).union
      (measurableSet_lt ((measurable_const.mul (hLm.mono (F.le 0) le_rfl)).div_const 16)
        (source_energy_random_time_measurable F 0 q truth s₀ hs r w hr hw T (hT.mono (F.le 0) le_rfl)))
  have hP:=source_initial_horizon_exit_probability μ F 0 q truth s₀ hs hI r w hr hw κ hκ hvar T hT δ hδ L hLm E hE hL hprior
  have hComp:=@Paper002.conditional_complement Ω (F 0) mΩ μ _ (F.le 0) Bad hBad
  refine ⟨hT,?_,G,hBad.compl,?_,?_⟩
  · intro τ hτ
    exact source_stopped_energy_initial_horizon μ F 0 q truth s₀ hs hI r w hr hw κ hκ hvar T hT τ hτ
  · filter_upwards [hP,hComp] with ω hp hc
    intro he
    have hh:=hp he
    change μ[G.indicator (fun _=>(1:ℝ))|F 0] ω=1-μ[Bad.indicator (fun _=>(1:ℝ))|F 0] ω at hc
    rw [hc]
    linarith
  · intro ω hω
    have hGood : (∀n≤T ω,‖WithLp.toLp 2 ((run n ω).1.1-truth)‖<δ) ∧ V (T ω) ω≤δ^2*L ω/16:=by
      change ¬((∃n : ℕ,n≤T ω ∧ δ≤‖WithLp.toLp 2 ((run n ω).1.1-truth)‖) ∨ δ^2*L ω/16<V (T ω) ω) at hω
      constructor
      · intro n hn
        exact lt_of_not_ge (fun hh=>hω (Or.inl ⟨n,hn,hh⟩))
      · exact le_of_not_gt (fun hh=>hω (Or.inr hh))
    have hHistory:=hCooling truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (fun n=>hrb n ω) (fun j hj=>by
      have hh:=(hGood.1 j (Nat.le_of_lt hj)).le
      have hsquare : coordinateSquare ((run j ω).1.1-truth)=coordinateSquare (firActualParameter q (run j ω)-b):=by
        simp only [coordinateSquare,Fin.sum_univ_add,Fin.sum_univ_zero,zero_add,Pi.sub_apply,firActualParameter]
        rfl
      rw [coordinate_square_euclidean,coordinate_square_euclidean] at hsquare
      have hnorm : ‖WithLp.toLp 2 (firActualParameter q (run j ω)-b)‖=‖WithLp.toLp 2 ((run j ω).1.1-truth)‖:=by
        nlinarith only [hsquare,norm_nonneg (WithLp.toLp 2 (firActualParameter q (run j ω)-b)),norm_nonneg (WithLp.toLp 2 ((run j ω).1.1-truth))]
      rw [hnorm]
      exact hh)
    exact ⟨hGood.1,hGood.2,hHistory⟩
end GramCov.FirCooling
