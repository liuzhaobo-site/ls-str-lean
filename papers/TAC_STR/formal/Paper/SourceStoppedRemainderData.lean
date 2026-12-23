import Paper.SourceRemainderMeasurable
import Paper.SourceAnnihilatorCoordinates
set_option autoImplicit false
set_option maxHeartbeats 6500000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open GramCov.GrowthState GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators ENNReal ProbabilityTheory
namespace GramCov.LocalEnergy
open Paper002.Moment.BurstWindow

theorem source_actual_signals_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j)) :
    (∀z : ℤ,Measurable (fun ω=>actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) z)) ∧
    (∀z : ℤ,Measurable (fun ω=>actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) z)) := by
  have hsm : Measurable s₀:=hs.mono (F.le 0) le_rfl
  have hrun (n : ℕ) : Measurable (fun ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) n):=
    (source_closed_run_adapted F p q truth s₀ hs r w hr hw n).mono (F.le n) le_rfl
  constructor
  · intro z
    cases z with
    | ofNat n=>
      have hphi:=Paper002.measurable_closed_phi p q _ _ (hrun n) ((hr n).mono (F.le 0) le_rfl)
      exact (Paper002.measurable_dot_product _ _ (fun _=>truth) hphi measurable_const).add ((hw n).mono (F.le (n+1)) le_rfl)
    | negSucc j=>exact (measurable_pi_apply j).comp hsm.snd.fst
  · intro z
    cases z with
    | ofNat n=>exact Paper002.measurable_closed_input p q _ _ (hrun n) ((hr n).mono (F.le 0) le_rfl)
    | negSucc j=>exact (measurable_pi_apply j).comp hsm.snd.snd

theorem source_actual_remainder_pair_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j)) (t : ℕ) :
    Measurable (fun ω=>actualAnnihilatorRemainderPair p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc)
      (sourceAnnihilatorParameterMap p q m k Ac Bc S W)
      (fun j=>coordinateVector (canonicalError p q m k truth (Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j).1.1 Ac Bc S W hbij))
      (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
      (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) (natInnovationSignal (fun i=>r i ω)) t) := by
  obtain ⟨hY,hU⟩:=source_actual_signals_measurable F p q truth s₀ hs r w hr hw
  apply actual_annihilator_remainder_measurable p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) hTrueA hTrueB
    (sourceAnnihilatorParameterMap p q m k Ac Bc S W)
  · intro j
    exact (@coordinate_vector_measurable Ω (F j) _ _ _ (source_coordinate_error_adapted F p q m k truth Ac Bc S W hbij s₀ hs r w hr hw j)).mono (F.le j) le_rfl
  · exact hY
  · exact hU
  · intro z
    by_cases hz : 0≤z
    · simpa only [natInnovationSignal,if_pos hz] using (hr z.toNat).mono (F.le 0) le_rfl
    · simpa only [natInnovationSignal,if_neg hz] using (measurable_const : Measurable (fun _ : Ω=>(0:ℝ)))

theorem source_local_prefix_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q m k : ℕ) (truth : Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
    (H : Ω→ℝ) (hH : Measurable[F 0] H) (δ c0 : ℝ) (N : ℕ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let run:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
    let e:=fun j ω=>canonicalError p q m k truth (run j ω).1.1 Ac Bc S W hbij
    let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
    let M:=fun j ω=>Γᵀ*(run j ω).1.2*Γ
    let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)
    let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
    MeasurableSet {ω | (∀j<N,‖e j ω‖≤δ) ∧ (∀j<N,Paper002.closedGain p q (run j ω)≠0) ∧
      (∀j<N,∀x : Vec (m+(k+1)),c0*(x ⬝ᵥ(referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))} := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  have hmState (j : ℕ) : Measurable (fun ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j):=
    (source_closed_run_adapted F p q truth s₀ hs r w hr hw j).mono (F.le j) le_rfl
  have he (j : ℕ) :=(source_coordinate_error_adapted F p q m k truth Ac Bc S W hbij s₀ hs r w hr hw j).mono (F.le j) le_rfl
  have hg (j : ℕ) : Measurable (fun ω=>Paper002.closedGain p q (Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j)):=
    (measurable_pi_apply (Fin.natAdd p 0)).comp (hmState j).fst.fst
  have hM (j : ℕ) :=fixed_congruence_measurable Γ _ (hmState j).fst.snd
  have hA:=fixed_congruence_measurable Γ (fun ω=>(s₀ ω).1.2) (hs.mono (F.le 0) le_rfl).fst.snd
  have hrr (j : ℕ) :=source_true_reference_initial_measurable p q (m+(k+1)) truth Γ r (fun i=>(hr i).mono (F.le 0) le_rfl) j
  have hB (j : ℕ) :=reference_envelope_measurable _ (strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ) _ H hA hrr (hH.mono (F.le 0) le_rfl) j
  simp only [Set.setOf_and,Set.setOf_forall]
  refine (MeasurableSet.iInter (fun j=>MeasurableSet.iInter (fun hj=>measurableSet_le (he j).norm measurable_const))).inter ?_
  refine (MeasurableSet.iInter (fun j=>MeasurableSet.iInter (fun hj=>(measurableSet_eq_fun (hg j) measurable_const).compl))).inter ?_
  exact MeasurableSet.iInter (fun j=>MeasurableSet.iInter (fun hj=>by simpa only [Set.setOf_forall,Γ] using quadratic_domination_measurable _ _ c0 (hB j) (hM j)))
end GramCov.LocalEnergy
