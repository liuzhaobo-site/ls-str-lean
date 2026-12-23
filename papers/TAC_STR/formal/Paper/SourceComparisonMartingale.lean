import Paper.SourceComparisonB1
import Paper.RetainedPerturbation
import Paper.RandomCrossSeries

set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
  MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal ProbabilityTheory

/-- The B.3 inverse uses only the actual entry matrix and initially measurable actual true-controller reference. -/
theorem source_actual_reference_inverse_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : GramCov.RLS.Mat m) (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[ℱ 0] s₀)
    (r : ℕ→Ω→ℝ) (hr : ∀j,Measurable[ℱ 0] (r j)) (t : ℕ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let E:=strongEmbedding m (k+1)
    ∀i j,Measurable[ℱ 0] (fun ω=>(Eᵀ*(GramCov.initialReferenceEnvelope (Γᵀ*(s₀ ω).1.2*Γ)
      (E*Eᵀ) (fun j=>Γᵀ*ᵥPaper002.closedPhi p q
        (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)) t)⁻¹) i j) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let E:=strongEmbedding m (k+1)
  let M₀:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
  let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)
  have hMm : Measurable[ℱ 0] M₀:=@fixed_congruence_measurable Ω (ℱ 0) _ _ Γ _ hs.fst.snd
  have hrrm (j : ℕ) : Measurable[ℱ 0] (rr j):=@source_true_reference_initial_measurable Ω (ℱ 0) p q _ truth Γ r hr j
  have hAm:=GramCov.AuxiliaryScore.reference_envelope_measurable (ℱ 0) M₀ hMm E rr hrrm t
  letI : MeasurableSpace Ω:=ℱ 0
  have hAi:= (Paper002.measurable_matrix_inverse (m+(k+1))).comp hAm
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ (fun l hl=>measurable_const.mul
    ((measurable_pi_apply j).comp ((measurable_pi_apply l).comp hAi)))

/-- Actual d is predictable from the real plant trajectory and the two zero-history true-controller responses. -/
theorem source_actual_deviation_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : GramCov.RLS.Mat m) (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[ℱ 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[ℱ 0] (r j)) (hw : ∀j,Measurable[ℱ (j+1)] (w j)) (t : ℕ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    Measurable[ℱ t] (fun ω=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth (s₀ ω)
      (fun i=>r i ω) (fun i=>w i ω) t-
      Paper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 t) (r t ω)-
      Paper002.closedPhi p q (fixedStateRun p q truth truth 0 (fun i=>w i ω) t) 0)) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  have hactual:=source_coordinate_regressor_adapted ℱ p q (m+(k+1)) truth Γ s₀ hs r w hr hw t
  have href : Measurable[ℱ t] (fun ω=>Γᵀ*ᵥPaper002.closedPhi p q
      (fixedStateRun p q truth truth (fun i=>r i ω) 0 t) (r t ω)):=
    (@source_true_reference_initial_measurable Ω (ℱ 0) p q _ truth Γ r hr t).mono (ℱ.mono (Nat.zero_le t)) le_rfl
  have hfixed:=@fixed_state_run_measurable Ω (ℱ t) p q truth (fun _=>truth) 0 w measurable_const t
    (fun j hj=>measurable_const) (fun j hj=>(hw j).mono (ℱ.mono (Nat.succ_le_of_lt hj)) le_rfl)
  have hnoise:=@fixed_matrix_mulVec_measurable Ω (ℱ t) _ _ Γᵀ _
    (@Paper002.measurable_closed_phi Ω (ℱ t) p q
      (fun ω=>fixedStateRun p q truth truth 0 (fun i=>w i ω) t) (fun _=>0) hfixed measurable_const)
  simpa only [Matrix.mulVec_sub] using (hactual.sub href).sub hnoise

/-- The actual martingale correction is controlled by a predictable retained series, not by an assumed target remainder. -/
theorem source_actual_martingale_remainder {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : GramCov.RLS.Mat m) (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[ℱ 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[ℱ 0] (r j)) (hw : ∀j,Measurable[ℱ (j+1)] (w j))
    (hmean : ∀j,μ[w j|ℱ j]=ᵐ[μ]fun _=>0)
    (v : ℝ) (hv : 0<v) (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|ℱ j]=ᵐ[μ]fun _=>v)
    (L H D : Ω→ℝ) (hLm : Measurable[ℱ 0] L) (hHm : Measurable[ℱ 0] H) (hDm : Measurable[ℱ 0] D)
    (Cd K Z : ℝ) (hCd : 0≤Cd) (hK : 0≤K) (hZ : 0≤Z)
    (hL : ∀ω,1≤L ω) (hH : ∀ω,L ω≤H ω) (hD : ∀ω,0≤D ω) (hDZ : ∀ω,D ω≤Z*L ω) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let E:=strongEmbedding m (k+1)
    let R:=fun t ω=>Eᵀ*(GramCov.initialReferenceEnvelope (Γᵀ*(s₀ ω).1.2*Γ)
      (E*Eᵀ) (fun j=>Γᵀ*ᵥPaper002.closedPhi p q
        (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)) t)⁻¹
    let d:=fun t ω=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth (s₀ ω)
      (fun i=>r i ω) (fun i=>w i ω) t-
      Paper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 t) (r t ω)-
      Paper002.closedPhi p q (fixedStateRun p q truth truth 0 (fun i=>w i ω) t) 0)
    (∀t ω,‖euclideanOperator (R t ω)‖≤K/(L ω+t))→
    let u:=fun t ω=>‖WithLp.toLp 2 (retainedScore R d H D Cd (fun _ _=>True) w t ω)‖^2
    let J:=fun ω=>∑'t,u t ω
    (∀ᵐω∂μ,Summable (fun t=>u t ω)) ∧ Integrable J μ ∧
    (0≤ᵐ[μ]J) ∧
    (μ[J|ℱ 0]≤ᵐ[μ]fun ω=>2*v*(m:ℝ)*K^2*Cd*(D ω+1)/L ω) ∧
    (∀ᵐω∂μ,∀N : ℕ,
      (∀j<N,(∑i∈Finset.range (j+1),‖WithLp.toLp 2 (d i ω)‖^2)≤Cd*(D ω+Real.log (1+((j+1:ℕ):ℝ)/H ω)))→
      (∑t∈Finset.range N,‖WithLp.toLp 2 (R t ω*ᵥ(∑j∈Finset.range t,w j ω • d j ω))‖^2)≤J ω) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let E:=strongEmbedding m (k+1)
  let R:=fun t ω=>Eᵀ*(GramCov.initialReferenceEnvelope (Γᵀ*(s₀ ω).1.2*Γ)
    (E*Eᵀ) (fun j=>Γᵀ*ᵥPaper002.closedPhi p q
      (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)) t)⁻¹
  let d:=fun t ω=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth (s₀ ω)
    (fun i=>r i ω) (fun i=>w i ω) t-
    Paper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 t) (r t ω)-
    Paper002.closedPhi p q (fixedStateRun p q truth truth 0 (fun i=>w i ω) t) 0)
  intro hR
  have hRm (t : ℕ) (i : Fin m) (j : Fin (m+(k+1))) : Measurable[ℱ 0] (fun ω=>R t ω i j):=
    source_actual_reference_inverse_measurable ℱ p q m k truth Ac Bc S W s₀ hs r hr t i j
  have hdm (j : ℕ) : Measurable[ℱ j] (d j):=source_actual_deviation_adapted ℱ p q m k truth Ac Bc S W s₀ hs r w hr hw j
  have hRs (t : ℕ) (ω : Ω) (x : Vec (m+(k+1))) : ‖WithLp.toLp 2 (R t ω*ᵥx)‖^2≤
      K^2/(L ω+t)^2*‖WithLp.toLp 2 x‖^2:=
    operator_action_square (R t ω) K (L ω+t) hK (by have hn : 0≤(t:ℝ):=Nat.cast_nonneg t;linarith [hL ω]) (hR t ω) x
  have hws (j : ℕ) : StronglyMeasurable[ℱ (j+1)] (w j):=(hw j).stronglyMeasurable
  have hw2:=innovation_memLp_of_positive_variance μ ℱ w v hv hws hvar
  have hs:=retained_score_series μ ℱ R hRm d hdm L H D hLm hHm hDm Cd K Z hL hH hD hCd hZ hDZ
    (fun _ _=>True) (fun _=>by simp only [Set.setOf_true];exact MeasurableSet.univ) hRs w hws hw2 hmean v hv.le hvar
  refine ⟨hs.1,hs.2.1,ae_of_all μ (fun ω=>tsum_nonneg (fun t=>sq_nonneg _)),hs.2.2,?_⟩
  filter_upwards [hs.1] with ω hsum
  intro N hbudget
  have he (t : ℕ) (ht : t∈Finset.range N) :
      retainedScore R d H D Cd (fun _ _=>True) w t ω=R t ω*ᵥ(∑j∈Finset.range t,w j ω • d j ω):=
    retained_score_agrees R d H D Cd (fun _ _=>True) w t ω (fun _ _=>trivial)
      (fun j hj=>hbudget j (hj.trans (Finset.mem_range.mp ht)))
  have hh:=hsum.sum_le_tsum (Finset.range N) (fun t ht=>sq_nonneg ‖WithLp.toLp 2 (retainedScore R d H D Cd (fun _ _=>True) w t ω)‖)
  calc
    _=∑t∈Finset.range N,‖WithLp.toLp 2 (retainedScore R d H D Cd (fun _ _=>True) w t ω)‖^2:=by
      apply Finset.sum_congr rfl
      intro t ht
      rw [he t ht]
    _≤_:=hh

end GramCov.RecordMeasure
