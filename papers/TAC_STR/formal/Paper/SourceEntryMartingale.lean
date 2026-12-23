import Paper.SourceComparisonProbability

set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
  MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal ProbabilityTheory Classical

/-- The actual inverse and actual martingale correction need their bounds only on the original initially known entry event. -/
theorem source_actual_martingale_on_entry {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (Entry : Set Ω) (hEntry : MeasurableSet[ℱ 0] Entry)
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
    let Rraw:=fun t ω=>Eᵀ*(GramCov.initialReferenceEnvelope (Γᵀ*(s₀ ω).1.2*Γ)
      (E*Eᵀ) (fun j=>Γᵀ*ᵥPaper002.closedPhi p q
        (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)) t)⁻¹
    let R:=fun t ω=>if ω∈Entry then Rraw t ω else 0
    let d:=fun t ω=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth (s₀ ω)
      (fun i=>r i ω) (fun i=>w i ω) t-
      Paper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 t) (r t ω)-
      Paper002.closedPhi p q (fixedStateRun p q truth truth 0 (fun i=>w i ω) t) 0)
    (∀t ω,ω∈Entry→‖euclideanOperator (Rraw t ω)‖≤K/(L ω+t))→
    let u:=fun t ω=>‖WithLp.toLp 2 (retainedScore R d H D Cd (fun _ _=>True) w t ω)‖^2
    let J:=fun ω=>∑'t,u t ω
    (∀ᵐω∂μ,Summable (fun t=>u t ω)) ∧ Integrable J μ ∧
    (0≤ᵐ[μ]J) ∧
    (μ[J|ℱ 0]≤ᵐ[μ]fun ω=>2*v*(m:ℝ)*K^2*Cd*(D ω+1)/L ω) ∧
    (∀ᵐω∂μ,ω∈Entry→∀N : ℕ,
      (∀j<N,(∑i∈Finset.range (j+1),‖WithLp.toLp 2 (d i ω)‖^2)≤Cd*(D ω+Real.log (1+((j+1:ℕ):ℝ)/H ω)))→
      (∑t∈Finset.range N,‖WithLp.toLp 2 (Rraw t ω*ᵥ(∑j∈Finset.range t,w j ω • d j ω))‖^2)≤J ω) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let E:=strongEmbedding m (k+1)
  let Rraw:=fun t ω=>Eᵀ*(GramCov.initialReferenceEnvelope (Γᵀ*(s₀ ω).1.2*Γ)
    (E*Eᵀ) (fun j=>Γᵀ*ᵥPaper002.closedPhi p q
      (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)) t)⁻¹
  let R:=fun t ω=>if ω∈Entry then Rraw t ω else 0
  let d:=fun t ω=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth (s₀ ω)
    (fun i=>r i ω) (fun i=>w i ω) t-
    Paper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 t) (r t ω)-
    Paper002.closedPhi p q (fixedStateRun p q truth truth 0 (fun i=>w i ω) t) 0)
  intro hRentry
  have hR (t : ℕ) (ω : Ω) : ‖euclideanOperator (R t ω)‖≤K/(L ω+t):=by
    by_cases hω : ω∈Entry
    · simpa only [R,if_pos hω] using hRentry t ω hω
    · have hz : euclideanOperator (0:Matrix (Fin m) (Fin (m+(k+1))) ℝ)=0:=by
        ext x i
        change ((0:Matrix (Fin m) (Fin (m+(k+1))) ℝ)*ᵥWithLp.ofLp x) i=0
        simp
      simp only [R,if_neg hω,hz,norm_zero]
      exact div_nonneg hK (by have hn : 0≤(t:ℝ):=Nat.cast_nonneg t;linarith [hL ω])
  have hRm (t : ℕ) (i : Fin m) (j : Fin (m+(k+1))) : Measurable[ℱ 0] (fun ω=>R t ω i j):=
    by
      have hh:=source_actual_reference_inverse_measurable ℱ p q m k truth Ac Bc S W s₀ hs r hr t i j
      have he : (fun ω=>R t ω i j)=Entry.piecewise (fun ω=>Rraw t ω i j) (fun _=>0):=by
        funext ω
        by_cases hω : ω∈Entry <;> simp [R,Set.piecewise,hω]
      rw [he]
      exact hh.piecewise hEntry measurable_const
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
  intro hω N hbudget
  have he (t : ℕ) (ht : t∈Finset.range N) :
      retainedScore R d H D Cd (fun _ _=>True) w t ω=Rraw t ω*ᵥ(∑j∈Finset.range t,w j ω • d j ω):=by
    rw [retained_score_agrees R d H D Cd (fun _ _=>True) w t ω (fun _ _=>trivial)
      (fun j hj=>hbudget j (hj.trans (Finset.mem_range.mp ht)))]
    rw [show R t ω=Rraw t ω from if_pos hω]
  have hh:=hsum.sum_le_tsum (Finset.range N) (fun t ht=>sq_nonneg ‖WithLp.toLp 2 (retainedScore R d H D Cd (fun _ _=>True) w t ω)‖)
  calc
    _=∑t∈Finset.range N,‖WithLp.toLp 2 (retainedScore R d H D Cd (fun _ _=>True) w t ω)‖^2:=by
      apply Finset.sum_congr rfl
      intro t ht
      rw [he t ht]
    _≤_:=hh


end GramCov.RecordMeasure
