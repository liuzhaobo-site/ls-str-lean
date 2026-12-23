import Paper.LiteratureTroppResolvent
import Paper.ConditionalMatrixOrder
import Paper.MatrixDeviation
import LegacyPaper002.TraceJensen
import Paper.LiteratureTroppNormalizedStep
import Paper.LiteratureFidelityStopping
import Paper.MatrixLowerStatement

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace GramCov.LiteratureMatrixStopping

-- Source: latex/main.tex:454-465 (Lemma A.3), especially the normalized all-time comparison at line464.
-- These local supporting arguments prove the needed comparison by a stopped inverse-trace potential.
-- They do not assert the full original Tropp matrix exponential lemma.
open Matrix RLS MeasureTheory Filter
open scoped MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology

noncomputable def intervalConditionalMatrix {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ} (Z : Ω → Mat d) (ω : Ω) : Mat d := by
  classical
  exact if 0 ≤ conditionalMatrix m μ Z ω ∧ conditionalMatrix m μ Z ω ≤ 1
    then conditionalMatrix m μ Z ω else 0

theorem interval_conditional_nonnegative {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ} (Z : Ω → Mat d) (ω : Ω) :
    0 ≤ intervalConditionalMatrix m μ Z ω := by
  classical
  unfold intervalConditionalMatrix
  split_ifs with h
  · exact h.1
  · exact le_refl _

theorem interval_conditional_le_one {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ} (Z : Ω → Mat d) (ω : Ω) :
    intervalConditionalMatrix m μ Z ω ≤ 1 := by
  classical
  unfold intervalConditionalMatrix
  split_ifs with h
  · exact h.2
  · exact Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one

theorem conditional_matrix_constant {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {d : ℕ} (A : Mat d) : conditionalMatrix m μ (fun _ => A) = fun _ => A := by
  funext ω
  ext i j
  exact congrFun (condExp_const (μ:=μ) (m₀:=mΩ) (m:=m) hm (A i j)) ω

theorem interval_conditional_ae_eq {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {d : ℕ} (Z : Ω → Mat d) (hZ : Measurable Z)
    (h0 : ∀ ω, 0 ≤ Z ω) (h1 : ∀ ω, Z ω ≤ 1) :
    intervalConditionalMatrix m μ Z =ᵐ[μ] conditionalMatrix m μ Z := by
  classical
  have hi := normalized_matrix_entries_integrable μ Z hZ h0 h1
  have hlo := conditional_matrix_nonnegative m μ Z hi (Eventually.of_forall h0)
  have hhi := conditional_matrix_mono m μ Z (fun _ => (1:Mat d)) hi
    (fun _ _ => integrable_const _) (Eventually.of_forall h1)
  have hconst := conditional_matrix_constant (mΩ:=mΩ) m μ hm (1:Mat d)
  rw [hconst] at hhi
  filter_upwards [hlo,hhi] with ω hω0 hω1
  exact if_pos ⟨hω0,hω1⟩

theorem interval_conditional_measurable {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ} (Z : Ω → Mat d) :
    Measurable[m] (intervalConditionalMatrix m μ Z) := by
  classical
  have hCE : Measurable[m] (conditionalMatrix m μ Z) := by
    letI : MeasurableSpace Ω := m
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact (stronglyMeasurable_condExp (m₀:=mΩ) (m:=m) (μ:=μ) (f:=fun ω => Z ω i j)).measurable
  have h0 : MeasurableSet[m] {ω | 0 ≤ conditionalMatrix m μ Z ω} :=
    matrix_nonnegative_closed.measurableSet.preimage hCE
  have h1 : MeasurableSet[m] {ω | conditionalMatrix m μ Z ω ≤ 1} :=
    (matrix_order_closed (1:Mat d)).measurableSet.preimage hCE
  exact hCE.piecewise (h0.inter h1) measurable_const

noncomputable def stoppedMatrixSum {Ω : Type*} {d : ℕ}
    (D : ℕ → Ω → Mat d) (R : ℝ) : ℕ → Ω → Mat d
  | 0 => fun _ => 0
  | n+1 => fun ω => by
      classical
      exact if stoppedMatrixSum D R n ω ≤ R • (1:Mat d)
        then stoppedMatrixSum D R n ω + D n ω else stoppedMatrixSum D R n ω

theorem stopped_matrix_sum_successor {Ω : Type*} {d : ℕ}
    (D : ℕ → Ω → Mat d) (R : ℝ) (n : ℕ) (ω : Ω) :
    stoppedMatrixSum D R (n+1) ω = stoppedMatrixSum D R n ω +
      ({ω | stoppedMatrixSum D R n ω ≤ R • (1:Mat d)}.indicator (D n)) ω := by
  classical
  by_cases h : stoppedMatrixSum D R n ω ≤ R • (1:Mat d) <;>
    simp [stoppedMatrixSum,h,Set.indicator,Set.mem_setOf_eq]

theorem stopped_matrix_sum_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) {d : ℕ} (D : ℕ → Ω → Mat d) (R : ℝ)
    (hD : ∀ n, Measurable[F (n+1)] (D n)) (n : ℕ) :
    Measurable[F n] (stoppedMatrixSum D R n) := by
  classical
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hG : MeasurableSet[F n] {ω | stoppedMatrixSum D R n ω ≤ R • (1:Mat d)} :=
      (matrix_order_closed (R • (1:Mat d))).measurableSet.preimage ih
    have hs := ih.mono (F.mono (Nat.le_succ n)) le_rfl
    exact (hs.add (hD n)).piecewise (F.mono (Nat.le_succ n) _ hG) hs

theorem stopped_matrix_sum_upper {Ω : Type*} {d : ℕ}
    (D : ℕ → Ω → Mat d) (R : ℝ) (hR : 0 ≤ R)
    (hD : ∀ n ω, D n ω ≤ 1) (n : ℕ) (ω : Ω) :
    stoppedMatrixSum D R n ω ≤ (R+1) • (1:Mat d) := by
  classical
  induction n with
  | zero =>
    change (0:Mat d) ≤ (R+1) • (1:Mat d)
    exact Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul (by linarith))
  | succ n ih =>
    unfold stoppedMatrixSum
    split_ifs with h
    · simpa only [add_smul, one_smul] using add_le_add h (hD n ω)
    · exact ih

theorem stopped_matrix_sum_until_crossing {Ω : Type*} {d : ℕ}
    (D : ℕ → Ω → Mat d) (R : ℝ) (n : ℕ) (ω : Ω)
    (h : ∀ j < n, (∑ i∈Finset.range j,D i ω) ≤ R • (1:Mat d)) :
    stoppedMatrixSum D R n ω = ∑ i∈Finset.range n,D i ω := by
  classical
  induction n with
  | zero => simp [stoppedMatrixSum]
  | succ n ih =>
    have hprev : ∀ j<n,(∑ i∈Finset.range j,D i ω)≤R • (1:Mat d) :=
      fun j hj => h j (Nat.lt.step hj)
    have hi := ih hprev
    have hnow : stoppedMatrixSum D R n ω ≤ R • (1:Mat d) := by
      rw [hi]
      exact h n (Nat.lt_succ_self n)
    change (if stoppedMatrixSum D R n ω ≤ R • (1:Mat d) then _ else _) = _
    rw [if_pos hnow,hi,Finset.sum_range_succ]

theorem stopped_matrix_sum_captures_crossing {Ω : Type*} {d : ℕ}
    (D : ℕ → Ω → Mat d) (R : ℝ) (ω : Ω)
    (h : ∃ n, ¬ (∑ i∈Finset.range n,D i ω) ≤ R • (1:Mat d)) :
    ∃ n, ¬ stoppedMatrixSum D R n ω ≤ R • (1:Mat d) := by
  classical
  refine ⟨Nat.find h, ?_⟩
  rw [stopped_matrix_sum_until_crossing D R (Nat.find h) ω]
  · exact Nat.find_spec h
  · intro j hj
    exact not_not.mp (Nat.find_min h hj)

noncomputable def stoppedResolvent {Ω : Type*} {d : ℕ}
    (D : ℕ → Ω → Mat d) (R : ℝ) (n : ℕ) (ω : Ω) : Mat d :=
  (R+32) • (1:Mat d)-stoppedMatrixSum D R n ω

noncomputable def stoppedPotential {Ω : Type*} {d : ℕ}
    (D : ℕ → Ω → Mat d) (R : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Matrix.trace (stoppedResolvent D R n ω)⁻¹

theorem stopped_resolvent_lower {Ω : Type*} {d : ℕ}
    (D : ℕ → Ω → Mat d) (R : ℝ) (hR : 0 ≤ R)
    (hD : ∀ n ω, D n ω ≤ 1) (n : ℕ) (ω : Ω) :
    (31:ℝ) • (1:Mat d) ≤ stoppedResolvent D R n ω := by
  have h := sub_le_sub_left (stopped_matrix_sum_upper D R hR hD n ω)
    ((R+32) • (1:Mat d))
  have he : (R+32) • (1:Mat d)-(R+1) • (1:Mat d)=(31:ℝ) • (1:Mat d) := by
    module
  rw [he] at h
  exact h

theorem stopped_resolvent_positive {Ω : Type*} {d : ℕ}
    (D : ℕ → Ω → Mat d) (R : ℝ) (hR : 0 ≤ R)
    (hD : ∀ n ω, D n ω ≤ 1) (n : ℕ) (ω : Ω) :
    (stoppedResolvent D R n ω).PosDef :=
  matrix_positive_of_scalar_lower _ 31 (by norm_num) (stopped_resolvent_lower D R hR hD n ω)

theorem scalar_matrix_inverse {d : ℕ} (a : ℝ) (ha : a ≠ 0) :
    (a • (1:Mat d))⁻¹ = a⁻¹ • (1:Mat d) := by
  apply Matrix.inv_eq_right_inv
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    inv_mul_cancel₀ ha, one_smul]

theorem stopped_potential_zero {Ω : Type*} {d : ℕ}
    (D : ℕ → Ω → Mat d) (R : ℝ) (hR : 0 ≤ R) :
    stoppedPotential D R 0 = fun _ => (d:ℝ)/(R+32) := by
  funext ω
  simp only [stoppedPotential,stoppedResolvent,stoppedMatrixSum,sub_zero]
  rw [scalar_matrix_inverse _ (by linarith)]
  simp only [Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem stopped_potential_nonnegative {Ω : Type*} {d : ℕ}
    (D : ℕ → Ω → Mat d) (R : ℝ) (hR : 0 ≤ R)
    (hD : ∀ n ω, D n ω ≤ 1) (n : ℕ) (ω : Ω) :
    0 ≤ stoppedPotential D R n ω :=
  (stopped_resolvent_positive D R hR hD n ω).inv.posSemidef.trace_nonneg

theorem stopped_potential_upper {Ω : Type*} {d : ℕ}
    (D : ℕ → Ω → Mat d) (R : ℝ) (hR : 0 ≤ R)
    (hD : ∀ n ω, D n ω ≤ 1) (n : ℕ) (ω : Ω) :
    stoppedPotential D R n ω ≤ (d:ℝ)/31 := by
  have hi := LiteratureTropp.inverse_of_scalar_lower (stoppedResolvent D R n ω) 31
    (by norm_num) (stopped_resolvent_lower D R hR hD n ω)
  have htrace := (Matrix.le_iff.mp hi).trace_nonneg
  rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one] at htrace
  simp only [Fintype.card_fin,smul_eq_mul] at htrace
  dsimp only [stoppedPotential]
  norm_num at htrace ⊢
  linarith

theorem stopped_potential_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) {d : ℕ} (D : ℕ → Ω → Mat d) (R : ℝ)
    (hD : ∀ n, Measurable[F (n+1)] (D n)) (n : ℕ) :
    Measurable[F n] (stoppedPotential D R n) := by
  exact continuous_id.matrix_trace.measurable.comp ((GramCov.measurable_matrix_inverse d).comp
    (measurable_const.sub (stopped_matrix_sum_adapted F D R hD n)))

theorem stopped_potential_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    {d : ℕ} (D : ℕ → Ω → Mat d) (R : ℝ) (hR : 0 ≤ R)
    (hD : ∀ n, Measurable[F (n+1)] (D n)) (hD1 : ∀ n ω, D n ω ≤ 1) (n : ℕ) :
    Integrable (stoppedPotential D R n) μ := by
  apply Integrable.of_bound ((stopped_potential_adapted F D R hD n).mono (F.le n) le_rfl).aestronglyMeasurable
    ((d:ℝ)/31)
  apply Eventually.of_forall
  intro ω
  rw [Real.norm_of_nonneg (stopped_potential_nonnegative D R hR hD1 n ω)]
  exact stopped_potential_upper D R hR hD1 n ω

theorem positive_matrix_le_trace {d : ℕ} (A : Mat d) (hA : A.PosSemidef) :
    A ≤ Matrix.trace A • (1:Mat d) := by
  apply Matrix.le_iff.mpr
  refine ⟨(Matrix.PosSemidef.one.smul hA.trace_nonneg).isHermitian.sub hA.isHermitian, fun x => ?_⟩
  have hq := Paper002.Moment.psd_quadratic_trace_bound A hA x
  have he : x ⬝ᵥx=Paper002.coordinateSquare x := by simp [Paper002.coordinateSquare,dotProduct,pow_two]
  simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,he,sub_nonneg] using hq

theorem resolvent_trace_crossing {d : ℕ} (A : Mat d) (R : ℝ)
    (hB : ((R+32) • (1:Mat d)-A).PosDef) (hcross : ¬ A ≤ R • (1:Mat d)) :
    (32:ℝ)⁻¹ ≤ Matrix.trace ((R+32) • (1:Mat d)-A)⁻¹ := by
  by_contra hbad
  have htrace : Matrix.trace ((R+32) • (1:Mat d)-A)⁻¹ ≤ (32:ℝ)⁻¹ :=
    (lt_of_not_ge hbad).le
  have hP := positive_matrix_le_trace _ hB.inv.posSemidef
  have hscale : Matrix.trace ((R+32) • (1:Mat d)-A)⁻¹ • (1:Mat d) ≤
      (32:ℝ)⁻¹ • (1:Mat d) := by
    apply Matrix.le_iff.mpr
    rw [← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr htrace)
  have hi := LiteratureTropp.inverse_order _ _ hB.inv
    (Matrix.PosDef.one.smul (by norm_num : (0:ℝ)<32⁻¹)) (hP.trans hscale)
  rw [scalar_matrix_inverse _ (by norm_num), inv_inv,
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne')] at hi
  apply hcross
  apply Matrix.le_iff.mpr
  have he : R • (1:Mat d)-A=((R+32) • (1:Mat d)-A)-(32:ℝ) • (1:Mat d) := by
    module
  rw [he]
  exact Matrix.le_iff.mp hi

theorem stopped_potential_captures_crossing {Ω : Type*} {d : ℕ}
    (D : ℕ → Ω → Mat d) (R : ℝ) (hR : 0 ≤ R)
    (hD : ∀ n ω, D n ω ≤ 1) (ω : Ω)
    (h : ∃ n, ¬ (∑ i∈Finset.range n,D i ω) ≤ R • (1:Mat d)) :
    ∃ n, (32:ℝ)⁻¹ ≤ stoppedPotential D R n ω := by
  obtain ⟨n,hn⟩ := stopped_matrix_sum_captures_crossing D R ω h
  exact ⟨n,resolvent_trace_crossing _ R (stopped_resolvent_positive D R hR hD n ω) hn⟩


theorem live_event_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) {d : ℕ} (D : ℕ → Ω → Mat d) (R : ℝ)
    (hD : ∀ n, Measurable[F (n+1)] (D n)) (n : ℕ) :
    MeasurableSet[F n] {ω | stoppedMatrixSum D R n ω ≤ R • (1:Mat d)} :=
  (matrix_order_closed (R • (1:Mat d))).measurableSet.preimage
    (stopped_matrix_sum_adapted F D R hD n)

theorem stopped_resolvent_successor {Ω : Type*} {d : ℕ}
    (D : ℕ → Ω → Mat d) (R : ℝ) (n : ℕ) (ω : Ω) :
    stoppedResolvent D R (n+1) ω = stoppedResolvent D R n ω -
      ({ω | stoppedMatrixSum D R n ω ≤ R • (1:Mat d)}.indicator (D n)) ω := by
  unfold stoppedResolvent
  rw [stopped_matrix_sum_successor]
  abel

theorem normalized_drift_upper {d : ℕ} (M Z : Mat d) (c : ℝ)
    (hM : M ≤ 1) (hZ : 0 ≤ Z) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    c • M - Z ≤ 1 := by
  have hsm : c • M ≤ c • (1:Mat d) := by
    apply Matrix.le_iff.mpr
    simpa only [smul_sub] using (Matrix.le_iff.mp hM).smul hc
  have hs1 : c • (1:Mat d) ≤ 1 := by
    apply Matrix.le_iff.mpr
    have he : (1:Mat d)-c • (1:Mat d)=(1-c) • (1:Mat d) := by
      rw [sub_smul,one_smul]
    rw [he]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hc1)
  exact (sub_le_self _ hZ).trans (hsm.trans hs1)

theorem conditional_matrix_predictable_indicator {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {d : ℕ} (E : Set Ω) (hE : MeasurableSet[m] E) (Z : Ω → Mat d)
    (hZi : ∀ i j, Integrable (fun ω => Z ω i j) μ) :
    conditionalMatrix m μ (E.indicator Z) =ᵐ[μ] E.indicator (conditionalMatrix m μ Z) := by
  classical
  have hall : ∀ᵐ ω ∂μ,∀ i j,
      (conditionalMatrix m μ (E.indicator Z) ω) i j =
        (E.indicator (fun ω => (conditionalMatrix m μ Z ω) i j)) ω := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    have he : (fun ω => (E.indicator Z) ω i j)=E.indicator (fun ω=>Z ω i j) := by
      funext ω
      by_cases h : ω∈E <;> simp [h]
    change μ[(fun ω => (E.indicator Z) ω i j)|m] =ᵐ[μ]
      E.indicator (fun ω => μ[(fun ω => Z ω i j)|m] ω)
    rw [he]
    exact condExp_indicator (hZi i j) hE
  filter_upwards [hall] with ω hω
  ext i j
  by_cases he : ω∈E <;> simpa [he] using hω i j

theorem retained_conditional_pair {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {d : ℕ} (E : Set Ω) (hE : MeasurableSet[m] E) (Z M : Ω → Mat d)
    (hZi : ∀ i j, Integrable (fun ω => Z ω i j) μ)
    (hM : M =ᵐ[μ] conditionalMatrix m μ Z) :
    E.indicator M =ᵐ[μ] conditionalMatrix m μ (E.indicator Z) := by
  classical
  filter_upwards [conditional_matrix_predictable_indicator m μ E hE Z hZi,hM] with ω he hm
  rw [he]
  by_cases h : ω∈E <;> simp [h,hm]


theorem indicator_matrix_interval {Ω : Type*} {d : ℕ}
    (E : Set Ω) (Z : Ω → Mat d) (h0 : ∀ ω, 0 ≤ Z ω) (h1 : ∀ ω, Z ω ≤ 1) (ω : Ω) :
    0 ≤ E.indicator Z ω ∧ E.indicator Z ω ≤ 1 := by
  classical
  by_cases h : ω∈E
  · simpa only [Set.indicator_of_mem h] using And.intro (h0 ω) (h1 ω)
  · simp only [Set.indicator_of_notMem h]
    exact ⟨le_refl _,Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one⟩

theorem normalized_matrix_lower_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (d : ℕ) :
    NormalizedMatrixLowerBound μ F d := by
  classical
  intro Z hZ hZ0 hZ1 R hR
  let c : ℝ := 1-Real.exp (-1)
  let M : ℕ → Ω → Mat d := fun n => intervalConditionalMatrix (F n) μ (Z n)
  let D : ℕ → Ω → Mat d := fun n ω => c • M n ω-Z n ω
  let A : ℕ → Ω → Mat d := fun n ω => ∑ j∈Finset.range n,D j ω
  let B := stoppedResolvent D R
  let S := stoppedPotential D R
  have hM (n : ℕ) : Measurable[F n] (M n) := interval_conditional_measurable (F n) μ (Z n)
  have hM0 (n : ℕ) (ω : Ω) : 0 ≤ M n ω := interval_conditional_nonnegative (F n) μ (Z n) ω
  have hM1 (n : ℕ) (ω : Ω) : M n ω ≤ 1 := interval_conditional_le_one (F n) μ (Z n) ω
  have hCE (n : ℕ) : M n =ᵐ[μ] conditionalMatrix (F n) μ (Z n) :=
    interval_conditional_ae_eq (F n) μ (F.le n) (Z n)
      (((hZ n).mono (F.le (n+1))).measurable) (hZ0 n) (hZ1 n)
  have hD (n : ℕ) : Measurable[F (n+1)] (D n) :=
    (((hM n).mono (F.mono (Nat.le_succ n)) le_rfl).const_smul c).sub (hZ n).measurable
  have hD1 (n : ℕ) (ω : Ω) : D n ω ≤ 1 :=
    normalized_drift_upper _ _ c (hM1 n ω) (hZ0 n ω)
      LiteratureTropp.normalized_drift_coefficient_bounds.1 LiteratureTropp.normalized_drift_coefficient_bounds.2
  have hB31 (n : ℕ) (ω : Ω) : (31:ℝ) • (1:Mat d) ≤ B n ω :=
    stopped_resolvent_lower D R hR hD1 n ω
  have hBm (n : ℕ) : Measurable[F n] (B n) :=
    measurable_const.sub (stopped_matrix_sum_adapted F D R hD n)
  have hPm (n : ℕ) : StronglyMeasurable[F n] (fun ω => (B n ω)⁻¹) :=
    ((GramCov.measurable_matrix_inverse d).comp (hBm n)).stronglyMeasurable
  have hstep (n : ℕ) : μ[S (n+1)|F n] ≤ᵐ[μ] S n := by
    let E : Set Ω := {ω | stoppedMatrixSum D R n ω ≤ R • (1:Mat d)}
    let Zret := E.indicator (Z n)
    let Mret := E.indicator (M n)
    have hE : MeasurableSet[F n] E := live_event_measurable F D R hD n
    have hZret : StronglyMeasurable Zret :=
      ((hZ n).mono (F.le (n+1))).indicator (F.le n _ hE)
    have hMret : StronglyMeasurable[F n] Mret := (hM n).stronglyMeasurable.indicator hE
    have hZreti (i j : Fin d) : Integrable (fun ω=>Z n ω i j) μ :=
      normalized_matrix_entries_integrable μ (Z n) (((hZ n).mono (F.le (n+1))).measurable)
        (hZ0 n) (hZ1 n) i j
    have hCEret : conditionalMatrix (F n) μ Zret =ᵐ[μ] Mret :=
      (retained_conditional_pair (F n) μ E hE (Z n) (M n) hZreti (hCE n)).symm
    have hnext (ω : Ω) : B (n+1) ω=B n ω-((1-Real.exp (-1)) • Mret ω-Zret ω) := by
      have hh := stopped_resolvent_successor D R n ω
      change B (n+1) ω=B n ω-(E.indicator (D n)) ω at hh
      rw [hh]
      congr 1
      by_cases he : ω∈E <;> simp [Mret,Zret,D,c,he]
    exact LiteratureTropp.normalized_resolvent_trace_step (F n) μ (F.le n)
      (B n) (B (n+1)) Zret Mret (hPm n) ((hPm (n+1)).mono (F.le (n+1))) hZret hMret
      (hB31 n) (hB31 (n+1))
      (fun ω => (indicator_matrix_interval E (Z n) (hZ0 n) (hZ1 n) ω).1)
      (fun ω => (indicator_matrix_interval E (Z n) (hZ0 n) (hZ1 n) ω).2)
      (fun ω => (indicator_matrix_interval E (M n) (hM0 n) (hM1 n) ω).1)
      (fun ω => (indicator_matrix_interval E (M n) (hM0 n) (hM1 n) ω).2) hCEret hnext
  have hS : Supermartingale S F μ := supermartingale_nat
    (fun n => (stopped_potential_adapted F D R hD n).stronglyMeasurable)
    (fun n => stopped_potential_integrable μ F D R hR hD hD1 n) hstep
  have hAm (n : ℕ) : Measurable (A n) :=
    Finset.measurable_fun_sum (Finset.range n) fun j _ => (hD j).mono (F.le (j+1)) le_rfl
  have hbound := LiteratureFidelity.conditional_resolvent_order_bound μ F A hAm R 32
    (by norm_num) S hS (fun n ω => stopped_potential_nonnegative D R hR hD1 n ω)
    (stopped_potential_zero D R hR)
    (fun ω hω => stopped_potential_captures_crossing D R hR hD1 ω hω)
  let Bad : Set Ω := {ω | ∃ n, ¬ (1-Real.exp (-1)) •
      (∑ j∈Finset.range n,conditionalMatrix (F j) μ (Z j) ω) -
      (∑ j∈Finset.range n,Z j ω) ≤ R • (1:Mat d)}
  have heq : Bad.indicator (fun _ => (1:ℝ)) =ᵐ[μ]
      ({ω | ∃ n, ¬ A n ω ≤ R • (1:Mat d)}.indicator (fun _ => (1:ℝ))) := by
    filter_upwards [ae_all_iff.mpr hCE] with ω hω
    have hAn (n : ℕ) : A n ω = (1-Real.exp (-1)) •
        (∑ j∈Finset.range n,conditionalMatrix (F j) μ (Z j) ω) -
        (∑ j∈Finset.range n,Z j ω) := by
      dsimp only [A,D,c]
      simp_rw [hω]
      rw [Finset.sum_sub_distrib,← Finset.smul_sum]
    have hmem : ω∈Bad ↔ ∃ n,¬A n ω≤R • (1:Mat d) := by
      simp only [Bad,Set.mem_setOf_eq,hAn]
    change (if ω∈Bad then (1:ℝ) else 0) =
      (if ∃ n, ¬A n ω≤R • (1:Mat d) then (1:ℝ) else 0)
    simp only [← hmem]
  exact (condExp_congr_ae heq).le.trans hbound

end GramCov.LiteratureMatrixStopping

