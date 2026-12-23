import LegacyPaper002.FixedTimeEnergy

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology MatrixOrder
namespace Paper002.Moment
universe u

theorem information_prefix_restart {d : ℕ} (A₀ : Mat d) (H : ℕ → Mat d) (r n : ℕ) :
    informationPrefix A₀ H (r + n) =
      informationPrefix (informationPrefix A₀ H r) (fun j => H (r + j)) n := by
  simp only [informationPrefix, Finset.sum_range_add, add_assoc]

theorem information_prefix_dominated {d : ℕ} (A₀ : Mat d) (h₀ : A₀.PosSemidef)
    (H D : ℕ → Mat d) (K : ℝ) (hK : 1 ≤ K)
    (hdom : ∀ j x, x ⬝ᵥ (D j *ᵥ x) ≤ K * (x ⬝ᵥ (H j *ᵥ x))) (n : ℕ) (x : Vec d) :
    x ⬝ᵥ (informationPrefix A₀ D n *ᵥ x) ≤ K * (x ⬝ᵥ (informationPrefix A₀ H n *ᵥ x)) := by
  rw [information_prefix_quadratic, information_prefix_quadratic]
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.range n) => hdom j x)
  rw [← Finset.mul_sum] at hsum
  have h0 : 0 ≤ x ⬝ᵥ (A₀ *ᵥ x) := by simpa only [star_trivial] using h₀.2 x
  nlinarith [mul_nonneg (sub_nonneg.mpr hK) h0]

theorem restart_comparison {d : ℕ} (A₀ : Mat d) (h₀ : A₀.PosSemidef)
    (H D : ℕ → Mat d) (hH : ∀ j, (H j).PosSemidef)
    (K c : ℝ) (hK : 1 ≤ K) (hc : 0 < c)
    (hdom : ∀ j x, x ⬝ᵥ (D j *ᵥ x) ≤ K * (x ⬝ᵥ (H j *ᵥ x)))
    (hlower : ∀ n x, c * (x ⬝ᵥ (informationPrefix A₀ H n *ᵥ x)) ≤
      x ⬝ᵥ (informationPrefix A₀ D n *ᵥ x)) (r n : ℕ) (x : Vec d) :
    x ⬝ᵥ (informationPrefix (informationPrefix A₀ D r) (fun j => H (r + j)) n *ᵥ x) ≤
      K * (x ⬝ᵥ (informationPrefix A₀ H (r + n) *ᵥ x)) ∧
    (c / K) * (x ⬝ᵥ (informationPrefix (informationPrefix A₀ D r) (fun j => H (r + j)) n *ᵥ x)) ≤
      x ⬝ᵥ (informationPrefix A₀ D (r + n) *ᵥ x) := by
  have hFirst := information_prefix_dominated A₀ h₀ H D K hK hdom r x
  have hTail : 0 ≤ ∑ j ∈ Finset.range n, x ⬝ᵥ (H (r + j) *ᵥ x) :=
    Finset.sum_nonneg (fun j _ => by simpa only [star_trivial] using (hH (r + j)).2 x)
  have hB : x ⬝ᵥ (informationPrefix (informationPrefix A₀ D r) (fun j => H (r + j)) n *ᵥ x) ≤
      K * (x ⬝ᵥ (informationPrefix A₀ H (r + n) *ᵥ x)) := by
    rw [information_prefix_restart A₀ H r n,
      information_prefix_quadratic (informationPrefix A₀ D r) (fun j => H (r + j)) n x,
      information_prefix_quadratic (informationPrefix A₀ H r) (fun j => H (r + j)) n x]
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) hTail]
  have hKp : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have h := mul_le_mul_of_nonneg_left hB (div_nonneg hc.le hKp.le)
  have he : (c / K) * (K * (x ⬝ᵥ (informationPrefix A₀ H (r + n) *ᵥ x))) =
      c * (x ⬝ᵥ (informationPrefix A₀ H (r + n) *ᵥ x)) := by field_simp
  rw [he] at h
  exact ⟨hB,h.trans (hlower (r + n) x)⟩

theorem restart_constant_range (K c : ℝ) (hK : 1 ≤ K) (hc : 0 < c) (hc1 : c ≤ 1) :
    0 < c / K ∧ c / K ≤ 1 := by
  have hKp : 0 < K := lt_of_lt_of_le zero_lt_one hK
  exact ⟨div_pos hc hKp, (div_le_one hKp).mpr (hc1.trans hK)⟩

def restartedFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (r : ℕ) : Filtration ℕ mΩ where
  seq n := F (r + n)
  mono' := fun _ _ hij => F.mono (Nat.add_le_add_left hij r)
  le' := fun n => F.le (r + n)

noncomputable def restartedScore {Ω : Type*} {d : ℕ} (N : ℕ → Ω → Vec d) (r n : ℕ) (ω : Ω) : Vec d :=
  N (r + n) ω - N r ω

theorem information_prefix_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (F : Filtration ℕ mΩ) (A₀ : Ω → Mat d) (D : ℕ → Ω → Mat d)
    (h₀ : Measurable[F 0] A₀) (hD : ∀ j, Measurable[F j] (D j)) (n : ℕ) :
    Measurable[F n] (fun ω => informationPrefix (A₀ ω) (fun j => D j ω) n) := by
  letI : MeasurableSpace Ω := F n
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  simp only [informationPrefix, Matrix.add_apply, Matrix.sum_apply]
  apply Measurable.add
  · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (h₀.mono (F.mono (Nat.zero_le n)) le_rfl))
  · apply Finset.measurable_sum
    intro k hk
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      ((hD k).mono (F.mono (Nat.le_of_lt (Finset.mem_range.mp hk))) le_rfl))

theorem restarted_score_martingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ} {F : Filtration ℕ mΩ}
    {N : ℕ → Ω → Vec d} (hN : Martingale N F μ) (r : ℕ) :
    Martingale (restartedScore N r) (restartedFiltration F r) μ := by
  refine ⟨fun n => (hN.adapted (r + n)).sub
    ((hN.adapted r).mono (F.mono (Nat.le_add_right r n))), ?_⟩
  intro i j hij
  have hNr : StronglyMeasurable[F (r + i)] (N r) :=
    (hN.adapted r).mono (F.mono (Nat.le_add_right r i))
  have hCE : μ[N r | F (r + i)] = N r :=
    condExp_of_stronglyMeasurable (F.le (r + i)) hNr (hN.integrable r)
  have h := condExp_sub (hN.integrable (r + j)) (hN.integrable r) (F (r + i))
  rw [hCE] at h
  filter_upwards [h,hN.condExp_ae_eq (Nat.add_le_add_left hij r)] with ω he hn
  simpa only [restartedScore, Pi.sub_apply, hn] using he

theorem restarted_score_zero {Ω : Type*} {d : ℕ} (N : ℕ → Ω → Vec d) (r : ℕ) (ω : Ω) :
    restartedScore N r 0 ω = 0 := by simp [restartedScore]

theorem restarted_score_increment {Ω : Type*} {d : ℕ} (N : ℕ → Ω → Vec d) (r n : ℕ) (ω : Ω) :
    restartedScore N r (n + 1) ω - restartedScore N r n ω = N (r + n + 1) ω - N (r + n) ω := by
  ext i
  simp only [restartedScore, Pi.sub_apply, Nat.add_assoc]
  ring

theorem restart_projected_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ} (F : Filtration ℕ mΩ)
    (N : ℕ → Ω → Vec d) (D : ℕ → Ω → Mat d) (p C : ℝ)
    (hMoment : ∀ n (a : Ω → Vec d), Measurable[F n] a →
      positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal (|a ω ⬝ᵥ (N (n + 1) ω - N n ω)| ^ p)) ≤ᵐ[μ]
        fun ω => ENNReal.ofReal (C * (a ω ⬝ᵥ (D n ω *ᵥ a ω)) ^ (p / 2)))
    (r n : ℕ) (a : Ω → Vec d) (ha : Measurable[restartedFiltration F r n] a) :
    positiveConditionalMoment (restartedFiltration F r n) μ
      (fun ω => ENNReal.ofReal (|a ω ⬝ᵥ
        (restartedScore N r (n + 1) ω - restartedScore N r n ω)| ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (C * (a ω ⬝ᵥ (D (r + n) ω *ᵥ a ω)) ^ (p / 2)) := by
  simpa only [restarted_score_increment] using hMoment (r + n) a ha



/-- The original D.1 data in one fixed dimension. Increment j represents source i=j+1. -/
structure InverseMomentModel {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (d : ℕ) (K c p C₂ Cₛ : ℝ) where
  prior : Ω → Mat d
  known : ℕ → Ω → Mat d
  actual : ℕ → Ω → Mat d
  score : ℕ → Ω → Vec d
  prior_measurable : Measurable[F 0] prior
  prior_positive : ∀ ω, (prior ω).PosDef
  known_measurable : ∀ j, Measurable[F 0] (known j)
  known_positive : ∀ j ω, (known j ω).PosSemidef
  actual_measurable : ∀ j, Measurable[F j] (actual j)
  actual_positive : ∀ j ω, (actual j ω).PosSemidef
  dominated : ∀ j ω x, x ⬝ᵥ (actual j ω *ᵥ x) ≤ K * (x ⬝ᵥ (known j ω *ᵥ x))
  lower : ∀ n ω x, c * (x ⬝ᵥ (informationPrefix (prior ω) (fun j => known j ω) n *ᵥ x)) ≤
    x ⬝ᵥ (informationPrefix (prior ω) (fun j => actual j ω) n *ᵥ x)
  martingale : Martingale score F μ
  zero : ∀ ω, score 0 ω = 0
  second : ∀ n (a : Ω → Vec d), Measurable[F n] a →
    positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal ((a ω ⬝ᵥ (score (n+1) ω - score n ω)) ^ 2)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (C₂ * (a ω ⬝ᵥ (actual n ω *ᵥ a ω)))
  high : ∀ n (a : Ω → Vec d), Measurable[F n] a →
    positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|a ω ⬝ᵥ (score (n+1) ω - score n ω)| ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (Cₛ * (a ω ⬝ᵥ (actual n ω *ᵥ a ω)) ^ (p/2))

namespace InverseMomentModel
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {F : Filtration ℕ mΩ} {d : ℕ} {K c p C₂ Cₛ : ℝ}

noncomputable def information (M : InverseMomentModel μ F d K c p C₂ Cₛ) (n : ℕ) (ω : Ω) : Mat d :=
  informationPrefix (M.prior ω) (fun j => M.actual j ω) n

noncomputable def restart (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (hK : 1 ≤ K) (hc : 0 < c) (r : ℕ) :
    InverseMomentModel μ (restartedFiltration F r) d K (c/K) p C₂ Cₛ where
  prior := M.information r
  known := fun j => M.known (r+j)
  actual := fun j => M.actual (r+j)
  score := restartedScore M.score r
  prior_measurable := by
    simpa only [restartedFiltration, Nat.add_zero] using
      information_prefix_adapted F M.prior M.actual M.prior_measurable M.actual_measurable r
  prior_positive := fun ω => information_prefix_positive _ (M.prior_positive ω) _
    (fun j => M.actual_positive j ω) r
  known_measurable := fun j => (M.known_measurable (r+j)).mono
    (by simpa only [restartedFiltration, Nat.add_zero] using F.mono (Nat.zero_le r)) le_rfl
  known_positive := fun j => M.known_positive (r+j)
  actual_measurable := fun j => M.actual_measurable (r+j)
  actual_positive := fun j => M.actual_positive (r+j)
  dominated := fun j => M.dominated (r+j)
  lower := by
    intro n ω x
    have h := (restart_comparison (M.prior ω) (M.prior_positive ω).posSemidef
      (fun j => M.known j ω) (fun j => M.actual j ω) (fun j => M.known_positive j ω)
      K c hK hc (fun j => M.dominated j ω) (fun n => M.lower n ω) r n x).2
    simpa only [information, ← information_prefix_restart] using h
  martingale := restarted_score_martingale M.martingale r
  zero := restarted_score_zero M.score r
  second := by
    intro n a ha
    simpa only [restarted_score_increment] using M.second (r+n) a ha
  high := fun n a ha => restart_projected_moment F M.score M.actual p Cₛ M.high r n a ha

noncomputable def normalizedMaximum (M : InverseMomentModel μ F d K c p C₂ Cₛ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (‖WithLp.toLp 2
    (CFC.sqrt (M.prior ω) *ᵥ ((M.information n ω)⁻¹ *ᵥ M.score n ω))‖ ^ p)

noncomputable def futureMaximum (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (r : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (‖WithLp.toLp 2
    (CFC.sqrt (M.information r ω) *ᵥ ((M.information (r+n) ω)⁻¹ *ᵥ
      (M.score (r+n) ω - M.score r ω)))‖ ^ p)

theorem restart_information (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (hK : 1 ≤ K) (hc : 0 < c) (r n : ℕ) (ω : Ω) :
    (M.restart hK hc r).information n ω = M.information (r+n) ω := by
  exact (information_prefix_restart (M.prior ω) (fun j => M.actual j ω) r n).symm

theorem restart_maximum (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (hK : 1 ≤ K) (hc : 0 < c) (r : ℕ) :
    (M.restart hK hc r).normalizedMaximum = M.futureMaximum r := by
  funext ω
  unfold normalizedMaximum futureMaximum
  apply iSup_congr
  intro n
  rw [restart_information]
  rfl

end InverseMomentModel

/-- The precise normalized assertion available in a strict lower dimension.
The single constant is selected before the filtration and all random model data. -/
def NormalizedInverseAssertion {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (d : ℕ) (K c p C₂ Cₛ C : ℝ) : Prop :=
  ∀ (F : Filtration ℕ mΩ) (M : InverseMomentModel μ F d K c p C₂ Cₛ),
    positiveConditionalMoment (F 0) μ M.normalizedMaximum ≤ᵐ[μ] fun _ => ENNReal.ofReal C

/-- The original strong dimension induction hypothesis, not an assumed restart estimate. -/
def InverseMomentBelow (ambient : ℕ) (p C₂ Cₛ : ℝ) : Prop :=
  ∀ d < ambient, ∀ K c : ℝ, 1 ≤ K → 0 < c → c ≤ 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ], NormalizedInverseAssertion μ d K c p C₂ Cₛ C

theorem restart_from_dimension_induction {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ambient d : ℕ) (hd : d < ambient)
    (K c p C₂ Cₛ : ℝ) (hK : 1 ≤ K) (hc : 0 < c) (hc1 : c ≤ 1)
    (ih : InverseMomentBelow.{u} ambient p C₂ Cₛ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Filtration ℕ mΩ)
      (M : InverseMomentModel μ F d K c p C₂ Cₛ) (r : ℕ),
      positiveConditionalMoment (F r) μ (M.futureMaximum r) ≤ᵐ[μ]
        fun _ => ENNReal.ofReal C := by
  obtain ⟨C,hC,hbound⟩ := ih d hd K (c/K) hK
    (restart_constant_range K c hK hc hc1).1 (restart_constant_range K c hK hc hc1).2
  refine ⟨C,hC,fun F M r => ?_⟩
  have h := @hbound Ω mΩ μ inferInstance (restartedFiltration F r) (M.restart hK hc r)
  simpa only [restartedFiltration, Nat.add_zero, M.restart_maximum hK hc r] using h


namespace InverseMomentModel
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {F : Filtration ℕ mΩ} {d : ℕ} {K c p C₂ Cₛ : ℝ}

theorem information_measurable (M : InverseMomentModel μ F d K c p C₂ Cₛ) (n : ℕ) :
    Measurable (M.information n) :=
  information_prefix_measurable M.prior M.actual (M.prior_measurable.mono (F.le 0) le_rfl)
    (fun j => (M.actual_measurable j).mono (F.le j) le_rfl) n

theorem future_maximum_measurable (M : InverseMomentModel μ F d K c p C₂ Cₛ) (r : ℕ) :
    Measurable (M.futureMaximum r) := by
  apply Measurable.iSup
  intro n
  have hI := (measurable_matrix_inverse d).comp (M.information_measurable (r+n))
  have hN := ((M.martingale.stronglyMeasurable (r+n)).measurable.mono (F.le (r+n)) le_rfl).sub
    ((M.martingale.stronglyMeasurable r).measurable.mono (F.le r) le_rfl)
  have hS := matrix_sqrt_measurable (M.information r) (M.information_measurable r)
    (fun ω => (information_prefix_positive _ (M.prior_positive ω) _
      (fun j => M.actual_positive j ω) r).posSemidef)
  exact ((euclidean_norm_measurable _ (measurable_matrix_mulVec d _ _ hS
    (measurable_matrix_mulVec d _ _ hI hN))).pow_const p).ennreal_ofReal

/-- The suffix parameter n really ranges over every source time t >= r. -/
theorem future_maximum_source_indices (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (r : ℕ) (ω : Ω) :
    M.futureMaximum r ω = ⨆ t : {t : ℕ // r ≤ t}, ENNReal.ofReal
      (‖WithLp.toLp 2 (CFC.sqrt (M.information r ω) *ᵥ
        ((M.information t.val ω)⁻¹ *ᵥ (M.score t.val ω - M.score r ω)))‖ ^ p) := by
  apply le_antisymm
  · apply iSup_le
    intro n
    exact le_iSup_of_le ⟨r+n,Nat.le_add_right r n⟩ le_rfl
  · apply iSup_le
    intro t
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le t.property
    exact le_iSup_of_le n (by rw [hn])

end InverseMomentModel

/-- Paste deterministic conditional estimates at a finite initially known random time.
No martingale at an unbounded random time and no global moment at that time is assumed. -/
theorem positive_moment_random_initial_time {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (τ : Ω → ℕ) (hτ : Measurable[F 0] τ) (X : ℕ → Ω → ℝ≥0∞)
    (hX : ∀ n, Measurable (X n)) (C : ℝ≥0∞)
    (hbound : ∀ n, positiveConditionalMoment (F n) μ (X n) ≤ᵐ[μ] fun _ => C) :
    ∃ hstop : IsStoppingTime F τ,
      positiveConditionalMoment hstop.measurableSpace μ (fun ω => X (τ ω) ω) ≤ᵐ[μ]
        fun _ => C := by
  have hstop : IsStoppingTime F τ := isStoppingTime_of_measurableSet_eq fun n =>
    F.mono (Nat.zero_le n) _ (hτ (measurableSet_singleton n))
  refine ⟨hstop,?_⟩
  apply positive_moment_le_of_integrals hstop.measurableSpace μ hstop.measurableSpace_le
    _ _ (measurable_natural_selection X hX τ (hτ.mono (F.le 0) le_rfl)) measurable_const
  intro S hS
  let Sn : ℕ → Set Ω := fun n => S ∩ {ω | τ ω = n}
  have hSm (n : ℕ) : MeasurableSet[F n] (Sn n) :=
    (hstop.measurableSet_inter_eq_iff S n).mp (hS.inter (hstop.measurableSet_eq' n))
  have hSa (n : ℕ) : MeasurableSet (Sn n) := F.le n _ (hSm n)
  have hdis : Pairwise (fun i j => Disjoint (Sn i) (Sn j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hij (hi.2.symm.trans hj.2)
  have hcover : S = ⋃ n : ℕ, Sn n := by
    ext ω
    simp only [Sn, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hs; exact ⟨τ ω,hs,rfl⟩
    · rintro ⟨n,hs,_⟩; exact hs
  rw [hcover, lintegral_iUnion hSa hdis, lintegral_iUnion hSa hdis]
  apply ENNReal.tsum_le_tsum
  intro n
  calc
    (∫⁻ ω in Sn n, X (τ ω) ω ∂μ) = ∫⁻ ω in Sn n, X n ω ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (hSa n)] with ω hω
      rw [hω.2]
    _ = ∫⁻ ω in Sn n, positiveConditionalMoment (F n) μ (X n) ω ∂μ :=
      (positive_moment_set_integral (F n) μ (F.le n) (X n) (hX n) (Sn n) (hSm n)).symm
    _ ≤ ∫⁻ ω in Sn n, C ∂μ := lintegral_mono_ae (ae_restrict_of_ae (hbound n))

/-- Original D.7, including an arbitrary finite F0-known random restart time,
proved as the strict lower-dimensional induction application stated in the source. -/
theorem restart_random_time_from_dimension_induction {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ambient d : ℕ) (hd : d < ambient)
    (K c p C₂ Cₛ : ℝ) (hK : 1 ≤ K) (hc : 0 < c) (hc1 : c ≤ 1)
    (ih : InverseMomentBelow.{u} ambient p C₂ Cₛ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Filtration ℕ mΩ)
      (M : InverseMomentModel μ F d K c p C₂ Cₛ) (τ : Ω → ℕ) (_ : Measurable[F 0] τ),
      ∃ hstop : IsStoppingTime F τ,
        positiveConditionalMoment hstop.measurableSpace μ
          (fun ω => M.futureMaximum (τ ω) ω) ≤ᵐ[μ] fun _ => ENNReal.ofReal C := by
  obtain ⟨C,hC,hbound⟩ := restart_from_dimension_induction μ ambient d hd K c p C₂ Cₛ hK hc hc1 ih
  refine ⟨C,hC,fun F M τ hτ => ?_⟩
  exact positive_moment_random_initial_time μ F τ hτ M.futureMaximum M.future_maximum_measurable
    (ENNReal.ofReal C) (hbound F M)


/-- The genuine inclusion matrix for a fixed coordinate subspace. -/
noncomputable def coordinateInclusion {d m : ℕ} (e : Fin d ↪ Fin m) : Matrix (Fin m) (Fin d) ℝ :=
  (1 : Mat m).submatrix id e

theorem coordinate_inclusion_projection {d m : ℕ} (e : Fin d ↪ Fin m) (x : Vec m) :
    (coordinateInclusion e)ᵀ *ᵥ x = fun i => x (e i) := by
  ext i
  simp [coordinateInclusion, Matrix.mulVec, dotProduct, Matrix.one_apply, Matrix.submatrix]

theorem coordinate_inclusion_gram {d m : ℕ} (e : Fin d ↪ Fin m) :
    (coordinateInclusion e)ᵀ * coordinateInclusion e = 1 := by
  ext i j
  simp [coordinateInclusion, Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix, e.injective.eq_iff, eq_comm]

theorem coordinate_inclusion_principal {d m : ℕ} (e : Fin d ↪ Fin m) (A : Mat m) :
    (coordinateInclusion e)ᵀ * A * coordinateInclusion e = A.submatrix e e := by
  ext i j
  simp [coordinateInclusion, Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix]

theorem coordinate_inclusion_pairing {d m : ℕ} (e : Fin d ↪ Fin m) (a : Vec d) (x : Vec m) :
    (coordinateInclusion e *ᵥ a) ⬝ᵥ x = a ⬝ᵥ (fun i => x (e i)) := by
  rw [← coordinate_inclusion_projection e x, dotProduct_mulVec, vecMul_transpose]

theorem coordinate_inclusion_energy {d m : ℕ} (e : Fin d ↪ Fin m) (A : Mat m) (x : Vec d) :
    x ⬝ᵥ (A.submatrix e e *ᵥ x) =
      (coordinateInclusion e *ᵥ x) ⬝ᵥ (A *ᵥ (coordinateInclusion e *ᵥ x)) := by
  rw [← coordinate_inclusion_principal e A, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]

theorem principal_positive_definite {d m : ℕ} (e : Fin d ↪ Fin m) (A : Mat m) (hA : A.PosDef) :
    (A.submatrix e e).PosDef := by
  refine ⟨hA.1.submatrix e, ?_⟩
  intro x hx
  have hne : coordinateInclusion e *ᵥ x ≠ 0 := by
    intro he
    have h := congrArg (fun y => (coordinateInclusion e)ᵀ *ᵥ y) he
    change (coordinateInclusion e)ᵀ *ᵥ (coordinateInclusion e *ᵥ x) = (coordinateInclusion e)ᵀ *ᵥ (0 : Vec m) at h
    rw [Matrix.mulVec_mulVec, coordinate_inclusion_gram, one_mulVec, mulVec_zero] at h
    exact hx h
  simpa only [star_trivial, ← coordinate_inclusion_energy e A x] using hA.2 _ hne

theorem principal_information_prefix {d m : ℕ} (e : Fin d ↪ Fin m)
    (A : Mat m) (H : ℕ → Mat m) (n : ℕ) :
    (informationPrefix A H n).submatrix e e =
      informationPrefix (A.submatrix e e) (fun j => (H j).submatrix e e) n := by
  ext i j
  simp [informationPrefix, Matrix.submatrix, Matrix.sum_apply]

theorem coordinate_subprocess_martingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d m : ℕ} {F : Filtration ℕ mΩ}
    {N : ℕ → Ω → Vec m} (hN : Martingale N F μ) (e : Fin d ↪ Fin m) :
    Martingale (fun n ω i => N n ω (e i)) F μ := by
  let T : Vec m →L[ℝ] Vec d := ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (e i))
  change Martingale (fun n ω => T (N n ω)) F μ
  refine ⟨fun n => T.continuous.comp_stronglyMeasurable (hN.adapted n), ?_⟩
  intro i j hij
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le i) (T.integrable_comp (hN.integrable j))
    (fun S _ _ => (T.integrable_comp (hN.integrable i)).integrableOn) _
    (T.continuous.comp_stronglyMeasurable (hN.adapted i)).aestronglyMeasurable
  intro S hS _
  rw [T.integral_comp_comm (hN.integrable i).restrict,
    T.integral_comp_comm (hN.integrable j).restrict]
  exact congrArg T (hN.setIntegral_eq hij hS)


theorem principal_matrix_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d m : ℕ}
    (e : Fin d ↪ Fin m) (A : Ω → Mat m) (hA : Measurable A) :
    Measurable (fun ω => (A ω).submatrix e e) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact (measurable_pi_apply (e j)).comp ((measurable_pi_apply (e i)).comp hA)

theorem coordinate_inclusion_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d m : ℕ}
    (e : Fin d ↪ Fin m) (a : Ω → Vec d) (ha : Measurable a) :
    Measurable (fun ω => coordinateInclusion e *ᵥ a ω) := by
  apply measurable_pi_lambda
  intro i
  change Measurable (fun ω => ∑ j : Fin d, coordinateInclusion e i j * a ω j)
  exact Finset.measurable_sum Finset.univ (fun j _ =>
    measurable_const.mul ((measurable_pi_apply j).comp ha))

namespace InverseMomentModel
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {F : Filtration ℕ mΩ} {d m : ℕ} {K c p C₂ Cₛ : ℝ}

/-- Actual principal matrices and coordinate score, not an independent substitute process. -/
noncomputable def principal (M : InverseMomentModel μ F m K c p C₂ Cₛ) (e : Fin d ↪ Fin m) :
    InverseMomentModel μ F d K c p C₂ Cₛ where
  prior := fun ω => (M.prior ω).submatrix e e
  known := fun n ω => (M.known n ω).submatrix e e
  actual := fun n ω => (M.actual n ω).submatrix e e
  score := fun n ω i => M.score n ω (e i)
  prior_measurable := principal_matrix_measurable (mΩ := F 0) e M.prior M.prior_measurable
  prior_positive := fun ω => principal_positive_definite e _ (M.prior_positive ω)
  known_measurable := fun n => principal_matrix_measurable (mΩ := F 0) e _ (M.known_measurable n)
  known_positive := fun n ω => (M.known_positive n ω).submatrix e
  actual_measurable := fun n => principal_matrix_measurable (mΩ := F n) e _ (M.actual_measurable n)
  actual_positive := fun n ω => (M.actual_positive n ω).submatrix e
  dominated := by
    intro n ω x
    simpa only [coordinate_inclusion_energy] using M.dominated n ω (coordinateInclusion e *ᵥ x)
  lower := by
    intro n ω x
    simpa only [← principal_information_prefix, coordinate_inclusion_energy] using
      M.lower n ω (coordinateInclusion e *ᵥ x)
  martingale := coordinate_subprocess_martingale M.martingale e
  zero := fun ω => by simp only [M.zero ω, Pi.zero_apply]; rfl
  second := by
    intro n a ha
    have hameas : Measurable[F n] (fun ω => coordinateInclusion e *ᵥ a ω) :=
      coordinate_inclusion_measurable (mΩ := F n) e a ha
    have h := M.second n _ hameas
    have hQ (ω : Ω) := (coordinate_inclusion_energy e (M.actual n ω) (a ω)).symm
    simpa only [hQ, coordinate_inclusion_pairing, Pi.sub_apply] using h
  high := by
    intro n a ha
    have hameas : Measurable[F n] (fun ω => coordinateInclusion e *ᵥ a ω) :=
      coordinate_inclusion_measurable (mΩ := F n) e a ha
    have h := M.high n _ hameas
    have hQ (ω : Ω) := (coordinate_inclusion_energy e (M.actual n ω) (a ω)).symm
    simpa only [hQ, coordinate_inclusion_pairing, Pi.sub_apply] using h

end InverseMomentModel


namespace InverseMomentModel
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {F : Filtration ℕ mΩ} {d m : ℕ} {K c p C₂ Cₛ : ℝ}

theorem principal_information (M : InverseMomentModel μ F m K c p C₂ Cₛ)
    (e : Fin d ↪ Fin m) (n : ℕ) (ω : Ω) :
    (M.principal e).information n ω = (M.information n ω).submatrix e e :=
  (principal_information_prefix e (M.prior ω) (fun j => M.actual j ω) n).symm

end InverseMomentModel

/-- Literal D.7 for the actual proper principal block of the original d-dimensional data.
Only the original strict dimension induction hypothesis is used. -/
theorem restart_principal_maximal (ambient d : ℕ) (hd : d < ambient)
    (K c p C₂ Cₛ : ℝ) (hK : 1 ≤ K) (hc : 0 < c) (hc1 : c ≤ 1)
    (ih : InverseMomentBelow.{u} ambient p C₂ Cₛ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
      (M : InverseMomentModel μ F ambient K c p C₂ Cₛ) (e : Fin d ↪ Fin ambient)
      (τ : Ω → ℕ) (_ : Measurable[F 0] τ), ∃ hstop : IsStoppingTime F τ,
      positiveConditionalMoment hstop.measurableSpace μ
        (fun ω => ⨆ t : {t : ℕ // τ ω ≤ t}, ENNReal.ofReal
          (‖WithLp.toLp 2 (CFC.sqrt ((M.information (τ ω) ω).submatrix e e) *ᵥ
            (((M.information t.val ω).submatrix e e)⁻¹ *ᵥ
              (fun i => M.score t.val ω (e i) - M.score (τ ω) ω (e i))))‖ ^ p)) ≤ᵐ[μ]
        fun _ => ENNReal.ofReal C := by
  obtain ⟨C,hC,hall⟩ := ih d hd K (c/K) hK
    (restart_constant_range K c hK hc hc1).1 (restart_constant_range K c hK hc hc1).2
  refine ⟨C,hC,?_⟩
  intro Ω mΩ μ inst F M e τ hτ
  have hfixed (r : ℕ) : positiveConditionalMoment (F r) μ
      ((M.principal e).futureMaximum r) ≤ᵐ[μ] fun _ => ENNReal.ofReal C := by
    have h := @hall Ω mΩ μ inst (restartedFiltration F r) ((M.principal e).restart hK hc r)
    simpa only [restartedFiltration, Nat.add_zero,
      InverseMomentModel.restart_maximum] using h
  obtain ⟨hstop,hbound⟩ := positive_moment_random_initial_time μ F τ hτ
    (M.principal e).futureMaximum (M.principal e).future_maximum_measurable
    (ENNReal.ofReal C) hfixed
  refine ⟨hstop,?_⟩
  have he : (fun ω => (M.principal e).futureMaximum (τ ω) ω) =
      (fun ω => ⨆ t : {t : ℕ // τ ω ≤ t}, ENNReal.ofReal
        (‖WithLp.toLp 2 (CFC.sqrt ((M.information (τ ω) ω).submatrix e e) *ᵥ
          (((M.information t.val ω).submatrix e e)⁻¹ *ᵥ
            (fun i => M.score t.val ω (e i) - M.score (τ ω) ω (e i))))‖ ^ p)) := by
    funext ω
    rw [InverseMomentModel.future_maximum_source_indices]
    apply iSup_congr
    intro t
    rw [InverseMomentModel.principal_information, InverseMomentModel.principal_information]
    rfl
  simpa only [he] using hbound

end Paper002.Moment
