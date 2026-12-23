import LegacyPaper002.SourceApplication
import LegacyPaper002.FirComparisonComplete

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology MatrixOrder

namespace Paper002.Moment.FirStoppedScore
universe u

noncomputable def retained {Ω : Type*} {d : ℕ} (S : Ω → WithTop ℕ)
    (v : ℕ → Ω → Vec d) (j : ℕ) (ω : Ω) : Vec d :=
  if (j : WithTop ℕ) < S ω then v j ω else 0

noncomputable def completedIncrement {Ω : Type*} {d : ℕ} (S : Ω → WithTop ℕ)
    (v : ℕ → Ω → Vec d) (H : ℕ → Ω → Mat d) (K : ℝ) (j : ℕ) (ω : Ω) : Mat d :=
  if (j : WithTop ℕ) < S ω then Matrix.vecMulVec (v j ω) (v j ω) else K • H j ω

theorem retained_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (F : Filtration ℕ mΩ) (S : Ω → WithTop ℕ) (v : ℕ → Ω → Vec d)
    (hS : ∀ n, MeasurableSet[F n] {ω | S ω ≤ (n : WithTop ℕ)})
    (hv : ∀ n, Measurable[F n] (v n)) (n : ℕ) :
    Measurable[F n] (retained S v n) := by
  have hkeep : MeasurableSet[F n] {ω | (n : WithTop ℕ) < S ω} := by
    simpa only [Set.compl_setOf, not_le] using (hS n).compl
  exact (hv n).piecewise hkeep measurable_const

theorem retained_coordinate_bound {Ω : Type*} {d : ℕ}
    (S : Ω → WithTop ℕ) (v : ℕ → Ω → Vec d) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ (n : ℕ) ω, (n : WithTop ℕ) < S ω → ‖WithLp.toLp 2 (v n ω)‖ ≤ B)
    (n : ℕ) (ω : Ω) (i : Fin d) : ‖retained S v n ω i‖ ≤ B := by
  unfold retained
  split_ifs with hn
  · rw [Real.norm_eq_abs]
    exact (euclidean_coordinate_abs_le (v n ω) i).trans (hbound n ω hn)
  · simpa only [Pi.zero_apply, norm_zero] using hB

theorem predictable_sum_martingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ} (F : Filtration ℕ mΩ)
    (v : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ)
    (hv : ∀ n, Measurable[F n] (v n))
    (hw : ∀ n, Measurable[F (n+1)] (w (n+1)))
    (hmean : ∀ n, μ[w (n+1) | F n] =ᵐ[μ] fun _ => 0)
    (s Ks : ℝ) (hs : 1 ≤ s)
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w (n+1) ω| ^ s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal Ks)
    (hvb : ∀ n i, ∃ B : ℝ, ∀ᵐ ω ∂μ, ‖v n ω i‖ ≤ B) :
    Martingale (predictableSum v w) F μ := by
  have hwi (n : ℕ) : Integrable (w (n+1)) μ := by
    have hLp := memLp_of_positive_power_bound (F n) μ (F.le n) (w (n+1))
      ((hw n).mono (F.le (n+1)) le_rfl) s Ks (by linarith) (hhigh n)
    exact hLp.integrable (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hs)
  apply coordinatewise_vector_martingale
  intro i
  exact predictable_coordinate_martingale F v w hv hw hwi hmean i (fun n => hvb n i)

theorem predictable_direction_high {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ} (F : Filtration ℕ mΩ)
    (v : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ)
    (hv : ∀ n, Measurable[F n] (v n))
    (hw : ∀ n, Measurable[F (n+1)] (w (n+1)))
    (s Ks : ℝ) (hs : 0 < s)
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w (n+1) ω| ^ s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal Ks)
    (n : ℕ) (a : Ω → Vec d) (ha : Measurable[F n] a) :
    positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|a ω ⬝ᵥ
        (predictableSum v w (n+1) ω - predictableSum v w n ω)| ^ s)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (Ks *
        (a ω ⬝ᵥ (Matrix.vecMulVec (v n ω) (v n ω) *ᵥ a ω)) ^ (s/2)) := by
  have hcoef : Measurable[F n] (fun ω => |a ω ⬝ᵥ v n ω| ^ s) :=
    (continuous_abs.measurable.comp
      (@measurable_dot_product Ω (F n) d a (v n) ha (hv n))).pow_const s
  have hnoise : Measurable (fun ω => ENNReal.ofReal (|w (n+1) ω| ^ s)) :=
    ((continuous_abs.measurable.comp ((hw n).mono (F.le (n+1)) le_rfl)).pow_const s).ennreal_ofReal
  have he : (fun ω => ENNReal.ofReal (|a ω ⬝ᵥ
      (predictableSum v w (n+1) ω - predictableSum v w n ω)| ^ s)) =
      fun ω => ENNReal.ofReal (|a ω ⬝ᵥ v n ω| ^ s) *
        ENNReal.ofReal (|w (n+1) ω| ^ s) := by
    funext ω
    rw [predictable_sum_increment, dotProduct_smul]
    simp only [smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), mul_comm]
  rw [he]
  have hpull := positive_moment_pullout (F n) μ (F.le n)
    (fun ω => ENNReal.ofReal (|w (n+1) ω| ^ s))
    (fun ω => ENNReal.ofReal (|a ω ⬝ᵥ v n ω| ^ s)) hnoise hcoef.ennreal_ofReal
  filter_upwards [hpull, hhigh n] with ω hpull hhigh
  rw [hpull]
  apply (mul_le_mul_left' hhigh _).trans_eq
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), outer_quadratic]
  congr 1
  have hepow : (a ω ⬝ᵥ v n ω) ^ 2 = |a ω ⬝ᵥ v n ω| ^ 2 := (sq_abs _).symm
  rw [hepow, ← Real.rpow_natCast_mul (abs_nonneg _) 2 (s/2)]
  have hsimp : (2 : ℝ) * (s/2) = s := by ring
  norm_num only [Nat.cast_ofNat]
  rw [hsimp]
  ring

theorem completed_increment_positive {Ω : Type*} {d : ℕ}
    (S : Ω → WithTop ℕ) (v : ℕ → Ω → Vec d) (H : ℕ → Ω → Mat d)
    (K : ℝ) (hK : 0 ≤ K) (hH : ∀ n ω, (H n ω).PosSemidef) (n : ℕ) (ω : Ω) :
    (completedIncrement S v H K n ω).PosSemidef := by
  unfold completedIncrement
  split_ifs
  · exact outer_positive _
  · exact (hH n ω).smul hK

theorem retained_outer_below_completed {Ω : Type*} {d : ℕ}
    (S : Ω → WithTop ℕ) (v : ℕ → Ω → Vec d) (H : ℕ → Ω → Mat d)
    (K : ℝ) (hK : 0 ≤ K) (hH : ∀ n ω, (H n ω).PosSemidef)
    (n : ℕ) (ω : Ω) (a : Vec d) :
    a ⬝ᵥ (Matrix.vecMulVec (retained S v n ω) (retained S v n ω) *ᵥ a) ≤
      a ⬝ᵥ (completedIncrement S v H K n ω *ᵥ a) := by
  unfold retained completedIncrement
  split_ifs
  · rfl
  · simp only [vecMulVec_zero, zero_mulVec, dotProduct_zero]
    simpa only [star_trivial] using ((hH n ω).smul hK).2 a

theorem completed_increment_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (F : Filtration ℕ mΩ) (S : Ω → WithTop ℕ) (v : ℕ → Ω → Vec d)
    (H : ℕ → Ω → Mat d) (K : ℝ)
    (hS : ∀ n, MeasurableSet[F n] {ω | S ω ≤ (n : WithTop ℕ)})
    (hv : ∀ n, Measurable[F n] (v n)) (hH : ∀ n, Measurable[F 0] (H n)) (n : ℕ) :
    Measurable[F n] (completedIncrement S v H K n) := by
  have hkeep : MeasurableSet[F n] {ω | (n : WithTop ℕ) < S ω} := by
    simpa only [Set.compl_setOf, not_le] using (hS n).compl
  have ho : Measurable[F n] (fun ω => Matrix.vecMulVec (v n ω) (v n ω)) := by
    letI : MeasurableSpace Ω := F n
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    exact ((measurable_pi_apply i).comp (hv n)).mul ((measurable_pi_apply j).comp (hv n))
  exact ho.piecewise hkeep (((hH n).mono (F.mono (Nat.zero_le n)) le_rfl).const_smul K)

theorem next_le_stopping (S : WithTop ℕ) (n : ℕ) (h : (n : WithTop ℕ) < S) :
    ((n+1 : ℕ) : WithTop ℕ) ≤ S := by
  by_cases ht : S = ⊤
  · simp [ht]
  · have he := WithTop.coe_untop S ht
    rw [← he] at h ⊢
    exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp h))

theorem completed_information_before {Ω : Type*} {d : ℕ}
    (S : Ω → WithTop ℕ) (v : ℕ → Ω → Vec d) (H : ℕ → Ω → Mat d)
    (K : ℝ) (A₀ : Ω → Mat d) (n : ℕ) (ω : Ω) (hn : (n : WithTop ℕ) ≤ S ω) :
    informationPrefix (A₀ ω) (fun j => completedIncrement S v H K j ω) n =
      informationPrefix (A₀ ω) (fun j => Matrix.vecMulVec (v j ω) (v j ω)) n := by
  unfold informationPrefix
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjs : (j : WithTop ℕ) < S ω :=
    (WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hj)).trans_le hn
  simp only [completedIncrement, if_pos hjs]

theorem completed_information_lower {Ω : Type*} {d : ℕ}
    (S : Ω → WithTop ℕ) (v : ℕ → Ω → Vec d) (H : ℕ → Ω → Mat d)
    (K c : ℝ) (hKc : c ≤ K) (hH : ∀ n ω, (H n ω).PosSemidef)
    (A₀ : Ω → Mat d)
    (hlower : ∀ (n : ℕ) ω, (n : WithTop ℕ) ≤ S ω → ∀ x : Vec d,
      c * (x ⬝ᵥ (informationPrefix (A₀ ω) (fun j => H j ω) n *ᵥ x)) ≤
        x ⬝ᵥ (informationPrefix (A₀ ω) (fun j => Matrix.vecMulVec (v j ω) (v j ω)) n *ᵥ x)) :
    ∀ n ω (x : Vec d),
      c * (x ⬝ᵥ (informationPrefix (A₀ ω) (fun j => H j ω) n *ᵥ x)) ≤
        x ⬝ᵥ (informationPrefix (A₀ ω) (fun j => completedIncrement S v H K j ω) n *ᵥ x) := by
  intro n
  induction n with
  | zero =>
    intro ω x
    simpa only [informationPrefix, Finset.range_zero, Finset.sum_empty, add_zero] using
      hlower 0 ω (by simp) x
  | succ n ih =>
    intro ω x
    by_cases hn : (n : WithTop ℕ) < S ω
    · rw [completed_information_before S v H K A₀ (n+1) ω (next_le_stopping _ _ hn)]
      exact hlower (n+1) ω (next_le_stopping _ _ hn) x
    · have hq : 0 ≤ x ⬝ᵥ (H n ω *ᵥ x) := by
        simpa only [star_trivial] using (hH n ω).2 x
      have hi := ih ω x
      rw [information_prefix_quadratic, information_prefix_quadratic] at hi ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hD : x ⬝ᵥ (completedIncrement S v H K n ω *ᵥ x) = K * (x ⬝ᵥ (H n ω *ᵥ x)) := by
        simp only [completedIncrement, if_neg hn, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hD]
      nlinarith [mul_le_mul_of_nonneg_right hKc hq]

theorem completed_increment_upper {Ω : Type*} {d : ℕ}
    (S : Ω → WithTop ℕ) (v : ℕ → Ω → Vec d) (H : ℕ → Ω → Mat d) (K : ℝ)
    (hdom : ∀ (n : ℕ) ω, (n : WithTop ℕ) < S ω → ∀ x : Vec d,
      x ⬝ᵥ (Matrix.vecMulVec (v n ω) (v n ω) *ᵥ x) ≤ K * (x ⬝ᵥ (H n ω *ᵥ x))) :
    ∀ n ω (x : Vec d), x ⬝ᵥ (completedIncrement S v H K n ω *ᵥ x) ≤
      K * (x ⬝ᵥ (H n ω *ᵥ x)) := by
  intro n ω x
  unfold completedIncrement
  split_ifs with hn
  · exact hdom n ω hn x
  · simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, le_refl]

noncomputable def maximum {Ω : Type*} {d : ℕ}
    (S : Ω → WithTop ℕ) (v : ℕ → Ω → Vec d) (H : ℕ → Ω → Mat d)
    (K : ℝ) (A₀ : Ω → Mat d) (w : ℕ → Ω → ℝ) (s : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (‖WithLp.toLp 2
    ((informationPrefix (A₀ ω) (fun j => completedIncrement S v H K j ω) n)⁻¹ *ᵥ
      predictableSum (retained S v) w n ω)‖ ^ s)

theorem stopped_score_maximal (d : ℕ) (K c s Ks : ℝ)
    (hK : 1 ≤ K) (hc : 0 < c) (hs : 2 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
      (S : Ω → WithTop ℕ) (v : ℕ → Ω → Vec d) (H : ℕ → Ω → Mat d)
      (A₀ : Ω → Mat d) (w : ℕ → Ω → ℝ) (B : ℝ),
      Measurable[F 0] A₀ → (∀ ω, (A₀ ω).PosDef) →
      (∀ n, Measurable[F 0] (H n)) → (∀ n ω, (H n ω).PosSemidef) →
      (∀ n, Measurable[F n] (v n)) →
      (∀ n, MeasurableSet[F n] {ω | S ω ≤ (n : WithTop ℕ)}) →
      0 ≤ B → (∀ (n : ℕ) ω, (n : WithTop ℕ) < S ω → ‖WithLp.toLp 2 (v n ω)‖ ≤ B) →
      (∀ n, Measurable[F (n+1)] (w (n+1))) →
      (∀ n, μ[w (n+1) | F n] =ᵐ[μ] fun _ => 0) →
      (∀ n, positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal (|w (n+1) ω| ^ s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal Ks) →
      (∀ (n : ℕ) ω, (n : WithTop ℕ) < S ω → ∀ x : Vec d,
        x ⬝ᵥ (Matrix.vecMulVec (v n ω) (v n ω) *ᵥ x) ≤ K * (x ⬝ᵥ (H n ω *ᵥ x))) →
      (∀ (n : ℕ) ω, (n : WithTop ℕ) ≤ S ω → ∀ x : Vec d,
        c * (x ⬝ᵥ (informationPrefix (A₀ ω) (fun j => H j ω) n *ᵥ x)) ≤
          x ⬝ᵥ (informationPrefix (A₀ ω) (fun j => Matrix.vecMulVec (v j ω) (v j ω)) n *ᵥ x)) →
      ∀ L : ℝ, 0 < L → (∀ ω, quadraticLower L (A₀ ω)) →
        positiveConditionalMoment (F 0) μ (maximum S v H K A₀ w s) ≤ᵐ[μ]
          fun _ => ENNReal.ofReal (C * L ^ (-s/2)) := by
  have hcmin : 0 < min c 1 := lt_min hc zero_lt_one
  obtain ⟨C, hC, hmax⟩ := SourceApplication.original_fir_maximal.{u}
    d K (min c 1) s (max Ks 0) hK hcmin hs
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ μ inst F S v H A₀ w B hA₀ hApos hH hHpos hv hS hB hvB hw hmean hnoise hdom hlower L hL hAlower
  have hK0 : 0 ≤ K := le_trans zero_le_one hK
  have hret := retained_measurable F S v hS hv
  have hnoise' (n : ℕ) : positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w (n+1) ω| ^ s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal (max Ks 0) :=
    (hnoise n).trans (Eventually.of_forall (fun _ => ENNReal.ofReal_le_ofReal (le_max_left Ks 0)))
  have hN : Martingale (predictableSum (retained S v) w) F μ := by
    apply predictable_sum_martingale F (retained S v) w hret hw hmean s Ks (by linarith) hnoise
    intro n i
    exact ⟨B, ae_of_all μ (fun ω => retained_coordinate_bound S v B hB hvB n ω i)⟩
  have hlow : ∀ (n : ℕ) ω, (n : WithTop ℕ) ≤ S ω → ∀ x : Vec d,
      min c 1 * (x ⬝ᵥ (informationPrefix (A₀ ω) (fun j => H j ω) n *ᵥ x)) ≤
        x ⬝ᵥ (informationPrefix (A₀ ω) (fun j => Matrix.vecMulVec (v j ω) (v j ω)) n *ᵥ x) := by
    intro n ω hn x
    apply le_trans _ (hlower n ω hn x)
    apply mul_le_mul_of_nonneg_right (min_le_left c 1)
    simpa only [star_trivial] using
      (information_prefix_positive _ (hApos ω) _ (fun j => hHpos j ω) n).posSemidef.2 x
  have hdir (n : ℕ) (a : Ω → Vec d) (ha : Measurable[F n] a) :
      positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal (|a ω ⬝ᵥ
          (predictableSum (retained S v) w (n+1) ω - predictableSum (retained S v) w n ω)| ^ s)) ≤ᵐ[μ]
        fun ω => ENNReal.ofReal (max Ks 0 *
          (a ω ⬝ᵥ (completedIncrement S v H K n ω *ᵥ a ω)) ^ (s/2)) := by
    have hh := predictable_direction_high F (retained S v) w hret hw s (max Ks 0)
      (by linarith) hnoise' n a ha
    filter_upwards [hh] with ω hω
    apply hω.trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (le_max_right Ks 0)
    apply Real.rpow_le_rpow
    · simpa only [star_trivial] using (outer_positive (retained S v n ω)).2 (a ω)
    · exact retained_outer_below_completed S v H K hK0 hHpos n ω (a ω)
    · linarith
  have h := @hmax Ω mΩ μ inst F A₀ H (completedIncrement S v H K)
    (predictableSum (retained S v) w) hA₀ hApos hH hHpos
    (completed_increment_measurable F S v H K hS hv hH)
    (completed_increment_positive S v H K hK0 hHpos)
    (completed_increment_upper S v H K hdom)
    (completed_information_lower S v H K (min c 1)
      ((min_le_right c 1).trans hK) hHpos A₀ hlow) hN
    (fun ω => by simp only [predictableSum, Finset.range_zero, Finset.sum_empty]) hdir
  exact h.2 L hL hAlower

theorem conditional_process_maximal_markov {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {d : ℕ} (U : ℕ → Ω → Vec d) (hU : ∀ n, Measurable (U n))
    (s δ C : ℝ) (hs : 0 < s) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hbound : positiveConditionalMoment m μ
      (fun ω => ⨆ n : ℕ, ENNReal.ofReal (‖WithLp.toLp 2 (U n ω)‖ ^ s)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal C) :
    μ[({ω | ∃ n, δ ≤ ‖WithLp.toLp 2 (U n ω)‖}).indicator (fun _ => (1 : ℝ)) | m] ≤ᵐ[μ]
      fun _ => C / δ ^ s := by
  let Y : Ω → ℝ≥0∞ := fun ω => ⨆ n : ℕ, ENNReal.ofReal (‖WithLp.toLp 2 (U n ω)‖ ^ s)
  let E : Set Ω := {ω | ∃ n, δ ≤ ‖WithLp.toLp 2 (U n ω)‖}
  let T : Set Ω := Y ⁻¹' Set.Ici (ENNReal.ofReal (δ ^ s))
  have hY : Measurable Y := Measurable.iSup fun n =>
    ((euclidean_norm_measurable _ (hU n)).pow_const s).ennreal_ofReal
  have hE : MeasurableSet E := by
    change MeasurableSet {ω | ∃ n, δ ≤ ‖WithLp.toLp 2 (U n ω)‖}
    simp only [Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_le measurable_const
      (euclidean_norm_measurable _ (hU n))
  have hT : MeasurableSet T := hY measurableSet_Ici
  have hsub : E ⊆ T := by
    rintro ω ⟨n, hn⟩
    apply (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hδ.le hn hs.le)).trans
    exact le_iSup (fun n => ENNReal.ofReal (‖WithLp.toLp 2 (U n ω)‖ ^ s)) n
  have hind : E.indicator (fun _ => (1 : ℝ)) ≤ T.indicator (fun _ => (1 : ℝ)) := by
    intro ω
    by_cases hω : ω ∈ E
    · simp only [Set.indicator_of_mem hω, Set.indicator_of_mem (hsub hω), le_refl]
    · rw [Set.indicator_of_notMem hω]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hmono := condExp_mono (μ := μ) (m := m)
    ((integrable_const (1 : ℝ)).indicator hE) ((integrable_const (1 : ℝ)).indicator hT)
    (ae_of_all μ hind)
  have he := positive_law_tail m μ hm Y hY (ENNReal.ofReal (δ ^ s))
  filter_upwards [hmono, he, hbound] with ω hmono he hbound
  apply hmono.trans
  rw [← he]
  exact positive_conditional_markov m μ Y ω (δ ^ s) C
    (Real.rpow_pos_of_pos hδ s) hC hbound

theorem completed_inverse_score_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ} (F : Filtration ℕ mΩ)
    (S : Ω → WithTop ℕ) (v : ℕ → Ω → Vec d) (H : ℕ → Ω → Mat d)
    (K : ℝ) (A₀ : Ω → Mat d) (w : ℕ → Ω → ℝ)
    (hA₀ : Measurable[F 0] A₀) (hH : ∀ n, Measurable[F 0] (H n))
    (hv : ∀ n, Measurable[F n] (v n))
    (hS : ∀ n, MeasurableSet[F n] {ω | S ω ≤ (n : WithTop ℕ)})
    (hw : ∀ n, Measurable[F (n+1)] (w (n+1))) (n : ℕ) :
    Measurable (fun ω => (informationPrefix (A₀ ω)
      (fun j => completedIncrement S v H K j ω) n)⁻¹ *ᵥ predictableSum (retained S v) w n ω) := by
  have hI := information_prefix_measurable A₀ (completedIncrement S v H K)
    (hA₀.mono (F.le 0) le_rfl)
    (fun j => (completed_increment_measurable F S v H K hS hv hH j).mono (F.le j) le_rfl) n
  have hN : Measurable (predictableSum (retained S v) w n) := by
    have h := Finset.measurable_sum (Finset.range n) (fun j _ =>
      ((hw j).mono (F.le (j+1)) le_rfl).smul
        ((retained_measurable F S v hS hv j).mono (F.le j) le_rfl))
    simpa only [predictableSum, Finset.sum_apply] using h
  exact measurable_matrix_mulVec d _ _ ((measurable_matrix_inverse d).comp hI) hN

theorem fir_actual_normal_equation (q : ℕ) (b : Vec (q+1))
    (s₀ : ClosedState 0 q) (hS : s₀.1.2.PosDef) (r w : ℕ → ℝ) (n : ℕ) :
    let truth := Fin.append (fun i : Fin 0 => Fin.elim0 i) b
    let run := fun n => closedRun 0 q truth s₀ r w n
    firActualInformation q (run n) *ᵥ (firActualParameter q (run n) - b) =
      firActualInformation q s₀ *ᵥ (firActualParameter q s₀ - b) +
        ∑ j ∈ Finset.range n, w j • firActualRegressor q (run j) (r j) := by
  intro truth run
  have h := closed_normal_equation 0 q truth s₀ hS r w n
  ext i
  have hi := congrFun h (Fin.natAdd 0 i)
  simpa only [firActualInformation, firActualParameter, firActualRegressor,
    Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_zero, zero_add,
    Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Fin.append_right, truth, run] using hi

theorem retained_score_before {Ω : Type*} {d : ℕ} (S : Ω → WithTop ℕ)
    (v : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (hn : (n : WithTop ℕ) ≤ S ω) :
    predictableSum (retained S v) w n ω = predictableSum v w n ω := by
  unfold predictableSum
  apply Finset.sum_congr rfl
  intro j hj
  have hjs : (j : WithTop ℕ) < S ω :=
    (WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hj)).trans_le hn
  simp only [retained, if_pos hjs]

theorem comparison_with_radius {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (D : FirFilterData b hB) :
    ∃ δ ρ c κ Kout : ℝ, 0 < δ ∧ δ ≤ D.radius ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < c ∧ c ≤ 1/2 ∧
      0 ≤ κ ∧ κ < 1 ∧ 1 ≤ Kout ∧
    ∀ M Y s Km : ℝ, 0 ≤ M → 0 ≤ Y → 2 < s → s < 3 → 0 ≤ Km →
      ∃ C Dt L₀ : ℝ, 0 ≤ C ∧ 0 < Dt ∧ 0 < L₀ ∧ Dt ≤ L₀ ∧
        FirComparisonStatement.{u} b δ ρ c κ Kout M Y s Km C Dt L₀ := by
  obtain ⟨δ,ρ,c,κ,hδ,hδD,hρ,hρ1,hc,hc1,hcr,hκ,hκ1,hκD,hsmall⟩ := fir_comparison_parameters b hB D
  have hρ0 : 0 < ρ := (sq_nonneg D.decay).trans_lt hρ
  let W := D.coefficientC^2/(1-D.decay^2/ρ)
  have hW : 0 ≤ W := div_nonneg (sq_nonneg _) (sub_nonneg.mpr ((div_le_one hρ0).mpr hρ.le))
  let Kout := 2*(W+1)
  have hKout : 1 ≤ Kout := by dsimp [Kout];linarith
  refine ⟨δ,ρ,c,κ,Kout,hδ,hδD,hρ0,hρ1,hc,by linarith,hκ,hκ1,hKout,?_⟩
  intro M Y s Km hM hY hs hs3 hKm
  obtain ⟨ha,ha2,_,_,_,_,_⟩ := noise_exponent_properties s hs hs3
  obtain ⟨C,Dt₀,L₁,hC,hDt₀,hL₁,hDtL₁,hDet⟩ := fir_uniform_comparison b hB D δ ρ c κ M Y (noiseExponent s)
    hδ hδD hρ hρ1 hc hc1 hcr hκ hκ1 hκD hsmall hM hY ha ha2
  let Dt := 1+((q+1:ℕ)*(Y*(∑' k, |PowerSeries.coeff k (Polynomial.ofFn (q+1) b : PowerSeries ℝ)⁻¹|))^2)/(1-ρ)
  have hd : 0 < 1-ρ := sub_pos.mpr hρ1
  have hDt : 0 < Dt := by dsimp [Dt];positivity
  let L₀ := max L₁ Dt
  refine ⟨C,Dt,L₀,hC,hDt,hL₁.trans_le (le_max_left _ _),le_max_right _ _,?_⟩
  intro L hL Ω mΩ μ hμ F s₀ hs₀ r w hr hw hrb hI₀ hlower hhist henergy hwi hmom truth run H lev ζ Hstar Tw Tθ S
  have hL1 : L₁ ≤ L := (le_max_left _ _).trans hL
  have hDtL : Dt ≤ L := (le_max_right _ _).trans hL
  have hLpos : 0 < L := hL₁.trans_le hL1
  have hpoint (ω : Ω) := hDet L hL1 (s₀ ω) (hI₀ ω) (hlower ω) (hhist ω)
    (initial_parameter_distance b δ L hδ.le hLpos (s₀ ω) (hlower ω) (henergy ω))
    (fun j => r j ω) (fun j => w j ω) (fun j => hrb j ω)
  have hψm (n : ℕ) : Measurable[F 0] (fun ω => firKnownRegressor (Polynomial.ofFn (q+1) b) (fun j => r j ω) (q+1) n) :=
    fir_known_regressor_measurable (F 0) _ r hr _ n
  have hHm (n : ℕ) : Measurable[F 0] (H n) := fir_profile_measurable (F 0) ρ _ hψm n
  have hIm : Measurable[F 0] (fun ω => firActualInformation q (s₀ ω)) :=
    @fir_actual_information_measurable Ω (F 0) q s₀ hs₀
  have hlevm (n : ℕ) : Measurable[F 0] (lev n) := @trace_inverse_product_measurable Ω (F 0) (q+1) _ _
    (@information_prefix_measurable Ω (F 0) (q+1) _ H hIm hHm n) (hHm n)
  have hζm (n : ℕ) : Measurable[F 0] (ζ n) := @known_error_measurable Ω (F 0) κ C (1-noiseExponent s) lev hlevm n
  have hHmstar (n : ℕ) : Measurable[F 0] (Hstar n) := @known_majorant_measurable Ω (F 0) (q+1) H ζ hHm hζm n
  have htrace (n : ℕ) (ω : Ω) : Matrix.trace (H n ω) ≤ Dt :=
    (fir_actual_profile_trace (Polynomial.ofFn (q+1) b) (fun j => r j ω) Y ρ hY hρ0.le hρ1 hB (fun j => hrb j ω) (q+1) n).trans (by dsimp [Dt];linarith)
  refine ⟨hHmstar,fun n ω => (hpoint ω).1 n,noise_time_measurable_prefix F lev w (noiseExponent s) hlevm hw,?_,?_,?_,?_⟩
  · exact parameter_time_measurable_prefix F b δ run (closed_run_initial_adapted F 0 q truth s₀ hs₀ r w hr hw)
  · exact known_noise_stop_probability μ F _ H hIm hHm (fun ω => fir_actual_information_positive q (s₀ ω) (hI₀ ω))
      (fun n ω => fir_profile_positive ρ _ hρ0.le n) w s Km Dt L hs hs3 hKm hDt hDtL hlower htrace hw hwi hmom
  · intro n ω hn x
    exact (hpoint ω).2.1 n hn x
  · intro n ω hn x
    exact (hpoint ω).2.2 n hn x

theorem first_failure_attained (P : ℕ → Prop) (h : firstFailure P < ⊤) :
    ∃ n : ℕ, firstFailure P = (n : WithTop ℕ) ∧ P n := by
  classical
  have hp : ∃ n, P n := (first_failure_finite P).1 h
  refine ⟨Nat.find hp, ?_, Nat.find_spec hp⟩
  simp only [firstFailure, dif_pos hp]

theorem stopping_finite_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (T : Ω → WithTop ℕ)
    (hT : ∀ n, MeasurableSet[F n] {ω | T ω ≤ (n : WithTop ℕ)}) :
    MeasurableSet {ω | T ω < ⊤} := by
  have he : {ω | T ω < ⊤} = ⋃ n : ℕ, {ω | T ω ≤ (n : WithTop ℕ)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨(T ω).untop (ne_of_lt h), le_of_eq (WithTop.coe_untop (T ω) (ne_of_lt h)).symm⟩
    · rintro ⟨n, hn⟩
      exact hn.trans_lt (WithTop.coe_lt_top n)
  rw [he]
  exact MeasurableSet.iUnion fun n => F.le n _ (hT n)

theorem first_exit_requires_completed_score {Ω : Type*} {d : ℕ}
    (A₀ : Ω → Mat d) (v : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ)
    (e₀ : Ω → Vec d) (e : ℕ → Ω → Vec d) (H : ℕ → Ω → Mat d)
    (K L δ : ℝ) (hL : 0 < L) (hδ : 0 < δ)
    (hA : ∀ ω, (A₀ ω).PosDef)
    (hAlower : ∀ ω, quadraticLower L (A₀ ω))
    (hprior : ∀ ω, (e₀ ω ⬝ᵥ (A₀ ω *ᵥ e₀ ω)) / L ≤ δ ^ 2 / 16)
    (hnormal : ∀ n ω,
      informationPrefix (A₀ ω) (fun j => Matrix.vecMulVec (v j ω) (v j ω)) n *ᵥ e n ω =
        A₀ ω *ᵥ e₀ ω + predictableSum v w n ω)
    (Tw : Ω → WithTop ℕ) :
    let Tθ := fun ω => firstFailure (fun n => δ ≤ ‖WithLp.toLp 2 (e n ω)‖)
    let S := fun ω => min (Tθ ω) (Tw ω)
    ∀ ω, Tθ ω < ⊤ → Tw ω < ⊤ ∨ ∃ n : ℕ,
      δ / 2 ≤ ‖WithLp.toLp 2
        ((informationPrefix (A₀ ω) (fun j => completedIncrement S v H K j ω) n)⁻¹ *ᵥ
          predictableSum (retained S v) w n ω)‖ := by
  intro Tθ S ω hθ
  by_cases hw : Tw ω < ⊤
  · exact Or.inl hw
  · apply Or.inr
    obtain ⟨n, hn, he⟩ := first_failure_attained
      (fun n => δ ≤ ‖WithLp.toLp 2 (e n ω)‖) hθ
    have hwtop : Tw ω = ⊤ := top_le_iff.mp (le_of_not_gt hw)
    have hns : (n : WithTop ℕ) ≤ S ω := by
      dsimp [S]
      change (n : WithTop ℕ) ≤ min (firstFailure (fun n => δ ≤ ‖WithLp.toLp 2 (e n ω)‖)) (Tw ω)
      rw [hn, hwtop, min_eq_left le_top]
    refine ⟨n, ?_⟩
    by_contra hbad
    have hsmall : ‖WithLp.toLp 2
        ((informationPrefix (A₀ ω) (fun j => completedIncrement S v H K j ω) n)⁻¹ *ᵥ
          predictableSum (retained S v) w n ω)‖ < δ / 2 := lt_of_not_ge hbad
    rw [completed_information_before S v H K A₀ n ω hns, retained_score_before S v w n ω hns] at hsmall
    have hI := information_prefix_positive (A₀ ω) (hA ω)
      (fun j => Matrix.vecMulVec (v j ω) (v j ω)) (fun j => outer_positive _) n
    have hmono (x : Vec d) : x ⬝ᵥ (A₀ ω *ᵥ x) ≤
        x ⬝ᵥ (informationPrefix (A₀ ω) (fun j => Matrix.vecMulVec (v j ω) (v j ω)) n *ᵥ x) := by
      rw [information_prefix_quadratic]
      apply le_add_of_nonneg_right
      exact Finset.sum_nonneg fun j _ => by
        simpa only [star_trivial] using (outer_positive (v j ω)).2 x
    exact (not_lt_of_ge he) (normal_equation_no_exit (A₀ ω)
      (informationPrefix (A₀ ω) (fun j => Matrix.vecMulVec (v j ω) (v j ω)) n)
      (e₀ ω) (e n ω) (predictableSum v w n ω) L δ (hA ω) hI hL hδ hmono
      (fun x => by simpa only [quadraticLower, coordinateSquare, dotProduct, pow_two] using hAlower ω x)
      (hprior ω) (hnormal n ω) hsmall)

theorem conditional_event_split {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (E A B : Set Ω) (hE : MeasurableSet E) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hsub : E ⊆ A ∪ B) :
    μ[E.indicator (fun _ => (1 : ℝ)) | m] ≤ᵐ[μ]
      fun ω => (μ[A.indicator (fun _ => (1 : ℝ)) | m]) ω +
        (μ[B.indicator (fun _ => (1 : ℝ)) | m]) ω := by
  have hpoint : E.indicator (fun _ => (1 : ℝ)) ≤
      A.indicator (fun _ => (1 : ℝ)) + B.indicator (fun _ => (1 : ℝ)) := by
    intro ω
    by_cases he : ω ∈ E
    · rcases hsub he with ha | hb
      · rw [Set.indicator_of_mem he]
        change 1 ≤ A.indicator (fun _ => (1 : ℝ)) ω + B.indicator (fun _ => (1 : ℝ)) ω
        rw [Set.indicator_of_mem ha]
        exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
      · rw [Set.indicator_of_mem he]
        change 1 ≤ A.indicator (fun _ => (1 : ℝ)) ω + B.indicator (fun _ => (1 : ℝ)) ω
        rw [Set.indicator_of_mem hb]
        exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    · rw [Set.indicator_of_notMem he]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  have hmono := condExp_mono (μ := μ) (m := m)
    ((integrable_const (1 : ℝ)).indicator hE)
    (((integrable_const (1 : ℝ)).indicator hA).add ((integrable_const (1 : ℝ)).indicator hB))
    (ae_of_all μ hpoint)
  have hadd := condExp_add (μ := μ) ((integrable_const (1 : ℝ)).indicator hA)
    ((integrable_const (1 : ℝ)).indicator hB) m
  filter_upwards [hmono, hadd] with ω hmono hadd
  simpa only [hadd, Pi.add_apply] using hmono


end Paper002.Moment.FirStoppedScore
