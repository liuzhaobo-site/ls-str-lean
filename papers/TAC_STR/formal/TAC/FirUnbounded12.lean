import TAC.Max12
import LegacyPaper002.TraceJensen
import LegacyPaper002.DyadicMoment

open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open Paper002.Moment.FirStoppedScore
open scoped ENNReal ProbabilityTheory Topology MatrixOrder
namespace TAC.Fir12
universe u
set_option maxHeartbeats 2600000

-- main.tex 710–715, eq:maxnormal. Truncate the horizon, use the known
-- trace budget and pass to the increasing limit. No row bound is required.
theorem appendixB (d : ℕ) (s Ks δ ρ : ℝ) (hs : 2 < s) (hδ : 0 < δ)
    (hδ1 : √δ ≤ 1) (hsmall : 12*√δ ≤ 1-ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
      (S : Ω → WithTop ℕ) (v z : ℕ → Ω → Vec d) (H D : ℕ → Ω → Mat d)
      (A : Ω → Mat d) (w : ℕ → Ω → ℝ),
      Measurable[F 0] A → (∀ ω, (A ω).PosDef) →
      (∀ n, Measurable[F 0] (D n)) → (∀ n ω, (H n ω).PosSemidef) →
      (∀ n, Measurable[F n] (v n)) →
      (∀ n, MeasurableSet[F n] {ω | S ω ≤ (n : WithTop ℕ)}) →
      (∀ n, Measurable[F (n+1)] (w (n+1))) →
      (∀ n, μ[w (n+1) | F n] =ᵐ[μ] fun _ => 0) →
      (∀ n, positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal (|w (n+1) ω| ^ s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal Ks) →
      (∀ n ω, D n ω = vecMulVec (z n ω) (z n ω) + (3*√δ) • H n ω) →
      (∀ n ω x, (x ⬝ᵥ z n ω)^2 ≤ x ⬝ᵥ (H n ω *ᵥ x)) →
      (∀ (n : ℕ) ω, (n : WithTop ℕ) < S ω → ∀ x : Vec d,
        (x ⬝ᵥ (v n ω-z n ω))^2 ≤ δ*(x ⬝ᵥ (H n ω *ᵥ x))) →
      (∀ n ω x, (1-ρ)*(∑ j ∈ Finset.range n, x ⬝ᵥ (H j ω *ᵥ x)) ≤
        x ⬝ᵥ (informationPrefix (A ω) (fun j => D j ω) n *ᵥ x)) →
      ∀ j : ℕ,
        let P := fun ω => informationPrefix (A ω) (fun i => D i ω) j
        let U := fun n ω => (informationPrefix (A ω) (fun i => vecMulVec (v i ω) (v i ω)) n)⁻¹ *ᵥ
          predictableSum (retained S v) w n ω
        positiveConditionalMoment (F 0) μ
          (fun ω => ⨆ n : ℕ, if j ≤ n ∧ (n : WithTop ℕ) ≤ S ω then
            ENNReal.ofReal (‖WithLp.toLp 2 (CFC.sqrt (P ω) *ᵥ U n ω)‖ ^ s) else 0) ≤ᵐ[μ]
          fun _ => ENNReal.ofReal C := by

  obtain ⟨C,hC,hmax⟩ := maxnormal_random.{u} d s Ks δ ρ hs hδ hδ1 hsmall
  refine ⟨C,hC,?_⟩
  intro Ω mΩ μ inst F S v z H D A w hA hAp hDm hHp hv hS hw hmean
    hnoise hD hz hdev hb j P U
  let X := fun (k : ℕ) ω => ⨆ n : ℕ, if j ≤ n ∧ (n : WithTop ℕ) ≤ min (S ω) (k : WithTop ℕ) then
    ENNReal.ofReal (‖WithLp.toLp 2 (CFC.sqrt (P ω) *ᵥ U n ω)‖ ^ s) else 0
  have hP : Measurable P := information_prefix_measurable A D (hA.mono (F.le 0) le_rfl)
    (fun n => (hDm n).mono (F.le 0) le_rfl) j
  have hp (ω) : (P ω).PosDef :=
    information_prefix_positive _ (hAp ω) _ (fun i => by
      rw [hD]; exact (outer_positive _).add ((hHp i ω).smul (by positivity))) j
  have hU (n) : Measurable (U n) := by
    have hI := information_prefix_measurable A (fun i ω => vecMulVec (v i ω) (v i ω))
      (hA.mono (F.le 0) le_rfl) (fun i => by
        have hi := (hv i).mono (F.le i) le_rfl
        exact measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun y =>
          ((measurable_pi_apply x).comp hi).mul ((measurable_pi_apply y).comp hi)) n
    have hN : Measurable (predictableSum (retained S v) w n) := by
      have h := Finset.measurable_sum (Finset.range n) (fun i _ =>
        ((hw i).mono (F.le (i+1)) le_rfl).smul
          ((retained_measurable F S v hS hv i).mono (F.le i) le_rfl))
      simpa only [predictableSum, Finset.sum_apply] using h
    exact measurable_matrix_mulVec d _ _ ((measurable_matrix_inverse d).comp hI) hN
  have ht (k n : ℕ) : MeasurableSet[F n] {ω | min (S ω) (k : WithTop ℕ) ≤ (n : WithTop ℕ)} := by
    by_cases hk : k ≤ n
    · simp [hk]
    · simpa [min_le_iff,hk] using hS n
  have hX (k) : Measurable (X k) := by
    apply Measurable.iSup
    intro n
    have hg : MeasurableSet {ω | (n : WithTop ℕ) ≤ min (S ω) (k : WithTop ℕ)} := by
      cases n with
      | zero => simp
      | succ n =>
        convert ((F.le n) _ (ht k n)).compl using 1
        ext ω
        simp only [mem_setOf_eq,mem_compl_iff,not_le]
        exact ⟨fun h => lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)) h,
          next_le_stopping _ n⟩
    have hcj : MeasurableSet {ω : Ω | j ≤ n} := by
      by_cases h : j ≤ n <;> simp [h]
    exact Measurable.ite (hcj.inter hg)
      ((euclidean_norm_measurable _ (measurable_matrix_mulVec d _ _
       (matrix_sqrt_measurable P hP (fun ω => (hp ω).posSemidef))
       (hU n))).pow_const s).ennreal_ofReal measurable_const
  have hmono : Monotone X := by
    intro k l hkl ω
    apply iSup_mono
    intro n
    dsimp only
    by_cases hn : j ≤ n ∧ (n : WithTop ℕ) ≤ min (S ω) (k : WithTop ℕ)
    · have hnl := hn.2.trans (min_le_min_left (S ω) (WithTop.coe_le_coe.mpr hkl))
      have hz : (n : WithTop ℕ) ≤ min (S ω) (l : WithTop ℕ) := hnl
      simp [hn.1,hn.2,hz]
    rw [if_neg hn]
    exact bot_le
  have hbd (k) : positiveConditionalMoment (F 0) μ (X k) ≤ᵐ[μ] fun _ => ENNReal.ofReal C := by
    let T := fun ω => min (S ω) (k : WithTop ℕ)
    let B := fun ω => ∑ i ∈ Finset.range k, √(trace (D i ω))
    have hB : Measurable[F 0] B := by
      letI : MeasurableSpace Ω := F 0
      apply Finset.measurable_fun_sum
      intro i _
      apply Measurable.sqrt
      apply Finset.measurable_fun_sum
      intro a _
      exact (measurable_pi_apply a).comp ((measurable_pi_apply a).comp (hDm i))
    have hvB (n : ℕ) (ω) (hn : (n : WithTop ℕ) < T ω) : ‖WithLp.toLp 2 (v n ω)‖ ≤ B ω := by
      obtain ⟨ha,hk⟩ := lt_min_iff.mp hn
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => √(trace (D i ω)))
        (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_range.mpr (WithTop.coe_lt_coe.mp hk)))
      apply Real.le_sqrt_of_sq_le
      rw [← coordinate_square_euclidean]
      have hd : (D n ω).PosSemidef := by
        rw [hD]; exact (outer_positive _).add ((hHp n ω).smul (by positivity))
      have he := (TAC.Stopped.increment (v n ω) (z n ω) (v n ω) (H n ω) _
        (Real.sqrt_nonneg δ) hδ1 (hHp n ω) (hz n ω _)
        (by rw [Real.sq_sqrt hδ.le]; exact hdev n ω ha _)).1
      rw [← hD,outer_quadratic,show v n ω ⬝ᵥ v n ω = coordinateSquare (v n ω) by
        simp [coordinateSquare,dotProduct,pow_two]] at he
      have hx := he.trans (psd_quadratic_trace_bound _ hd _)
      by_cases hy : coordinateSquare (v n ω) = 0
      · rw [hy]
        exact hd.trace_nonneg
      rw [pow_two] at hx
      exact le_of_mul_le_mul_right hx (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hy))
    have h := hmax μ F T v z H D A w B hA hAp hDm hHp hv (ht k) hB hvB hw hmean hnoise hD hz
      (fun n ω hn => hdev n ω (lt_min_iff.mp hn).1) hb j
    convert h using 3
    rename_i ω
    apply iSup_congr
    intro n
    dsimp only
    split_ifs with hn
    · unfold U
      rw [retained_score_before S v w n ω (le_min_iff.mp hn.2).1,
        retained_score_before T v w n ω hn.2]
    · rfl
  have hlim := positive_moment_iSup_le (F 0) μ (F.le 0) X hX hmono _ measurable_const hbd
  convert hlim using 3
  rename_i ω
  apply le_antisymm
  · apply iSup_le
    intro n
    refine le_trans ?_ (le_iSup (fun k => X k ω) n)
    unfold X
    refine le_trans ?_ (le_iSup _ n)
    simp only [le_min_iff,le_refl,and_true]
  · apply iSup_le
    intro k
    apply iSup_mono
    intro n
    dsimp only
    by_cases h : j ≤ n ∧ (n : WithTop ℕ) ≤ min (S ω) (k : WithTop ℕ)
    · simp only [h,And.intro h.1 (le_min_iff.mp h.2).1,le_refl]
    rw [if_neg h]
    exact bot_le
end TAC.Fir12
