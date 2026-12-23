import TAC.Fir12
import LegacyPaper002.DyadicMoment

open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open Paper002.Moment.FirStoppedScore
open scoped ENNReal ProbabilityTheory Topology MatrixOrder
namespace TAC.Fir12
universe u
set_option maxHeartbeats 2600000

-- main.tex 710–715, eq:maxnormal. Localize at time zero, allowing an
-- unbounded initial scale. No uniform bound on the prior is needed.
theorem maxnormal_random (d : ℕ) (s Ks δ ρ : ℝ) (hs : 2 < s) (hδ : 0 < δ)
    (hδ1 : √δ ≤ 1) (hsmall : 12*√δ ≤ 1-ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
      (S : Ω → WithTop ℕ) (v z : ℕ → Ω → Vec d) (H D : ℕ → Ω → Mat d)
      (A : Ω → Mat d) (w : ℕ → Ω → ℝ) (B : Ω → ℝ),
      Measurable[F 0] A → (∀ ω, (A ω).PosDef) →
      (∀ n, Measurable[F 0] (D n)) → (∀ n ω, (H n ω).PosSemidef) →
      (∀ n, Measurable[F n] (v n)) →
      (∀ n, MeasurableSet[F n] {ω | S ω ≤ (n : WithTop ℕ)}) →
      Measurable[F 0] B → (∀ (n : ℕ) ω, (n : WithTop ℕ) < S ω → ‖WithLp.toLp 2 (v n ω)‖ ≤ B ω) →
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

  obtain ⟨C,hC,hmax⟩ := maxnormal.{u} d s Ks δ ρ hs hδ hδ1 hsmall
  refine ⟨C,hC,?_⟩
  intro Ω mΩ μ inst F S v z H D A w B hA hAp hDm hHp hv hS hB hvB hw hmean
    hnoise hD hz hdev hb j P U
  let X := fun ω => ⨆ n : ℕ, if j ≤ n ∧ (n : WithTop ℕ) ≤ S ω then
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
  have hX : Measurable X := by
    apply Measurable.iSup
    intro n
    have ht : MeasurableSet {ω | (n : WithTop ℕ) ≤ S ω} := by
      cases n with
      | zero => simp
      | succ n =>
        convert ((F.le n) _ (hS n)).compl using 1
        ext ω
        simp only [mem_setOf_eq,mem_compl_iff,not_le]
        exact ⟨fun h => lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)) h,
          next_le_stopping (S ω) n⟩
    have hcj : MeasurableSet {ω : Ω | j ≤ n} := by
      by_cases h : j ≤ n <;> simp [h]
    exact Measurable.ite (hcj.inter ht)
      ((euclidean_norm_measurable _ (measurable_matrix_mulVec d _ _
       (matrix_sqrt_measurable P hP (fun ω => (hp ω).posSemidef))
       (hU n))).pow_const s).ennreal_ofReal measurable_const

  let E := fun k : ℕ => {ω | B ω ≤ (k:ℝ)}
  have hE (k : ℕ) : MeasurableSet[F 0] (E k) := measurableSet_le hB measurable_const
  let Y := fun k : ℕ => (E k).indicator X
  have hY k : Measurable (Y k) := hX.indicator (F.le 0 _ (hE k))
  have hmono : Monotone Y := by
    intro k l hkl ω
    by_cases hk : ω ∈ E k
    · have hl : ω ∈ E l := (show B ω ≤ (k:ℝ) from hk).trans (Nat.cast_le.mpr hkl)
      simp [Y,hk,hl]
    simp [Y,hk]
  have heq : X = fun ω => ⨆ k, Y k ω := by
    funext ω
    apply le_antisymm
    · obtain ⟨k,hk⟩ := exists_nat_ge (B ω)
      exact le_iSup_of_le k (by simp [Y,show ω ∈ E k from hk])
    exact iSup_le fun k => Set.indicator_le_self' (fun _ _ => bot_le) _
  change positiveConditionalMoment (F 0) μ X ≤ᵐ[μ] _
  rw [heq]
  apply positive_moment_iSup_le (F 0) μ (F.le 0) Y hY hmono _ measurable_const
  intro k
  classical
  let T := fun ω => if ω ∈ E k then S ω else (0 : WithTop ℕ)
  have hT (n : ℕ) : MeasurableSet[F n] {ω | T ω ≤ (n : WithTop ℕ)} := by
    have he : {ω | T ω ≤ (n : WithTop ℕ)} = (E k)ᶜ ∪ {ω | S ω ≤ (n : WithTop ℕ)} := by
      ext ω
      by_cases h : ω ∈ E k <;> simp [T,h]
    rw [he]
    exact ((F.mono (Nat.zero_le n) _ (hE k)).compl).union (hS n)
  have hbefore (n : ℕ) (ω) (hn : (n : WithTop ℕ) < T ω) :
      ω ∈ E k ∧ (n : WithTop ℕ) < S ω := by
    by_cases h : ω ∈ E k
    · exact ⟨h,by simpa [T,h] using hn⟩
    simp [T,h] at hn
    exact False.elim (not_lt_of_ge (show (0:WithTop ℕ) ≤ n by simp) hn)
  have h := hmax μ F T v z H D A w k hA hAp hDm hHp hv hT (Nat.cast_nonneg k)
    (fun n ω hn => (hvB n ω (hbefore n ω hn).2).trans (hbefore n ω hn).1)
    hw hmean hnoise hD hz (fun n ω hn => hdev n ω (hbefore n ω hn).2) hb j
  have he (ω) : Y k ω = ⨆ n : ℕ, if j ≤ n ∧ (n : WithTop ℕ) ≤ T ω then
      ENNReal.ofReal (‖WithLp.toLp 2 (CFC.sqrt (P ω) *ᵥ
        ((informationPrefix (A ω) (fun i => vecMulVec (v i ω) (v i ω)) n)⁻¹ *ᵥ
          predictableSum (retained T v) w n ω))‖ ^ s) else 0 := by
    by_cases hk : ω ∈ E k
    · simp [Y,X,U,T,hk,predictableSum,retained]
    rw [show Y k ω = 0 from Set.indicator_of_notMem hk X]
    symm
    apply le_antisymm _ bot_le
    apply iSup_le
    intro n
    split_ifs with hn
    · have hn0 : n = 0 := by simpa [T,hk] using hn.2
      simp [hn0,predictableSum,Real.zero_rpow (show s ≠ 0 by linarith)]
    · exact le_rfl
  rw [funext he]
  exact h
end TAC.Fir12
