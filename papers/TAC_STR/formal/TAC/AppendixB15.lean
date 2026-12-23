import TAC.FirUnbounded12
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open Paper002.Moment.FirStoppedScore
open scoped ENNReal ProbabilityTheory Topology MatrixOrder
namespace TAC.Fir12
universe u
set_option maxHeartbeats 2600000
-- main.tex 710–715. First handle bounded rows.
theorem maxnormal_uniform (d : ℕ) (s Ks : ℝ) (hs : 2 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ ρ : ℝ), 0 < δ → √δ ≤ 1 → 12*√δ ≤ 1-ρ →
    ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
      (S : Ω → WithTop ℕ) (v z : ℕ → Ω → Vec d) (H D : ℕ → Ω → Mat d)
      (A : Ω → Mat d) (w : ℕ → Ω → ℝ) (B : ℝ),
      Measurable[F 0] A → (∀ ω, (A ω).PosDef) →
      (∀ n, Measurable[F 0] (D n)) → (∀ n ω, (H n ω).PosSemidef) →
      (∀ n, Measurable[F n] (v n)) →
      (∀ n, MeasurableSet[F n] {ω | S ω ≤ (n : WithTop ℕ)}) →
      0 ≤ B → (∀ (n : ℕ) ω, (n : WithTop ℕ) < S ω → ‖WithLp.toLp 2 (v n ω)‖ ≤ B) →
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
  obtain ⟨C,hC,hscore⟩ := score.{u} d s Ks hs
  refine ⟨C,hC,?_⟩
  intro δ ρ hδ hδ1 hsmall Ω mΩ μ inst F S v z H D A w B hA hAp hDm hHp hv hS hB hvB hw hmean
    hnoise hD hz hdev hb j P U
  have hDp (j) (ω) : (D j ω).PosSemidef := by
    rw [hD]; exact (outer_positive _).add ((hHp j ω).smul (by positivity))
  have hmax := hscore μ F S v D A w B hA hAp hDm hDp hv hS hB hvB hw hmean hnoise
    (fun n ω hn x => by
      rw [one_mul,hD]
      exact (TAC.Stopped.increment _ _ _ _ _ (Real.sqrt_nonneg δ) hδ1 (hHp _ _) (hz _ _ _)
        (by rw [Real.sq_sqrt hδ.le]; exact hdev _ _ hn _)).1)
    (fun n ω hn x => TAC.Stopped.compare (A ω) (fun j => H j ω) (fun j => D j ω)
      (fun j => v j ω) (fun j => z j ω) _ _ (Real.sqrt_nonneg δ) hδ1 hsmall
      (fun j => hHp j ω) (fun j => hD j ω) n x (fun j _ => hz j ω x)
      (fun j hj => by
        rw [Real.sq_sqrt hδ.le]
        exact hdev j ω ((WithTop.coe_lt_coe.mpr hj).trans_le hn) x) (hb n ω x))
    j
  convert hmax using 3
  rename_i ω
  congr 1
  funext n
  split_ifs with hn
  · unfold U
    rw [← completed_information_before S v D 1 A n ω hn.2]
  · rfl

-- Localize a random row bound at time zero.
theorem maxnormal_random_uniform (d : ℕ) (s Ks : ℝ) (hs : 2 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ ρ : ℝ), 0 < δ → √δ ≤ 1 → 12*√δ ≤ 1-ρ →
    ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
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

  obtain ⟨C,hC,hmax⟩ := maxnormal_uniform.{u} d s Ks hs
  refine ⟨C,hC,?_⟩
  intro δ ρ hδ hδ1 hsmall Ω mΩ μ inst F S v z H D A w B hA hAp hDm hHp hv hS hB hvB hw hmean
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
  have h := hmax δ ρ hδ hδ1 hsmall μ F T v z H D A w k hA hAp hDm hHp hv hT (Nat.cast_nonneg k)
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

-- main.tex 286, 710–762. Uniform in both parameters, with no row bound.
theorem appendixB_uniform (d : ℕ) (s Ks : ℝ) (hs : 2 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ ρ : ℝ), 0 < δ → √δ ≤ 1 → 12*√δ ≤ 1-ρ →
    ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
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

  obtain ⟨C,hC,hmax⟩ := maxnormal_random_uniform.{u} d s Ks hs
  refine ⟨C,hC,?_⟩
  intro δ ρ hδ hδ1 hsmall Ω mΩ μ inst F S v z H D A w hA hAp hDm hHp hv hS hw hmean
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
    have h := hmax δ ρ hδ hδ1 hsmall μ F T v z H D A w B hA hAp hDm hHp hv (ht k) hB hvB hw hmean hnoise hD hz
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
