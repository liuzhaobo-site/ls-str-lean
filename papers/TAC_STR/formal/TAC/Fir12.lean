import TAC.Fir9
import TAC.FirStop9
import TAC.Lemma712
import TAC.FirPad12
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open Paper002.Moment.FirStoppedScore
open scoped ENNReal ProbabilityTheory Topology MatrixOrder
namespace TAC.Fir12
universe u
set_option maxHeartbeats 2600000
-- main.tex 710–715, eq:maxnormal. Adding the known A_h to the prior
-- reduces the h-normalization to the existing initial-prior inequality.
theorem change_prior {d : ℕ} (A H M : Mat d) (N : Vec d)
    (ha : A.PosDef) (hh : H.PosDef) (hm : M.PosDef)
    (hl : ∀ x, 1/2 * (x ⬝ᵥ (H *ᵥ x)) ≤ x ⬝ᵥ (M *ᵥ x)) :
    ‖WithLp.toLp 2 (CFC.sqrt H *ᵥ (M⁻¹ *ᵥ N))‖ ≤
      3 * ‖WithLp.toLp 2 (CFC.sqrt (H+A) *ᵥ ((H+M)⁻¹ *ᵥ N))‖ := by
  let x := M⁻¹ *ᵥ N
  let y := (H+M)⁻¹ *ᵥ N
  let u := x-y
  have hu : M *ᵥ u = H *ᵥ y := by
    have hy : (H+M) *ᵥ y = N := by
      unfold y
      rw [mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hh.add hm).isUnit),one_mulVec]
    rw [add_mulVec] at hy
    unfold u x
    rw [mulVec_sub,mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hm.isUnit),one_mulVec]
    exact sub_eq_of_eq_add hy.symm
  have hb := hl u
  rw [hu] at hb
  have hq : 0 ≤ (u-(2:ℝ) • y) ⬝ᵥ (H *ᵥ (u-(2:ℝ) • y)) := by
    simpa using hh.posSemidef.2 (u-(2:ℝ) • y)
  simp only [mulVec_sub,Matrix.mulVec_smul,sub_dotProduct,dotProduct_sub,
    dotProduct_smul,smul_dotProduct,smul_eq_mul,symmetric_action H y u hh] at hq
  have hd : ‖WithLp.toLp 2 (CFC.sqrt H *ᵥ u)‖ ≤ 2*‖WithLp.toLp 2 (CFC.sqrt H *ᵥ y)‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sqrt_energy _ hh,sqrt_energy _ hh]
    linarith only [hb,hq]
  have hy : ‖WithLp.toLp 2 (CFC.sqrt H *ᵥ y)‖ ≤ ‖WithLp.toLp 2 (CFC.sqrt (H+A) *ᵥ y)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sqrt_energy _ hh,sqrt_energy _ (hh.add ha),add_mulVec,dotProduct_add]
    exact le_add_of_nonneg_right (by simpa using ha.posSemidef.2 y)
  change ‖WithLp.toLp 2 (CFC.sqrt H *ᵥ x)‖ ≤ 3 * ‖WithLp.toLp 2 (CFC.sqrt (H+A) *ᵥ y)‖
  rw [show x = u+y by simp [u],mulVec_add,WithLp.toLp_add]
  exact (norm_add_le _ _).trans (by linarith only [hd,hy])

-- main.tex 710–715. Arbitrary deterministic j, empty supremum zero.
theorem score (d : ℕ) (s Ks : ℝ) (hs : 2 < s) :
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
        x ⬝ᵥ (Matrix.vecMulVec (v n ω) (v n ω) *ᵥ x) ≤ 1 * (x ⬝ᵥ (H n ω *ᵥ x))) →
      (∀ (n : ℕ) ω, (n : WithTop ℕ) ≤ S ω → ∀ x : Vec d,
        1/2 * (x ⬝ᵥ (informationPrefix (A₀ ω) (fun j => H j ω) n *ᵥ x)) ≤
          x ⬝ᵥ (informationPrefix (A₀ ω) (fun j => Matrix.vecMulVec (v j ω) (v j ω)) n *ᵥ x)) →
      ∀ j : ℕ,
        let P := fun ω => informationPrefix (A₀ ω) (fun i => H i ω) j
        let U := fun n ω => (informationPrefix (A₀ ω) (fun i => completedIncrement S v H 1 i ω) n)⁻¹ *ᵥ
          predictableSum (retained S v) w n ω
        positiveConditionalMoment (F 0) μ
          (fun ω => ⨆ n : ℕ, if j ≤ n ∧ (n : WithTop ℕ) ≤ S ω then
            ENNReal.ofReal (‖WithLp.toLp 2 (CFC.sqrt (P ω) *ᵥ U n ω)‖ ^ s) else 0) ≤ᵐ[μ]
          fun _ => ENNReal.ofReal C := by
  let K : ℝ := 1
  let c : ℝ := 1/2
  have hK : 1 ≤ K := le_rfl
  have hc : 0 < c := by norm_num [c]
  have hcmin : 0 < min c 1 := lt_min hc zero_lt_one
  obtain ⟨C, hC, hmax⟩ := SourceApplication.original_fir_maximal.{u}
    d K (min c 1) s (max Ks 0) hK hcmin hs
  refine ⟨3^s*C, by positivity, ?_⟩
  intro Ω mΩ μ inst F S v H A₀ w B hA₀ hApos hH hHpos hv hS hB hvB hw hmean hnoise hdom hlower j P U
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
  have hP : Measurable[F 0] P := @information_prefix_measurable Ω (F 0) d A₀ H hA₀ hH j
  have hp ω : (P ω).PosDef := information_prefix_positive _ (hApos ω) _ (fun i => hHpos i ω) j
  let R := fun ω => P ω+A₀ ω
  have hr ω : (R ω).PosDef := (hp ω).add (hApos ω)
  have hR : Measurable[F 0] R := by
    letI : MeasurableSpace Ω := F 0
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro k
    exact ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hP)).add
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hA₀))
  let D := completedIncrement S v H K
  have hd := completed_increment_positive S v H K hK0 hHpos
  have hl := completed_information_lower S v H K (min c 1)
      ((min_le_right c 1).trans hK) hHpos A₀ hlow
  have hl' (n) (ω) (x : Vec d) :
      min c 1 * (x ⬝ᵥ (informationPrefix (R ω) (fun i => H i ω) n *ᵥ x)) ≤
        x ⬝ᵥ (informationPrefix (R ω) (fun i => D i ω) n *ᵥ x) := by
    have hb := hl n ω x
    have hn : 0 ≤ x ⬝ᵥ (P ω *ᵥ x) := by simpa using (hp ω).posSemidef.2 x
    simp only [R,D,informationPrefix,add_assoc,add_mulVec,dotProduct_add] at hb ⊢
    linarith only [hb,mul_le_mul_of_nonneg_right (min_le_right c 1) hn]
  have h := @hmax Ω mΩ μ inst F R H D
    (predictableSum (retained S v) w) hR hr hH hHpos
    (completed_increment_measurable F S v H K hS hv hH) hd
    (completed_increment_upper S v H K hdom) hl' hN
    (fun ω => by simp only [predictableSum, Finset.range_zero, Finset.sum_empty]) hdir
  let V := fun n ω => (informationPrefix (R ω) (fun i => D i ω) n)⁻¹ *ᵥ
    predictableSum (retained S v) w n ω
  let Y := fun ω => ⨆ n : ℕ, ENNReal.ofReal (‖WithLp.toLp 2 (CFC.sqrt (R ω) *ᵥ V n ω)‖ ^ s)
  let X := fun ω => ⨆ n : ℕ, if j ≤ n ∧ (n : WithTop ℕ) ≤ S ω then
    ENNReal.ofReal (‖WithLp.toLp 2 (CFC.sqrt (P ω) *ᵥ U n ω)‖ ^ s) else 0
  have hY : Measurable Y := Measurable.iSup fun n =>
    ((euclidean_norm_measurable _ (measurable_matrix_mulVec d _ _
       (matrix_sqrt_measurable R (hR.mono (F.le 0) le_rfl) (fun ω => (hr ω).posSemidef))
       (completed_inverse_score_measurable (μ := μ) F S v H K R w hR hH hv hS hw n))).pow_const s).ennreal_ofReal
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
       (matrix_sqrt_measurable P (hP.mono (F.le 0) le_rfl) (fun ω => (hp ω).posSemidef))
       (completed_inverse_score_measurable (μ := μ) F S v H 1 A₀ w hA₀ hH hv hS hw n))).pow_const s).ennreal_ofReal measurable_const
  have hpt (ω : Ω) : X ω ≤ ENNReal.ofReal (3^s)*Y ω := by
    apply iSup_le
    intro n
    split_ifs with hn
    · let M := informationPrefix (A₀ ω) (fun i => D i ω) n
      have hm : M.PosDef := information_prefix_positive _ (hApos ω) _ (fun i => hd i ω) n
      have hb (x : Vec d) : 1/2 * (x ⬝ᵥ (P ω *ᵥ x)) ≤ x ⬝ᵥ (M *ᵥ x) := by
        have hx := hl n ω x
        rw [show min c 1 = 1/2 by norm_num [c]] at hx
        apply le_trans _ hx
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        unfold P
        rw [information_prefix_quadratic,information_prefix_quadratic]
        exact add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono hn.1) (fun i _ _ => by simpa using (hHpos i ω).2 x)) _
      have heq : informationPrefix (R ω) (fun i => D i ω) n = P ω+M := by
        simp only [M,R,informationPrefix,add_assoc]
      have hk : ‖WithLp.toLp 2 (CFC.sqrt (P ω) *ᵥ U n ω)‖ ≤
          3 * ‖WithLp.toLp 2 (CFC.sqrt (R ω) *ᵥ V n ω)‖ := by
        unfold V
        rw [heq]
        exact change_prior _ _ _ _ (hApos ω) (hp ω) hm hb
      have hh := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hk (by linarith : 0 ≤ s))
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (norm_nonneg _), ENNReal.ofReal_mul (by positivity)] at hh
      exact hh.trans (mul_le_mul_left' (le_iSup (fun n : ℕ =>
        ENNReal.ofReal (‖WithLp.toLp 2 (CFC.sqrt (R ω) *ᵥ V n ω)‖ ^ s)) n) _)
    · exact bot_le
  have hu := positive_moment_mono (F 0) μ (F.le 0) X _ hX
    (measurable_const.mul hY) (ae_of_all μ hpt)
  have ht := positive_moment_pullout (F 0) μ (F.le 0) Y
    (fun _ => ENNReal.ofReal (3^s)) hY measurable_const
  filter_upwards [hu,ht,h.1] with ω h1 h2 h3
  rw [h2] at h1
  rw [ENNReal.ofReal_mul (by positivity)]
  exact h1.trans (mul_le_mul_left' h3 _)

open TAC.Fir9 TAC.FirNew GramCov.GrowthState
-- Remark 2, main.tex 664–666. Uniform rate at fixed lower scale L.
theorem local_rate (q : ℕ) (θ : Vec (0+(q+1)))
    (hg : θ (Fin.natAdd 0 0) ≠ 0)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z
      (Polynomial.ofFn (q+1) (trueInputCoefficients 0 q θ)) ≠ 0) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
    ∀ (ν δ Ks : ℝ),
    let b := ((Real.sqrt ρ)^q)⁻¹
    let d := ((0+(q+1):ℕ) : ℝ)
    let K := 4/ρ^q
    let Q := (2+2*d+q*(4*K))*b
    2 < ν → 0 < δ → δ ≤ 1 → 0 ≤ Ks → 12*√δ ≤ 1-ρ →
    C*(d*δ) ≤ 1/2 → C*(d*δ)*Q ≤ Real.sqrt δ/2 →
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (s : Ω → ClosedState 0 q)
    (r w : ℕ → Ω → ℝ) (H D : ℕ → Ω → Mat (0+(q+1))) (lam : ℕ → Ω → ℝ)
    (L c : ℝ) (S : Ω → WithTop ℕ),
    let A := fun ω => (s ω).1.2
    let run := fun ω => closedRun 0 q θ (s ω) (fun j => r j ω) (fun j => w j ω)
    let v := fun n ω => closedTrajectory 0 q θ (s ω) (fun j => r j ω) (fun j => w j ω) n
    let z := fun n ω => closedTrajectory 0 q θ ((θ,A ω),(s ω).2) (fun j => r j ω) 0 n
    let e := fun n ω => (run ω n).1.1 - θ
    let P := fun n ω => ∀ j < n, ∀ a, (a ⬝ᵥ (v j ω-z j ω))^2 ≤ δ*energy (H j ω) a
    0 < L → 0 < c → 1 ≤ δ*√L → 
    Measurable[F 0] A → (∀ ω, (A ω).PosDef) → (∀ ω, quadraticLower L (A ω)) →
    (∀ ω, energy (A ω) (e 0 ω) / L ≤ δ^2/16) →
    (∀ n, Measurable[F 0] (D n)) → (∀ n, Measurable[F 0] (lam n)) →
    (∀ n, Measurable[F n] (v n)) → (∀ n, Measurable (e n)) →
    (∀ n : ℕ, MeasurableSet[F n] {ω | S ω ≤ (n : WithTop ℕ)}) →
    (∀ (n : ℕ) ω, (n : WithTop ℕ) ≤ S ω ↔ P n ω) →
    (∀ n, Measurable[F (n+1)] (w n)) →
    (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
    (∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w n ω| ^ ν)) ≤ᵐ[μ] fun _ => ENNReal.ofReal Ks) →
    (∀ ω, H 0 ω = (c*L) • (1 : Mat (0+(q+1))) + vecMulVec (z 0 ω) (z 0 ω)) →
    (∀ i ω, D i ω = vecMulVec (z i ω) (z i ω) + (3*√δ) • H i ω) →
    (∀ i ω, 0 ≤ lam i ω) →
    (∀ i ω, lam i ω^(1+ν/2) = trace ((informationPrefix (A ω) (fun j => D j ω) (i+1))⁻¹ * H i ω)) →
    (∀ i ω, H (i+1) ω = ρ • H i ω + vecMulVec (z (i+1) ω) (z (i+1) ω) +
        (L*lam i ω^ν) • (1 : Mat (0+(q+1)))) →
    (∀ i ω, (H i ω).PosSemidef) →
    (∀ i ω x, (x ⬝ᵥ z i ω)^2 ≤ energy (H i ω) x) →
    (∀ i ω x, energy (H i ω) x ≤ L*coordinateSquare x) →
    (∀ ω, Summable (fun i => lam i ω^ν)) → (∀ ω, (∑' i, lam i ω^ν) ≤ 1) →
    (∀ n ω x, (1-ρ)*(∑ i ∈ Finset.range n, energy (H i ω) x) ≤
      energy (informationPrefix (A ω) (fun i => D i ω) n) x) →
    (∀ ω j, ∀ i : Fin (0+(q+1)), j < i.val → ∀ k,
      |past q θ (s ω) (fun l => r l ω) (fun l => w l ω) j i k| ≤ √(c*L)) →
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, ω ∈ E → (∀ j, closedGain 0 q (run ω j) ≠ 0) → ∀ n, ‖WithLp.toLp 2 (e n ω)‖ ≤ δ/2 ∧ leverage (run ω n).1.2 (v n ω) ≤ 4) ∧
      (∀ᵐ ω ∂μ, 1-R*L^(-ν/2) ≤ μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω) := by
  obtain ⟨ρ,C,hr,hr1,hc,hh⟩ := nonexit q θ hg hB
  refine ⟨ρ,C,hr,hr1,hc,?_⟩
  intro ν δ Ks b d K Q hs hd hd1 hk hsmall h1 h2
  obtain ⟨R,hR,h⟩ := TAC.Stopped.simultaneous.{u} (0+(q+1)) ν Ks δ ρ hs hd hk
    (by simpa using Real.sqrt_le_sqrt hd1) hsmall
  refine ⟨R,hR,?_⟩
  intro Ω m μ inst F s r w H D lam L c S A run v z e P hl hcp hlarge hA hi hlow hprior hDm hlm hv hem hS hP hwm hm hn h0 hD ha ht hu hp hz hbound hsum hts hb hhist
  have hrow (i) (ω) (hi : P (i+1) ω) (x) :
      (x ⬝ᵥ v i ω)^2 ≤ 4*L*coordinateSquare x := by
    have hx := hi i (by omega) x
    have hx' : 0 ≤ energy (H i ω) x := by simpa [energy] using (hp i ω).2 x
    have ha := hx.trans (mul_le_of_le_one_left hx' hd1)
    rw [dotProduct_sub] at ha
    nlinarith only [ha,hz i ω x,hbound i ω x,sq_nonneg (x ⬝ᵥ v i ω-2*(x ⬝ᵥ z i ω))]
  have hvB (n : ℕ) (ω) (h : P (n+1) ω) : coordinateSquare (v n ω) ≤ 4*L := by
    have heq : v n ω ⬝ᵥ v n ω = coordinateSquare (v n ω) := by simp [coordinateSquare,dotProduct,pow_two]
    have hx := hrow n ω h (v n ω)
    rw [heq] at hx
    nlinarith [sq_nonneg (coordinateSquare (v n ω)-4*L)]
  let W := fun j => w (j-1)
  have hearly (n : ℕ) ω (h : (n : WithTop ℕ) < S ω) : P (n+1) ω := by
    apply (hP _ _).mp
    cases hS' : S ω with
    | top => exact le_top
    | coe k => rw [hS'] at h; exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp h)
  have hprob := h μ F S v z e H D A W lam (√(4*L)) L hA hi hDm hp hv hem hS
    (by positivity) (fun n ω h' => Real.le_sqrt_of_sq_le (by rw [← coordinate_square_euclidean]; exact hvB n ω (hearly n ω h')))
    hwm hm hn hD hz (fun n ω h' => hearly n ω h' n (by omega)) hb hl hlow hprior
    (fun n ω => by
      have hne := closed_normal_equation 0 q θ (s ω) (hi ω) (fun j => r j ω) (fun j => w j ω) n
      rw [closed_information] at hne
      exact hne) hlarge hlm ha hsum hts
  let E := {ω | ∃ n : ℕ, (n : WithTop ℕ) ≤ S ω ∧ δ/2 < ‖WithLp.toLp 2 (e n ω)‖}
  let G := {ω | ∃ j, δ*√L < lam j ω * |w j ω|}
  have hE : MeasurableSet E := by
    simp only [E,Set.setOf_exists, Set.setOf_and]
    refine MeasurableSet.iUnion fun n => MeasurableSet.inter ?_ (measurableSet_lt measurable_const (euclidean_norm_measurable _ (hem n)))
    cases n with
    | zero => simp
    | succ n =>
      have heq : {ω | ((n+1:ℕ) : WithTop ℕ) ≤ S ω} = {ω | S ω ≤ (n : WithTop ℕ)}ᶜ := by
        ext ω
        simp only [mem_setOf_eq,mem_compl_iff,not_le]
        exact ⟨fun h => lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)) h, FirStoppedScore.next_le_stopping (S ω) n⟩
      rw [heq]
      exact ((F.le n) _ (hS n)).compl
  have hG : MeasurableSet G := by
    rw [show G = ⋃ j, {ω | δ*√L < lam j ω * |w j ω|} by ext; simp [G]]
    exact MeasurableSet.iUnion fun j => measurableSet_lt measurable_const
      (((hlm j).mono (F.le 0) le_rfl).mul (continuous_abs.measurable.comp ((hwm j).mono (F.le _) le_rfl)))
  refine ⟨(E ∪ G)ᶜ,(hE.union hG).compl,?_,?_⟩
  · filter_upwards with ω
    intro hω hg' n
    have he : ∀ n, P n ω → ‖WithLp.toLp 2 (e n ω)‖ ≤ δ/2 :=
      fun n hn => le_of_not_gt fun h' => hω (Or.inl ⟨n,(hP _ _).mpr hn,h'⟩)
    have hs' := hh (s ω) (fun j => r j ω) (fun j => w j ω) (fun j => H j ω)
      (fun j => D j ω) (fun j => lam j ω) ν δ L c hs hd hd1 hl hcp hsmall h1 h2 (hi ω) hg'
      (h0 ω) (fun j => hD j ω) (fun j => ha j ω) (fun j => ht j ω) (fun j => hu j ω)
      (fun j => hbound j ω) (hsum ω) (hts ω) (fun j => hb j ω) (hhist ω) he
      (fun j => le_of_not_gt fun h' => hω (Or.inr ⟨j,h'⟩))
    refine ⟨he n (hs' n),?_⟩
    have hpos := closed_information_positive 0 q θ (s ω) (hi ω) (fun j => r j ω) (fun j => w j ω) n
    have hx := hvB n ω (hs' (n+1))
    let x := (run ω n).1.2⁻¹ *ᵥ v n ω
    have hlow' : L*coordinateSquare x ≤ energy (run ω n).1.2 x := by
      have h0' : L*coordinateSquare x ≤ energy (A ω) x := by simpa only [energy,coordinateSquare,dotProduct,pow_two] using hlow ω x
      unfold run
      rw [closed_information]
      exact h0'.trans (by
        change energy (A ω) x ≤ x ⬝ᵥ (informationPrefix (A ω) (fun j => vecMulVec (v j ω) (v j ω)) n *ᵥ x)
        rw [information_prefix_quadratic]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by rw [outer_quadratic]; positivity))
    have hmul : (run ω n).1.2 *ᵥ x = v n ω := by
      unfold x
      rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit),one_mulVec]
    rw [energy,hmul,dotProduct_comm] at hlow'
    have hdot := BurstWindow.dot_square_coordinate_bound (v n ω) x
    change v n ω ⬝ᵥ x ≤ 4
    nlinarith only [hdot,hlow',mul_le_mul_of_nonneg_right hx (show 0 ≤ coordinateSquare x by rw [coordinate_square_euclidean]; positivity),sq_nonneg (v n ω ⬝ᵥ x-4)]
  · let one : Ω → ℝ := fun _ => 1
    have heq : (E ∪ G)ᶜ.indicator one = one - (E ∪ G).indicator one := by
      ext ω
      by_cases h' : ω ∈ E ∪ G <;> simp only [Pi.sub_apply,Set.indicator,mem_compl_iff,h',not_true_eq_false,not_false_eq_true,if_true,if_false,sub_self,sub_zero]
    change ∀ᵐ ω ∂μ, 1-R*L^(-ν/2) ≤ μ[(E ∪ G)ᶜ.indicator one | F 0] ω
    rw [heq]
    have hi : Integrable one μ := integrable_const _
    filter_upwards [hprob,condExp_sub hi (hi.indicator (hE.union hG)) (F 0)] with ω hx hy
    rw [hy,Pi.sub_apply,show μ[one | F 0] = one from condExp_const (F.le 0) _]
    exact sub_le_sub_left hx 1

-- Appendix B, eq:maxnormal with actual stopped score and information matrix.
theorem maxnormal (d : ℕ) (s Ks δ ρ : ℝ) (hs : 2 < s) (hδ : 0 < δ)
    (hδ1 : √δ ≤ 1) (hsmall : 12*√δ ≤ 1-ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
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
  intro Ω mΩ μ inst F S v z H D A w B hA hAp hDm hHp hv hS hB hvB hw hmean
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

-- main.tex 664–666. Transfer a family of fixed-scale certificates to
-- a single event for the random smallest eigenvalue.
theorem strata {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ m) (L : Ω → ℝ) (G : Set Ω)
    (I E : ℕ → Set Ω) (C ν : ℝ) (hC : 0 ≤ C) (hν : 2 < ν)
    (hi : ∀ j, MeasurableSet[F 0] (I j)) (he : ∀ j, MeasurableSet (E j))
    (hG : ∀ ω ∈ G, ∃ j, ω ∈ I j)
    (hL : ∀ j, ∀ ω ∈ I j, 0 < L ω ∧ L ω/2 ≤ (j:ℝ))
    (hb : ∀ j : ℕ, ∀ᵐ ω ∂μ, 1-C*(j:ℝ)^(-ν/2) ≤ μ[(E j).indicator (fun _ => (1:ℝ)) | F 0] ω) :
    let S := ⋃ j, I j ∩ E j
    MeasurableSet S ∧ ∀ᵐ ω ∂μ, ω ∈ G →
      1-(C*(1/2:ℝ)^(-ν/2))*(L ω)^(-ν/2) ≤ μ[S.indicator (fun _ => (1:ℝ)) | F 0] ω := by
  intro S
  have hs : MeasurableSet S := MeasurableSet.iUnion fun j => (F.le 0 _ (hi j)).inter (he j)
  let one := fun _ : Ω => (1:ℝ)
  have ho : Integrable one μ := integrable_const _
  have hce (j : ℕ) : ∀ᵐ ω ∂μ, ω ∈ I j →
      1-C*(j:ℝ)^(-ν/2) ≤ μ[S.indicator one | F 0] ω := by
    have hmono : (I j).indicator ((E j).indicator one) ≤ S.indicator one := by
      intro ω
      by_cases hi : ω ∈ I j
      · rw [Set.indicator_of_mem hi]
        by_cases he : ω ∈ E j
        · rw [Set.indicator_of_mem he,Set.indicator_of_mem (mem_iUnion.mpr ⟨j,hi,he⟩ : ω ∈ S)]
        rw [Set.indicator_of_notMem he]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
      rw [Set.indicator_of_notMem hi]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    filter_upwards [condExp_mono (m := F 0) ((ho.indicator (he j)).indicator (F.le 0 _ (hi j)))
      (ho.indicator hs) (ae_of_all μ hmono),condExp_indicator (ho.indicator (he j)) (hi j),hb j]
      with ω h1 h2 h3
    intro hω
    rw [h2,Set.indicator_of_mem hω] at h1
    exact h3.trans h1
  refine ⟨hs,?_⟩
  filter_upwards [ae_all_iff.mpr hce] with ω ha
  intro hg
  obtain ⟨j,hj⟩ := hG ω hg
  obtain ⟨hp,hj'⟩ := hL j ω hj
  refine le_trans (sub_le_sub_left ?_ _) (ha j hj)
  rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hp.le,one_div,inv_mul_eq_div]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hj' (by linarith)) hC

-- main.tex 585–590. Measurability follows by induction since the
-- nonnegative root in the scalar recursion is unique.
theorem known {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (A H : ℕ → Ω → Mat d) (lam : ℕ → Ω → ℝ) (v : ℕ → Ω → Vec d)
    (ν δ L ρ : ℝ) (hν : 2 < ν)
    (ha : Measurable (A 0)) (hh : Measurable (H 0)) (hv : ∀ n, Measurable (v n))
    (hs : ∀ j ω, A (j+1) ω = A j ω + (vecMulVec (v j ω) (v j ω) + (3*√δ) • H j ω))
    (hl : ∀ j ω, 0 ≤ lam j ω ∧ lam j ω^(1+ν/2) = trace ((A (j+1) ω)⁻¹ * H j ω))
    (hn : ∀ j ω, H (j+1) ω = ρ • H j ω + vecMulVec (v (j+1) ω) (v (j+1) ω) +
      (L*lam j ω^ν) • 1) :
    ∀ j, Measurable (A j) ∧ Measurable (H j) ∧ Measurable (lam j) := by
  have step (j) (h1 : Measurable (A j)) (h2 : Measurable (H j)) :
      Measurable (A (j+1)) ∧ Measurable (lam j) := by
    have hm : Measurable (A (j+1)) := by
      rw [funext (hs j)]
      apply measurable_pi_lambda
      intro i
      apply measurable_pi_lambda
      intro k
      exact ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp h1)).add
        ((((measurable_pi_apply i).comp (hv j)).mul ((measurable_pi_apply k).comp (hv j))).add
          (measurable_const.mul ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp h2))))
    refine ⟨hm,?_⟩
    have he : lam j = fun ω => (trace ((A (j+1) ω)⁻¹ * H j ω))^((1+ν/2)⁻¹) := by
      funext ω
      rw [← (hl j ω).2,← Real.rpow_mul (hl j ω).1,mul_inv_cancel₀ (by linarith : 1+ν/2 ≠ 0),Real.rpow_one]
    rw [he]
    exact (trace_inverse_product_measurable _ _ hm h2).pow_const _
  intro j
  induction j with
  | zero => exact ⟨ha,hh,(step 0 ha hh).2⟩
  | succ j ih =>
    have hm := (step j ih.1 ih.2.1).1
    have ht : Measurable (H (j+1)) := by
      rw [funext (hn j)]
      apply measurable_pi_lambda
      intro i
      apply measurable_pi_lambda
      intro k
      simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
      exact ((measurable_const.mul ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp ih.2.1))).add
        (((measurable_pi_apply i).comp (hv _)).mul ((measurable_pi_apply k).comp (hv _)))).add
          ((measurable_const.mul (ih.2.2.pow_const ν)).mul measurable_const)
    exact ⟨hm,ht,(step _ hm ht).2⟩
open GuoBursts
-- main.tex 664–666. Choose the radius before the bounds on the reference and noise.
theorem fixed (q : ℕ) (θ : Vec (0+(q+1)))
    (hg : θ (Fin.natAdd 0 0) ≠ 0)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z
      (Polynomial.ofFn (q+1) (trueInputCoefficients 0 q θ)) ≠ 0)
    (ν : ℝ) (hs : 2 < ν) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ Y Ks : ℝ, 0 ≤ Ks →
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ c : ℝ in 𝓝[>] 0,
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (s : Ω → ClosedState 0 q)
    (r w : ℕ → Ω → ℝ) (L : ℝ),
    let A := fun ω => (s ω).1.2
    let run := fun ω => closedRun 0 q θ (s ω) (fun j => r j ω) (fun j => w j ω)
    let v := fun n ω => closedTrajectory 0 q θ (s ω) (fun j => r j ω) (fun j => w j ω) n
    0 < L → 1 ≤ δ*√L →
    Measurable[F 0] s → (∀ ω, (A ω).PosDef) → (∀ ω, quadraticLower L (A ω)) →
    (∀ ω, energy (A ω) ((s ω).1.1 - θ) / L ≤ δ^2/16) →
    (∀ ω, 1+physicalHistorySquare 0 q (s ω) ≤ c*L) →
    (∀ n, Measurable[F 0] (r n)) → (∀ n ω, |r n ω| ≤ Y) →
    (∀ n, Measurable[F (n+1)] (w n)) →
    (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
    (∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w n ω| ^ ν)) ≤ᵐ[μ] fun _ => ENNReal.ofReal Ks) →
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, ω ∈ E → (∀ j, closedGain 0 q (run ω j) ≠ 0) → ∀ n,
        ‖WithLp.toLp 2 ((run ω n).1.1 - θ)‖ ≤ δ/2 ∧ leverage (run ω n).1.2 (v n ω) ≤ 4) ∧
      (∀ᵐ ω ∂μ, 1-R*L^(-ν/2) ≤ μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω) := by
  obtain ⟨ρ,C,hr,hr1,hc,h⟩ := local_rate.{u} q θ hg hB
  let d := ((0+(q+1):ℕ) : ℝ)
  let Q := (2+2*d+q*(4*(4/ρ^q)))*((√ρ)^q)⁻¹
  have he : Tendsto (fun x : ℝ => √x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have ha : Tendsto (fun x : ℝ => C*(d*x)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0))).const_mul d).const_mul C
  have hb : Tendsto (fun x : ℝ => C*(d*√x)*Q) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((he.const_mul d).const_mul C).mul_const Q
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    (show Tendsto (fun x : ℝ => 12*√x) (𝓝[>] 0) (𝓝 0) by simpa using he.const_mul 12).eventually
      (ge_mem_nhds (by linarith : 0 < 1-ρ)),
    ha.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hb.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with δ hd hd1 hsmall h1 h2
  change 0 < δ at hd
  change δ < 1 at hd1
  have ht : C*(d*δ)*Q ≤ √δ/2 := by
    have hm := mul_le_mul_of_nonneg_right (show C*(d*√δ)*Q ≤ 1/2 from h2) (Real.sqrt_nonneg δ)
    calc
      _ = C*(d*√δ)*Q*√δ := by nth_rw 1 [← Real.sq_sqrt hd.le]; ring
      _ ≤ _ := by linarith only [hm]
  intro Y Ks hk
  obtain ⟨R,hR,hu⟩ := h ν δ Ks hs hd hd1.le hk hsmall h1 ht
  have hp : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) (trueInputCoefficients 0 q θ)).map
      Complex.ofRealHom).eval z ≠ 0 := by
    intro z hz
    simpa only [Polynomial.eval_map,Polynomial.aeval_def] using hB z hz
  obtain ⟨K,hK,hk'⟩ := TAC.Fir.physical_lemma_seven 0 q θ hp Y ρ hr.le hr1
  refine ⟨R,hR,?_⟩
  filter_upwards [self_mem_nhdsWithin,hk' δ ν hd hs,
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : 0 < 1/K))] with c hcp hrec hkc
  change 0 < c at hcp
  have hkc' : K*c ≤ 1 := by rw [mul_comm]; exact ((lt_div_iff₀ hK).mp hkc).le
  intro Ω m μ inst F s r w L A run v hl hlarge hm hi hlow he0 hhist hrm hry hwm hmean hnoise
  let t := fun ω => pad q (s ω)
  have htm : Measurable[F 0] t := (padding_measurable q).comp hm
  let z := fun n ω => ideal9 0 q θ (t ω) (fun j => r j ω) n
  have hz (n) : Measurable[F 0] (z n) := by
    let b := fun ω => ((θ,A ω),(t ω).2)
    have hbm : Measurable[F 0] b := (measurable_const.prodMk hm.fst.snd).prodMk htm.snd
    letI : MeasurableSpace Ω := F 0
    have hrun (j) : Measurable (fun ω => closedRun 0 q θ (b ω) (fun l => r l ω) 0 j) := by
      induction j with
      | zero => exact hbm
      | succ j ih => exact measurable_closed_step _ _ _ _ _ _ ih (hrm j) measurable_const
    exact measurable_closed_phi _ _ _ _ (hrun n) (hrm n)
  have hrows (ω) := hrec L hl (t ω) (fun j => r j ω) (hi ω)
    (fun x => by simpa only [coordinateSquare,dotProduct,pow_two] using hlow ω x) (fun j => hry j ω)
    (by unfold t; rw [padding_history]; exact hhist ω)
  choose T H a hrow using hrows
  let B := fun n ω => T ω n
  let J := fun n ω => H ω n
  let lam := fun n ω => a ω n
  let D := fun n ω => vecMulVec (z n ω) (z n ω) + (3*√δ) • J n ω
  have ha0 : Measurable[F 0] (B 0) := by
    rw [show B 0 = A from funext fun ω => (hrow ω).1]
    exact hm.fst.snd
  have hj0 : Measurable[F 0] (J 0) := by
    rw [show J 0 = fun ω => (c*L) • (1 : Mat (0+(q+1))) + vecMulVec (z 0 ω) (z 0 ω)
      from funext fun ω => (hrow ω).2.1]
    letI : MeasurableSpace Ω := F 0
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro k
    exact measurable_const.add (((measurable_pi_apply i).comp (hz 0)).mul ((measurable_pi_apply k).comp (hz 0)))
  have hknown := @known Ω (F 0) _ B J lam z ν δ L ρ hs ha0 hj0 hz
    (fun j ω => (hrow ω).2.2.1 j) (fun j ω => (hrow ω).2.2.2.1 j)
    (fun j ω => (hrow ω).2.2.2.2.1 j)
  have hdm (n) : Measurable[F 0] (D n) := by
    letI : MeasurableSpace Ω := F 0
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro k
    exact (((measurable_pi_apply i).comp (hz n)).mul ((measurable_pi_apply k).comp (hz n))).add
      (measurable_const.mul ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp (hknown n).2.1)))
  let v' := fun n ω => closedTrajectory 0 q θ (t ω) (fun j => r j ω) (fun j => w j ω) n
  have hrun := closed_run_initial_adapted F 0 q θ t htm r w hrm hwm
  have hv (n) : Measurable[F n] (v' n) := @measurable_closed_phi Ω (F n) _ _ _ _ (hrun n)
    ((hrm n).mono (F.mono (Nat.zero_le _)) le_rfl)
  obtain ⟨S,hS,hP⟩ := stopping F v' z J δ hv hz (fun n => (hknown n).2.1)
  have hB' (ω) (n) : informationPrefix (A ω) (fun j => D j ω) n = B n ω := by
    induction n with
    | zero => simpa [informationPrefix] using (hrow ω).1.symm
    | succ n ih =>
      rw [show B (n+1) ω = B n ω + D n ω from (hrow ω).2.2.1 n, ← ih]
      simp [informationPrefix,Finset.sum_range_succ,add_assoc]
  have hJ (n) (ω) : (J n ω).PosSemidef := ((hrow ω).2.2.2.2.2.1 n).1
  have htrace (i) (ω) : lam i ω^(1+ν/2) = trace ((informationPrefix (A ω) (fun j => D j ω) (i+1))⁻¹ * J i ω) := by
    rw [hB']
    exact ((hrow ω).2.2.2.1 i).2
  have hsum (n) (ω) (x) : (1-ρ)*(∑ i ∈ Finset.range n, energy (J i ω) x) ≤
      energy (informationPrefix (A ω) (fun i => D i ω) n) x := by
    rw [hB']
    exact (hrow ω).2.2.2.2.2.2.2.2 n x
  obtain ⟨E,hE,hgood,hprob⟩ := hu μ F t r w J D lam L c S hl hcp hlarge hm.fst.snd hi hlow he0 hdm
    (fun n => (hknown n).2.2) hv (fun n => ((hrun n).fst.fst.sub measurable_const).mono (F.le _) le_rfl)
    hS hP hwm hmean hnoise (fun ω => (hrow ω).2.1) (fun _ _ => rfl)
    (fun j ω => ((hrow ω).2.2.2.1 j).1) htrace
    (fun j ω => (hrow ω).2.2.2.2.1 j) hJ
    (fun n ω => row_bound (H ω) (fun i => z i ω) (a ω) ρ c L ν hr.le hcp.le hl.le
      (hrow ω).2.1 (fun j => ((hrow ω).2.2.2.1 j).1) (hrow ω).2.2.2.2.1 (fun i => hJ i ω) n)
    (fun n ω x => (((hrow ω).2.2.2.2.2.1 n).2 x).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hl.le hkc') (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    (fun ω => (hrow ω).2.2.2.2.2.2.1)
    (fun ω => by linarith only [hcp,(hrow ω).2.2.2.2.2.2.2.1]) hsum
    (fun ω => padding_past q θ (s ω) _ _ c L (hhist ω))
  refine ⟨E,hE,?_,hprob⟩
  filter_upwards [hgood] with ω hω
  intro hmem hgain n
  have heq := padding q θ (s ω) (fun j => r j ω) (fun j => w j ω)
  have ht' := hω hmem (fun j => by
    unfold closedGain
    rw [(heq j).1]
    exact hgain j) n
  unfold closedTrajectory at ht'
  rw [(heq n).1,(heq n).2] at ht'
  exact ht'

-- Remark 2, main.tex 664–666. Exact entry thresholds and random L.
-- The factor 3/2 covers rounding L down while retaining a strict margin.
theorem remark2 (q : ℕ) (θ : Vec (0+(q+1)))
    (hg : θ (Fin.natAdd 0 0) ≠ 0)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z
      (Polynomial.ofFn (q+1) (trueInputCoefficients 0 q θ)) ≠ 0)
    (ν : ℝ) (hs : 2 < ν) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ Y Ks : ℝ, 0 ≤ Ks →
    ∃ R c : ℝ, 0 ≤ R ∧ 0 < c ∧
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (s : Ω → ClosedState 0 q)
    (r w : ℕ → Ω → ℝ) (L : Ω → ℝ),
    let A := fun ω => (s ω).1.2
    let run := fun ω => closedRun 0 q θ (s ω) (fun j => r j ω) (fun j => w j ω)
    let v := fun n ω => closedTrajectory 0 q θ (s ω) (fun j => r j ω) (fun j => w j ω) n
    Measurable[F 0] L → (∀ ω, 0 < L ω) →
    Measurable[F 0] s → (∀ ω, (A ω).PosDef) → (∀ ω, quadraticLower (L ω) (A ω)) →
    (∀ n, Measurable[F 0] (r n)) → (∀ n ω, |r n ω| ≤ Y) →
    (∀ n, Measurable[F (n+1)] (w n)) →
    (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
    (∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w n ω| ^ ν)) ≤ᵐ[μ] fun _ => ENNReal.ofReal Ks) →
    (∀ᵐ ω ∂μ, ∀ j, closedGain 0 q (run ω j) ≠ 0) →
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, ω ∈ E → ∀ n,
        ‖WithLp.toLp 2 ((run ω n).1.1 - θ)‖ ≤ 3*δ/4 ∧ leverage (run ω n).1.2 (v n ω) ≤ 4) ∧
      (∀ᵐ ω ∂μ, 1+physicalHistorySquare 0 q (s ω) ≤ c*L ω →
        energy (A ω) ((s ω).1.1 - θ) ≤ δ^2*L ω/16 →
        1-R*(L ω)^(-ν/2) ≤ μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω) := by
  have hdlim : Tendsto (fun δ : ℝ => 3*δ/2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0))).const_mul 3).div_const 2
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change 0 < x at hx
      change 0 < 3*x/2
      positivity
  filter_upwards [self_mem_nhdsWithin,hdlim.eventually (fixed.{u} q θ hg hB ν hs)] with δ hd hfix
  change 0 < δ at hd
  intro Y Ks hk
  obtain ⟨R,hR,hu⟩ := hfix Y Ks hk
  obtain ⟨b,hb,hb1,hb2,hwk⟩ := (show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b ∧ b < 1 ∧ b < δ^2 ∧ _ from
    (eventually_mem_set.mpr self_mem_nhdsWithin).and
      ((eventually_mem_set.mpr (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))).and
        ((eventually_mem_set.mpr (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : 0 < δ^2)))).and hu))).exists
  refine ⟨R*(1/2:ℝ)^(-ν/2),b/2,by positivity,by positivity,?_⟩
  intro Ω m μ inst F s r w L A run v hLm hLp hm hi hlow hrm hry hwm hmean hnoise hgain
  let G := {ω | 1+physicalHistorySquare 0 q (s ω) ≤ b/2*L ω ∧
    energy (A ω) ((s ω).1.1-θ) ≤ δ^2*L ω/16}
  let I := fun j : ℕ => G ∩ {ω | (j:ℝ) ≤ L ω ∧ L ω < (j:ℝ)+1}
  have hI (j : ℕ) : MeasurableSet[F 0] (I j) := by
    letI : MeasurableSpace Ω := F 0
    have he : Measurable (fun ω => (s ω).1.1 - θ) := hm.fst.fst.sub measurable_const
    have hV : Measurable (fun ω => energy (A ω) ((s ω).1.1-θ)) :=
      measurable_dot_product _ _ _ he (measurable_matrix_mulVec _ _ _ hm.fst.snd he)
    have hX : Measurable (fun ω => physicalHistorySquare 0 q (s ω)) :=
      (Finset.measurable_fun_sum _ fun i _ => ((measurable_pi_apply i.val).comp hm.snd.fst).pow_const 2).add
        (Finset.measurable_fun_sum _ fun i _ => ((measurable_pi_apply i.val).comp hm.snd.snd).pow_const 2)
    exact ((measurableSet_le (measurable_const.add hX) (measurable_const.mul hLm)).inter
      (measurableSet_le hV ((measurable_const.mul hLm).div_const _))).inter
      ((measurableSet_le measurable_const hLm).inter (measurableSet_lt hLm measurable_const))
  have hj (j : ℕ) (ω) (hω : ω ∈ I j) : L ω/2 ≤ (j:ℝ) ∧ 0 < (j:ℝ) ∧ 1 ≤ 3*δ/2*√(j:ℝ) := by
    have ha : 1 ≤ b/2*L ω := (le_add_of_nonneg_right (physical_history_square_nonneg _ _ _)).trans hω.1.1
    have hx : 2 ≤ L ω := by nlinarith only [ha,mul_le_mul_of_nonneg_right hb1.le (hLp ω).le]
    have hj' : L ω/2 ≤ (j:ℝ) := by linarith only [hx,hω.2.2]
    refine ⟨hj',by linarith,?_⟩
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg j)]
    nlinarith only [ha,mul_le_mul_of_nonneg_right hb2.le (hLp ω).le,
      mul_le_mul_of_nonneg_left hj' (sq_nonneg δ),mul_nonneg (sq_nonneg δ) (Nat.cast_nonneg j)]
  have events (j : ℕ) : ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, ω ∈ I j → ω ∈ E → ∀ n,
        ‖WithLp.toLp 2 ((run ω n).1.1 - θ)‖ ≤ 3*δ/4 ∧ leverage (run ω n).1.2 (v n ω) ≤ 4) ∧
      (∀ᵐ ω ∂μ, 1-R*(j:ℝ)^(-ν/2) ≤ μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω) := by
    classical
    by_cases hne : (I j).Nonempty
    · obtain ⟨x,hx⟩ := hne
      obtain ⟨_,hjp,hlg⟩ := hj j x hx
      let g := fun ω => if ω ∈ I j then ω else x
      let t := fun ω => s (g ω)
      have htm : Measurable[F 0] t := by
        have ht : t = (I j).piecewise s (fun _ => s x) := by
          funext ω
          by_cases h : ω ∈ I j <;> simp [t,g,h,Set.piecewise]
        rw [ht]
        exact hm.piecewise (hI j) measurable_const
      have hgin (ω) : g ω ∈ I j := by unfold g; split <;> assumption
      have htlo (ω) : quadraticLower (j:ℝ) (t ω).1.2 := by
        intro y
        exact (mul_le_mul_of_nonneg_right (hgin ω).2.1
          (show 0 ≤ y ⬝ᵥ y from Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).trans (hlow (g ω) y)
      have htv (ω) : energy (t ω).1.2 ((t ω).1.1-θ) / (j:ℝ) ≤ (3*δ/2)^2/16 := by
        apply (div_le_iff₀ hjp).mpr
        apply (hgin ω).1.2.trans
        nlinarith only [mul_le_mul_of_nonneg_left (hj j (g ω) (hgin ω)).1 (sq_nonneg δ),
          mul_nonneg (sq_nonneg δ) hjp.le]
      have hth (ω) : 1+physicalHistorySquare 0 q (t ω) ≤ b*(j:ℝ) := by
        apply (hgin ω).1.1.trans
        linarith only [mul_le_mul_of_nonneg_left (hj j (g ω) (hgin ω)).1 hb.le]
      obtain ⟨E,hE,hgood,hprob⟩ := hwk μ F t r w j hjp hlg htm (fun ω => hi (g ω)) htlo
        htv hth hrm hry hwm hmean hnoise
      refine ⟨E,hE,?_,hprob⟩
      filter_upwards [hgood,hgain] with ω hgood' hg'
      intro hω hmem n
      have ht : t ω = s ω := by simp [t,g,hω]
      rw [ht] at hgood'
      rw [show 3*δ/4 = 3*δ/2/2 by ring]
      exact hgood' hmem hg' n
    · refine ⟨Set.univ,MeasurableSet.univ,ae_of_all μ (fun ω hω => (hne ⟨ω,hω⟩).elim),?_⟩
      rw [Set.indicator_univ,condExp_const (F.le 0)]
      exact ae_of_all μ fun _ => sub_le_self _ (by positivity)
  choose E hE hgood hprob using events
  obtain ⟨hme,hpr⟩ := strata μ F L G I E R ν hR hs hI hE
    (fun ω hω => ⟨⌊L ω⌋₊,hω,Nat.floor_le (hLp ω).le,Nat.lt_floor_add_one _⟩)
    (fun j ω hω => ⟨hLp ω,(hj j ω hω).1⟩) hprob
  refine ⟨_,hme,?_,hpr.mono fun ω hω hx hy => hω ⟨hx,hy⟩⟩
  filter_upwards [ae_all_iff.mpr hgood] with ω hω
  intro hx
  obtain ⟨j,hj,he⟩ := mem_iUnion.mp hx
  exact hω j hj he
end TAC.Fir12
