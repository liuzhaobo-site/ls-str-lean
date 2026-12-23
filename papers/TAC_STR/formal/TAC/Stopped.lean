import LegacyPaper002.FirNonexit
import LegacyPaper002.NoiseStopProbability
import LegacyPaper002.NoiseReplacement
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open Paper002.Moment.FirStoppedScore
open scoped ENNReal ProbabilityTheory Topology
namespace TAC.Stopped
universe u
variable {d : ℕ}

/-- FIR comparison, lines 621–624. η = √δ. -/
theorem increment (v z x : Vec d) (H : Mat d) (η : ℝ)
    (he : 0 ≤ η) (he1 : η ≤ 1) (hp : H.PosSemidef)
    (hz : (x ⬝ᵥ z)^2 ≤ x ⬝ᵥ (H *ᵥ x))
    (hv : (x ⬝ᵥ (v-z))^2 ≤ η^2*(x ⬝ᵥ (H *ᵥ x))) :
    let D := vecMulVec z z + (3*η) • H
    let M := vecMulVec v v
    x ⬝ᵥ (M *ᵥ x) ≤ x ⬝ᵥ (D *ᵥ x) ∧
    x ⬝ᵥ (D *ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) + 6*η*(x ⬝ᵥ (H *ᵥ x)) := by
  simp only [add_mulVec,dotProduct_add,outer_quadratic,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  have hh : 0 ≤ x ⬝ᵥ (H *ᵥ x) := by simpa using hp.2 x
  rw [dotProduct_sub] at hv
  have h1 := mul_le_mul_of_nonneg_left hz (sq_nonneg η)
  have h2 := mul_le_mul_of_nonneg_right (show η^2 ≤ η by nlinarith) hh
  rcases he.eq_or_lt with h|h
  · subst η
    have heq : x ⬝ᵥ v = x ⬝ᵥ z := by nlinarith
    simp [heq]
  have ha : 2*(x ⬝ᵥ z)*(x ⬝ᵥ v-x ⬝ᵥ z) ≤ 2*η*(x ⬝ᵥ (H *ᵥ x)) := by
    apply le_of_mul_le_mul_left _ h
    nlinarith only [h1,hv,sq_nonneg (η*(x ⬝ᵥ z)-(x ⬝ᵥ v-x ⬝ᵥ z))]
  have hb : -2*(x ⬝ᵥ z)*(x ⬝ᵥ v-x ⬝ᵥ z) ≤ 2*η*(x ⬝ᵥ (H *ᵥ x)) := by
    apply le_of_mul_le_mul_left _ h
    nlinarith only [h1,hv,sq_nonneg (η*(x ⬝ᵥ z)+(x ⬝ᵥ v-x ⬝ᵥ z))]
  constructor
  · nlinarith only [ha,hv,h2]
  · nlinarith only [hb,sq_nonneg (x ⬝ᵥ v-x ⬝ᵥ z),mul_nonneg he hh]

theorem compare (A : Mat d) (H D : ℕ → Mat d) (v z : ℕ → Vec d) (η ρ : ℝ)
    (he : 0 ≤ η) (he1 : η ≤ 1) (hsmall : 12*η ≤ 1-ρ)
    (hp : ∀ j, (H j).PosSemidef)
    (hD : ∀ j, D j = vecMulVec (z j) (z j) + (3*η) • H j)
    (n : ℕ) (x : Vec d)
    (hz : ∀ j < n, (x ⬝ᵥ z j)^2 ≤ x ⬝ᵥ (H j *ᵥ x))
    (hv : ∀ j < n, (x ⬝ᵥ (v j-z j))^2 ≤ η^2*(x ⬝ᵥ (H j *ᵥ x)))
    (hb : (1-ρ)*(∑ j ∈ Finset.range n, x ⬝ᵥ (H j *ᵥ x)) ≤
      x ⬝ᵥ (informationPrefix A D n *ᵥ x)) :
    1/2 * (x ⬝ᵥ (informationPrefix A D n *ᵥ x)) ≤
      x ⬝ᵥ (informationPrefix A (fun j => vecMulVec (v j) (v j)) n *ᵥ x) := by
  have hh : 0 ≤ ∑ j ∈ Finset.range n, x ⬝ᵥ (H j *ᵥ x) :=
    Finset.sum_nonneg fun j _ => by simpa using (hp j).2 x
  have hs : (∑ j ∈ Finset.range n, x ⬝ᵥ (D j *ᵥ x)) ≤
      ∑ j ∈ Finset.range n, (x ⬝ᵥ (vecMulVec (v j) (v j) *ᵥ x) + 6*η*(x ⬝ᵥ (H j *ᵥ x))) := by
    apply Finset.sum_le_sum
    intro j hj
    rw [hD]
    exact (increment _ _ _ _ η he he1 (hp j) (hz j (Finset.mem_range.mp hj))
      (hv j (Finset.mem_range.mp hj))).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  rw [information_prefix_quadratic] at hb
  rw [information_prefix_quadratic,information_prefix_quadratic]
  linarith only [hs,hb,mul_le_mul_of_nonneg_right hsmall hh]

/-- FIR safea, lines 621–634. The event includes the endpoint, while
increment domination is required only strictly before stopping. -/
theorem safea (d : ℕ) (s Ks δ ρ : ℝ) (hs : 2 < s) (hδ : 0 < δ)
    (hδ1 : √δ ≤ 1) (hsmall : 12*√δ ≤ 1-ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
      (S : Ω → WithTop ℕ) (v z e : ℕ → Ω → Vec d) (H D : ℕ → Ω → Mat d)
      (A : Ω → Mat d) (w : ℕ → Ω → ℝ) (B L : ℝ),
      Measurable[F 0] A → (∀ ω, (A ω).PosDef) →
      (∀ n, Measurable[F 0] (D n)) → (∀ n ω, (H n ω).PosSemidef) →
      (∀ n, Measurable[F n] (v n)) → (∀ n, Measurable (e n)) →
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
      0 < L → (∀ ω, quadraticLower L (A ω)) →
      (∀ ω, (e 0 ω ⬝ᵥ (A ω *ᵥ e 0 ω)) / L ≤ δ ^ 2 / 16) →
      (∀ n ω, informationPrefix (A ω) (fun j => vecMulVec (v j ω) (v j ω)) n *ᵥ e n ω =
        A ω *ᵥ e 0 ω + predictableSum v w n ω) →
      μ[({ω | ∃ n : ℕ, (n : WithTop ℕ) ≤ S ω ∧ δ/2 < ‖WithLp.toLp 2 (e n ω)‖}).indicator
        (fun _ => (1:ℝ)) | F 0] ≤ᵐ[μ] fun _ => C*L^(-s/2) := by
  obtain ⟨C,hC,hscore⟩ := stopped_score_maximal.{u} d 1 (1/2) s Ks le_rfl (by norm_num) hs
  refine ⟨C/(δ/4)^s,by positivity,?_⟩
  intro Ω mΩ μ inst F S v z e H D A w B L hA hAp hDm hHp hv hem hS hB hvB hw hmean
    hnoise hD hz hdev hb hL hlow hprior hnormal
  have hDp (j) (ω) : (D j ω).PosSemidef := by
    rw [hD]; exact (outer_positive _).add ((hHp j ω).smul (by positivity))
  have hmax := hscore μ F S v D A w B hA hAp hDm hDp hv hS hB hvB hw hmean hnoise
    (fun n ω hn x => by
      rw [one_mul,hD]
      exact (increment _ _ _ _ _ (Real.sqrt_nonneg δ) hδ1 (hHp _ _) (hz _ _ _)
        (by rw [Real.sq_sqrt hδ.le]; exact hdev _ _ hn _)).1)
    (fun n ω hn x => compare (A ω) (fun j => H j ω) (fun j => D j ω)
      (fun j => v j ω) (fun j => z j ω) _ _ (Real.sqrt_nonneg δ) hδ1 hsmall
      (fun j => hHp j ω) (fun j => hD j ω) n x (fun j _ => hz j ω x)
      (fun j hj => by
        rw [Real.sq_sqrt hδ.le]
        exact hdev j ω ((WithTop.coe_lt_coe.mpr hj).trans_le hn) x) (hb n ω x))
    L hL hlow
  let U := fun n ω => (informationPrefix (A ω)
    (fun j => completedIncrement S v D 1 j ω) n)⁻¹ *ᵥ predictableSum (retained S v) w n ω
  have hU := completed_inverse_score_measurable (μ := μ) F S v D 1 A w hA hDm hv hS hw
  have hprob := conditional_process_maximal_markov (F 0) μ (F.le 0) U hU s (δ/4)
    (C*L^(-s/2)) (by linarith) (by positivity) (by positivity) hmax
  let E := {ω | ∃ n : ℕ, (n : WithTop ℕ) ≤ S ω ∧ δ/2 < ‖WithLp.toLp 2 (e n ω)‖}
  let G := {ω | ∃ n, δ/4 ≤ ‖WithLp.toLp 2 (U n ω)‖}
  have hsub : E ⊆ G := by
    rintro ω ⟨n,hn,hbad⟩
    refine ⟨n,?_⟩
    have ht := normal_equation_norm_bound (A ω) _ (e 0 ω) (e n ω) (predictableSum v w n ω)
      L δ (hAp ω) (information_prefix_positive _ (hAp ω)
        (fun j => vecMulVec (v j ω) (v j ω)) (fun _ => outer_positive _) n) hL hδ
      (fun x => by
        rw [information_prefix_quadratic]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => by
          simpa only [star_trivial] using (outer_positive (v j ω)).2 x))
      (fun x => by simpa only [coordinateSquare, dotProduct, pow_two] using hlow ω x)
      (hprior ω) (hnormal n ω)
    unfold U
    rw [completed_information_before S v D 1 A n ω hn, retained_score_before S v w n ω hn]
    linarith
  have hE : MeasurableSet E := by
    simp only [E,setOf_exists]
    apply MeasurableSet.iUnion
    intro n
    have hns : MeasurableSet {ω | (n : WithTop ℕ) ≤ S ω} := by
      cases n with
      | zero => simp
      | succ n =>
        convert ((F.le n) _ (hS n)).compl using 1
        ext ω
        simp only [mem_setOf_eq,mem_compl_iff,not_le]
        exact ⟨fun h => lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)) h,
          next_le_stopping (S ω) n⟩
    exact hns.inter (measurableSet_lt measurable_const (euclidean_norm_measurable _ (hem n)))
  have hG : MeasurableSet G := by
    simp only [G,setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_le measurable_const
      (euclidean_norm_measurable _ (hU n))
  have hmono := condExp_mono (μ := μ) (m := F 0)
    ((integrable_const (1:ℝ)).indicator hE) ((integrable_const (1:ℝ)).indicator hG)
    (ae_of_all μ (fun ω => by
      by_cases hx : ω ∈ E
      · simp [hx,hsub hx]
      · rw [indicator_of_notMem hx]; exact indicator_nonneg (fun _ _ => zero_le_one) ω))
  apply hmono.trans
  convert hprob using 2
  ring

/-- FIR safeb, lines 629–634. Use λ/(δ√L) as the weight in the older
noise inequality, leaving the power s unchanged. -/
theorem safeb {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (lam w : ℕ → Ω → ℝ) (s K δ L : ℝ) (hs : 2 < s) (hK : 0 ≤ K)
    (hδ : 0 < δ) (hL : 0 < L) (hlarge : 1 ≤ δ*√L)
    (hlm : ∀ j, Measurable[F 0] (lam j)) (hwm : ∀ j, Measurable[F (j+1)] (w (j+1)))
    (hl0 : ∀ j ω, 0 ≤ lam j ω)
    (hwi : ∀ j, Integrable (fun ω => |w (j+1) ω|^s) μ)
    (hmom : ∀ j, μ[fun ω => |w (j+1) ω|^s | F j] ≤ᵐ[μ] fun _ => K)
    (hsum : ∀ ω, Summable (fun j => (lam j ω)^s))
    (hQ : ∀ ω, (∑' j, (lam j ω)^s) ≤ 1) :
    μ[({ω | ∃ j, δ*√L < lam j ω * |w (j+1) ω|}).indicator (fun _ => (1:ℝ)) | F 0] ≤ᵐ[μ]
      fun _ => (K/δ^s)*L^(-s/2) := by
  let b := δ*√L
  have hb : 0 < b := by unfold b; positivity
  let l := fun j ω => lam j ω/b
  let W := fun j => w (j+1)
  have hpos : 0 < s := by linarith
  have hl1 (j) (ω) : l j ω ≤ 1 := by
    have hh := ((hsum ω).le_tsum j (fun i _ => Real.rpow_nonneg (hl0 i ω) s)).trans (hQ ω)
    apply (div_le_iff₀ hb).mpr
    rw [one_mul]
    apply le_trans _ hlarge
    by_contra! hbad
    exact (not_lt_of_ge hh) (Real.one_lt_rpow hbad hpos)
  have he (ω) : (fun j => l j ω ^ ((1:ℝ)*s)) = fun j => (lam j ω)^s/b^s := by
    funext j
    rw [one_mul]; exact Real.div_rpow (hl0 j ω) hb.le s
  have hprob := noise_stop_probability μ F l W 1 s K (1/b^s) zero_le_one hpos hK
    (fun j => (hlm j).div_const b) hwm (fun j ω => div_nonneg (hl0 j ω) hb.le)
    hl1 hwi hmom (fun ω => by rw [he]; exact (hsum ω).div_const _)
    (fun ω => by rw [he,tsum_div_const]; exact div_le_div_of_nonneg_right (hQ ω) (by positivity))
  have heq : {ω | ∃ j, δ*√L < lam j ω * |w (j+1) ω|} =
      {ω | noiseTime (fun j => l j ω) (fun j => W j ω) 1 < ⊤} := by
    ext ω
    simp only [mem_setOf_eq,noise_time_finite,noiseBad,Real.rpow_neg_one]
    apply exists_congr
    intro j
    change b < lam j ω * |W j ω| ↔ 0 < lam j ω/b ∧ (lam j ω/b)⁻¹ < |W j ω|
    by_cases h : lam j ω = 0
    · simp [h, hb.not_gt]
    have hlt := lt_of_le_of_ne (hl0 j ω) (Ne.symm h)
    rw [and_iff_right (div_pos hlt hb),inv_div,div_lt_iff₀ hlt,mul_comm]
  have hc : K*(1/b^s) = K/δ^s*L^(-s/2) := by
    unfold b
    rw [Real.mul_rpow hδ.le (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,
      ← Real.rpow_mul hL.le,show (1/2:ℝ)*s=s/2 by ring,neg_div,Real.rpow_neg hL.le]
    ring
  rw [heq,← hc]
  exact hprob

/-- Simultaneous failure bound for lines 630–634 under the deterministic
conclusions of Lemma 7 and the pre-exit condition. -/
theorem simultaneous (d : ℕ) (s Ks δ ρ : ℝ) (hs : 2 < s) (hδ : 0 < δ)
    (hK : 0 ≤ Ks) (hδ1 : √δ ≤ 1) (hsmall : 12*√δ ≤ 1-ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
      (S : Ω → WithTop ℕ) (v z e : ℕ → Ω → Vec d) (H D : ℕ → Ω → Mat d)
      (A : Ω → Mat d) (w lam : ℕ → Ω → ℝ) (B L : ℝ),
      Measurable[F 0] A → (∀ ω, (A ω).PosDef) →
      (∀ n, Measurable[F 0] (D n)) → (∀ n ω, (H n ω).PosSemidef) →
      (∀ n, Measurable[F n] (v n)) → (∀ n, Measurable (e n)) →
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
      0 < L → (∀ ω, quadraticLower L (A ω)) →
      (∀ ω, (e 0 ω ⬝ᵥ (A ω *ᵥ e 0 ω)) / L ≤ δ ^ 2 / 16) →
      (∀ n ω, informationPrefix (A ω) (fun j => vecMulVec (v j ω) (v j ω)) n *ᵥ e n ω =
        A ω *ᵥ e 0 ω + predictableSum v w n ω) →
      1 ≤ δ*√L → (∀ j, Measurable[F 0] (lam j)) → (∀ j ω, 0 ≤ lam j ω) →
      (∀ ω, Summable (fun j => (lam j ω)^s)) →
      (∀ ω, (∑' j, (lam j ω)^s) ≤ 1) →
      μ[({ω | (∃ n : ℕ, (n : WithTop ℕ) ≤ S ω ∧ δ/2 < ‖WithLp.toLp 2 (e n ω)‖) ∨
        ∃ j, δ*√L < lam j ω * |w (j+1) ω|}).indicator
        (fun _ => (1:ℝ)) | F 0] ≤ᵐ[μ] fun _ => C*L^(-s/2) := by
  obtain ⟨C,hC,ha⟩ := safea.{u} d s Ks δ ρ hs hδ hδ1 hsmall
  refine ⟨C+Ks/δ^s,by positivity,?_⟩
  intro Ω mΩ μ inst F S v z e H D A w lam B L hA hAp hDm hHp hv hem hS hB hvB hw hmean
    hnoise hD hz hdev hb hL hlow hprior hnormal hlarge hlm hl0 hsum hQ
  have he := ha μ F S v z e H D A w B L hA hAp hDm hHp hv hem hS hB hvB hw hmean
    hnoise hD hz hdev hb hL hlow hprior hnormal
  have hwm (j) : Measurable (w (j+1)) := (hw j).mono (F.le _) le_rfl
  have hpow (j) : Measurable (fun ω => |w (j+1) ω|^s) :=
    (continuous_abs.measurable.comp (hwm j)).pow_const s
  have hi (j) : Integrable (fun ω => |w (j+1) ω|^s) μ :=
    positive_moment_integrable_bound (F j) (F.le j) _ (hpow j)
      (fun _ => Real.rpow_nonneg (abs_nonneg _) _) Ks (hnoise j)
  have hwprob := safeb μ F lam w s Ks δ L hs hK hδ hL hlarge hlm hw hl0 hi
    (fun j => by
      have hp := positive_moment_ofReal (F j) μ (F.le j) _ (hpow j) (hi j)
        (ae_of_all μ fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      filter_upwards [hp,hnoise j] with ω h1 h2
      rw [h1] at h2
      exact (ENNReal.ofReal_le_ofReal_iff hK).mp h2) hsum hQ
  let E := {ω | ∃ n : ℕ, (n : WithTop ℕ) ≤ S ω ∧ δ/2 < ‖WithLp.toLp 2 (e n ω)‖}
  let G := {ω | ∃ j, δ*√L < lam j ω * |w (j+1) ω|}
  have hE : MeasurableSet E := by
    simp only [E,setOf_exists]
    apply MeasurableSet.iUnion
    intro n
    have hns : MeasurableSet {ω | (n : WithTop ℕ) ≤ S ω} := by
      cases n with
      | zero => simp
      | succ n =>
        convert ((F.le n) _ (hS n)).compl using 1
        ext ω
        simp only [mem_setOf_eq,mem_compl_iff,not_le]
        exact ⟨fun h => lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)) h,
          next_le_stopping (S ω) n⟩
    exact hns.inter (measurableSet_lt measurable_const (euclidean_norm_measurable _ (hem n)))
  have hG : MeasurableSet G := by
    simp only [G,setOf_exists]
    exact MeasurableSet.iUnion fun j => measurableSet_lt measurable_const
      (((hlm j).mono (F.le 0) le_rfl).mul (continuous_abs.measurable.comp (hwm j)))
  have hsplit := conditional_event_split (F 0) μ (E ∪ G) E G (hE.union hG) hE hG Subset.rfl
  apply hsplit.trans
  filter_upwards [he,hwprob] with ω h1 h2
  rw [add_mul]
  exact add_le_add h1 h2

end TAC.Stopped
