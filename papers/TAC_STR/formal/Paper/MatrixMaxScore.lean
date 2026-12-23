import Paper.MatrixMaxBudget
import LegacyPaper002.PredictableMoment
import LegacyPaper002.FirStoppedScore

set_option autoImplicit false
namespace GramCov
open Real Matrix RLS MeasureTheory ProbabilityTheory Filter Set
open scoped MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology ENNReal

noncomputable def matrixmaxRetainedWhitened {Ω : Type*} {d : ℕ}
    (C : Ω → Mat d) (v : ℕ → Ω → Vec d) (τ : Ω → ℕ) (n : ℕ) (ω : Ω) : Vec d :=
  C ω *ᵥ (if n<τ ω then v n ω else 0)

theorem matrixmax_retained_whitened_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {d : ℕ} (F : Filtration ℕ mΩ) (C : Ω → Mat d) (hC : Measurable[F 0] C)
    (v : ℕ → Ω → Vec d) (hv : ∀ j,Measurable[F j] (v j))
    (τ : Ω → ℕ) (hτ : Measurable[F 0] τ) (j : ℕ) :
    Measurable[F j] (matrixmaxRetainedWhitened C v τ j) := by
  have hS : MeasurableSet[F j] {ω | j<τ ω} :=
    F.mono (Nat.zero_le j) _ (measurableSet_lt measurable_const hτ)
  exact @Paper002.measurable_matrix_mulVec Ω (F j) d C _
    (hC.mono (F.mono (Nat.zero_le j)) le_rfl) ((hv j).ite hS measurable_const)

theorem matrixmax_retained_whitened_sum {Ω : Type*} {d : ℕ}
    (C : Ω → Mat d) (v : ℕ → Ω → Vec d) (τ : Ω → ℕ) (w : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    Paper002.Moment.predictableSum (matrixmaxRetainedWhitened C v τ) w n ω=
      C ω *ᵥ Paper002.Moment.predictableSum v w (min n (τ ω)) ω := by
  have hfilter : (Finset.range n).filter (fun j => j<τ ω)=Finset.range (min n (τ ω)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range,lt_min_iff]
  simp only [Paper002.Moment.predictableSum,matrixmaxRetainedWhitened]
  have he : (∑ j ∈ Finset.range n, w (j+1) ω • (C ω *ᵥ (if j<τ ω then v j ω else 0)))=
      ∑ j ∈ Finset.range n, if j<τ ω then C ω *ᵥ (w (j+1) ω • v j ω) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j<τ ω <;> simp only [hj,if_true,if_false,Matrix.mulVec_zero,smul_zero,Matrix.mulVec_smul]
  rw [he,← Finset.sum_filter,hfilter,Matrix.mulVec_sum]

theorem matrixmax_retained_whitened_budget {Ω : Type*} {d : ℕ}
    (B : Ω → Mat d) (hB : ∀ ω,(B ω).PosDef) (v : ℕ → Ω → Vec d)
    (τ : Ω → ℕ) (K : ℝ)
    (hbudget : ∀ ω,(∑ j ∈ Finset.range (τ ω), vecMulVec (v j ω) (v j ω))≤K • B ω)
    (N : ℕ) (ω : Ω) :
    (∑ j ∈ Finset.range N,
      ‖WithLp.toLp 2 (matrixmaxRetainedWhitened (fun ω => Paper002.Moment.inverseSqrt (B ω)) v τ j ω)‖^2)≤
      (d:ℝ)*K := by
  let C : Mat d := Paper002.Moment.inverseSqrt (B ω)
  have hrow (i : Fin d) : (∑ j ∈ Finset.range (τ ω),(C i ⬝ᵥ v j ω)^2)≤K := by
    have h := matrixmax_whitened_total_budget (B ω) (hB ω)
      (fun j => vecMulVec (v j ω) (v j ω)) (τ ω) K (hbudget ω) i
    simpa only [outer_action,dotProduct_smul,smul_eq_mul,dotProduct_comm,pow_two,C] using h
  have hstop (i : Fin d) :
      (∑ j ∈ Finset.range N, if j<τ ω then (C i ⬝ᵥ v j ω)^2 else 0)≤K :=
    (Paper002.Moment.stopped_budget_sum (fun j (_ : Ω) => (C i ⬝ᵥ v j ω)^2)
      (fun j _ => sq_nonneg _) τ N ω).trans (hrow i)
  calc
    _ = ∑ j ∈ Finset.range N, ∑ i : Fin d,
        if j<τ ω then (C i ⬝ᵥ v j ω)^2 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Paper002.coordinate_square_euclidean]
      dsimp only [Paper002.coordinateSquare,matrixmaxRetainedWhitened]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hj : j<τ ω <;> simp only [hj,if_true,if_false,
        sq,dotProduct_zero,zero_mul,Matrix.mulVec,C]
    _ = ∑ i : Fin d, ∑ j ∈ Finset.range N,
        if j<τ ω then (C i ⬝ᵥ v j ω)^2 else 0 := Finset.sum_comm
    _ ≤ ∑ _i : Fin d,K := Finset.sum_le_sum (fun i _ => hstop i)
    _ = (d:ℝ)*K := by simp

theorem matrixmax_actual_whitened_score_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {d : ℕ} (F : Filtration ℕ mΩ)
    (B : Ω → Mat d) (hBm : Measurable[F 0] B) (hB : ∀ ω,(B ω).PosDef)
    (v : ℕ → Ω → Vec d) (hv : ∀ j,Measurable[F j] (v j))
    (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w (j+1)))
    (τ : Ω → ℕ) (hτ : Measurable[F 0] τ) (K s C₂ Cₛ : ℝ)
    (hs : 2<s) (hC₂ : 0≤C₂) (hCₛ : 0≤Cₛ)
    (hbudget : ∀ ω,(∑ j ∈ Finset.range (τ ω), vecMulVec (v j ω) (v j ω))≤K • B ω)
    (hmean : ∀ j,μ[w (j+1)|F j]=ᵐ[μ] fun _ => 0)
    (hsecond : ∀ j,Paper002.positiveConditionalMoment (F j) μ
      (fun ω => ENNReal.ofReal (w (j+1) ω^2))≤ᵐ[μ] fun _ => ENNReal.ofReal C₂)
    (hhigh : ∀ j,Paper002.positiveConditionalMoment (F j) μ
      (fun ω => ENNReal.ofReal (|w (j+1) ω|^s))≤ᵐ[μ] fun _ => ENNReal.ofReal Cₛ) :
    Paper002.positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ,
      ENNReal.ofReal (‖WithLp.toLp 2 (Paper002.Moment.inverseSqrt (B ω) *ᵥ
        Paper002.Moment.predictableSum v w (min n (τ ω)) ω)‖^s))≤ᵐ[μ]
      fun _ => ENNReal.ofReal (Paper002.Moment.vectorConstant d s C₂ Cₛ*((d:ℝ)*K)^(s/2)) := by
  let C : Ω → Mat d := fun ω => Paper002.Moment.inverseSqrt (B ω)
  have hC : Measurable[F 0] C := Paper002.Moment.inverse_sqrt_measurable (mΩ := F 0) B hBm hB
  let u := matrixmaxRetainedWhitened C v τ
  have hu (j : ℕ) : Measurable[F j] (u j) :=
    matrixmax_retained_whitened_measurable F C hC v hv τ hτ j
  have hb (N : ℕ) (ω : Ω) : (∑ j ∈ Finset.range N,‖WithLp.toLp 2 (u j ω)‖^2)≤(d:ℝ)*K :=
    matrixmax_retained_whitened_budget B hB v τ K hbudget N ω
  have hm := Paper002.Moment.predictable_random_budget_high_moment (μ := μ) F u w hu hw
    (fun _ => (d:ℝ)*K) measurable_const hb s C₂ Cₛ hs hC₂ hCₛ hmean hsecond hhigh
  simpa only [u,matrixmax_retained_whitened_sum,C] using hm

theorem matrixmax_actual_whitened_score_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {d : ℕ} (F : Filtration ℕ mΩ)
    (B : Ω → Mat d) (hBm : Measurable[F 0] B) (hB : ∀ ω,(B ω).PosDef)
    (v : ℕ → Ω → Vec d) (hv : ∀ j,Measurable[F j] (v j))
    (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w (j+1)))
    (τ : Ω → ℕ) (hτ : Measurable[F 0] τ) (K s C₂ Cₛ δ : ℝ)
    (hK : 0≤K) (hs : 2<s) (hC₂ : 0≤C₂) (hCₛ : 0≤Cₛ) (hδ : 0<δ)
    (hbudget : ∀ ω,(∑ j ∈ Finset.range (τ ω), vecMulVec (v j ω) (v j ω))≤K • B ω)
    (hmean : ∀ j,μ[w (j+1)|F j]=ᵐ[μ] fun _ => 0)
    (hsecond : ∀ j,Paper002.positiveConditionalMoment (F j) μ
      (fun ω => ENNReal.ofReal (w (j+1) ω^2))≤ᵐ[μ] fun _ => ENNReal.ofReal C₂)
    (hhigh : ∀ j,Paper002.positiveConditionalMoment (F j) μ
      (fun ω => ENNReal.ofReal (|w (j+1) ω|^s))≤ᵐ[μ] fun _ => ENNReal.ofReal Cₛ) :
    μ[({ω | ∃ t : ℕ,t≤τ ω ∧ δ≤‖WithLp.toLp 2 (Paper002.Moment.inverseSqrt (B ω) *ᵥ
        Paper002.Moment.predictableSum v w t ω)‖}).indicator (fun _ => (1:ℝ)) | F 0]≤ᵐ[μ]
      fun _ => (Paper002.Moment.vectorConstant d s C₂ Cₛ*(d:ℝ)^(s/2))*K^(s/2)/δ^s := by
  let C : Ω → Mat d := fun ω => Paper002.Moment.inverseSqrt (B ω)
  have hC : Measurable[F 0] C := Paper002.Moment.inverse_sqrt_measurable (mΩ := F 0) B hBm hB
  let u := matrixmaxRetainedWhitened C v τ
  have hu (j : ℕ) : Measurable[F j] (u j) :=
    matrixmax_retained_whitened_measurable F C hC v hv τ hτ j
  let U : ℕ → Ω → Vec d := fun n ω => C ω *ᵥ Paper002.Moment.predictableSum v w (min n (τ ω)) ω
  have hU (n : ℕ) : Measurable (U n) := by
    have h := Finset.measurable_sum (Finset.range n) (fun j _ =>
      ((hw j).mono (F.le (j+1)) le_rfl).smul ((hu j).mono (F.le j) le_rfl))
    have he : U n=(fun ω => Paper002.Moment.predictableSum u w n ω) := by
      funext ω
      exact (matrixmax_retained_whitened_sum C v τ w n ω).symm
    rw [he]
    simpa only [Paper002.Moment.predictableSum,Finset.sum_apply] using h
  have hm := matrixmax_actual_whitened_score_moment μ F B hBm hB v hv w hw τ hτ
    K s C₂ Cₛ hs hC₂ hCₛ hbudget hmean hsecond hhigh
  have hconst : 0≤Paper002.Moment.vectorConstant d s C₂ Cₛ*((d:ℝ)*K)^(s/2) := by
    have hp := (Paper002.Moment.maximal_constant_pos hs hC₂ hCₛ).le
    dsimp only [Paper002.Moment.vectorConstant]
    positivity
  have htail := Paper002.Moment.FirStoppedScore.conditional_process_maximal_markov
    (F 0) μ (F.le 0) U hU s δ _ (by linarith) hδ hconst hm
  have hE : {ω | ∃ t : ℕ,t≤τ ω ∧ δ≤‖WithLp.toLp 2 (C ω *ᵥ Paper002.Moment.predictableSum v w t ω)‖}=
      {ω | ∃ n : ℕ,δ≤‖WithLp.toLp 2 (U n ω)‖} := by
    ext ω
    constructor
    · rintro ⟨t,ht,h⟩
      refine ⟨t,?_⟩
      simpa only [U,min_eq_left ht] using h
    · rintro ⟨n,h⟩
      exact ⟨min n (τ ω),min_le_right _ _,h⟩
  rw [← hE] at htail
  simpa only [C,Real.mul_rpow (Nat.cast_nonneg d) hK,mul_assoc] using htail

theorem matrixmax_square_below_high_power (x s : ℝ) (hs : 2<s) : x^2≤1+|x|^s := by
  by_cases hx : |x|≤1
  · have hsq : x^2≤1 := by nlinarith [sq_abs x,abs_nonneg x]
    linarith [Real.rpow_nonneg (abs_nonneg x) s]
  · have hp := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hx)) hs.le
    rw [Real.rpow_two,sq_abs] at hp
    linarith

theorem matrixmax_conditional_second_from_high {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (w : Ω → ℝ) (hw : Measurable w) (s K : ℝ) (hs : 2<s) (hK : 0≤K)
    (hhigh : Paper002.positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (|w ω|^s))≤ᵐ[μ]
      fun _ => ENNReal.ofReal K) :
    Paper002.positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (w ω^2))≤ᵐ[μ]
      fun _ => ENNReal.ofReal (1+K) := by
  let X : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (|w ω|^s)
  have hX : Measurable X := ((continuous_abs.measurable.comp hw).pow_const s).ennreal_ofReal
  have hpoint : (fun ω => ENNReal.ofReal (w ω^2))≤ᵐ[μ] fun ω => (1:ℝ≥0∞)+X ω :=
    ae_of_all μ fun ω => by
      have h := ENNReal.ofReal_le_ofReal (matrixmax_square_below_high_power (w ω) s hs)
      simpa only [ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (abs_nonneg _) _),
        ENNReal.ofReal_one,X] using h
  have hmono := Paper002.Moment.positive_moment_mono m μ hm _ _
    ((hw.pow_const 2).ennreal_ofReal) (measurable_const.add hX) hpoint
  have hadd := Paper002.Moment.positive_moment_add m μ hm (fun _ => (1:ℝ≥0∞)) X measurable_const hX
  have hone := Paper002.positive_moment_const m μ hm (1:ℝ≥0∞)
  filter_upwards [hmono,hadd,hone,hhigh] with ω hmono hadd hone hhigh
  rw [hadd,hone] at hmono
  have he : ENNReal.ofReal (1+K)=(1:ℝ≥0∞)+ENNReal.ofReal K := by
    rw [ENNReal.ofReal_add zero_le_one hK,ENNReal.ofReal_one]
  rw [he]
  exact hmono.trans (add_le_add_left hhigh 1)

-- Only the original conditional high moment and mean-zero noise are needed.
theorem matrixmax_source_noise_whitened_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {d : ℕ} (F : Filtration ℕ mΩ)
    (B : Ω → Mat d) (hBm : Measurable[F 0] B) (hB : ∀ ω,(B ω).PosDef)
    (v : ℕ → Ω → Vec d) (hv : ∀ j,Measurable[F j] (v j))
    (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w (j+1)))
    (τ : Ω → ℕ) (hτ : Measurable[F 0] τ) (K s Cₛ δ : ℝ)
    (hK : 0≤K) (hs : 2<s) (hCₛ : 0≤Cₛ) (hδ : 0<δ)
    (hbudget : ∀ ω,(∑ j ∈ Finset.range (τ ω), vecMulVec (v j ω) (v j ω))≤K • B ω)
    (hmean : ∀ j,μ[w (j+1)|F j]=ᵐ[μ] fun _ => 0)
    (hhigh : ∀ j,Paper002.positiveConditionalMoment (F j) μ
      (fun ω => ENNReal.ofReal (|w (j+1) ω|^s))≤ᵐ[μ] fun _ => ENNReal.ofReal Cₛ) :
    μ[({ω | ∃ t : ℕ,t≤τ ω ∧ δ≤‖WithLp.toLp 2 (Paper002.Moment.inverseSqrt (B ω) *ᵥ
        Paper002.Moment.predictableSum v w t ω)‖}).indicator (fun _ => (1:ℝ)) | F 0]≤ᵐ[μ]
      fun _ => (Paper002.Moment.vectorConstant d s (1+Cₛ) Cₛ*(d:ℝ)^(s/2))*K^(s/2)/δ^s := by
  have hsecond (j : ℕ) := matrixmax_conditional_second_from_high (F j) μ (F.le j) (w (j+1))
    ((hw j).mono (F.le (j+1)) le_rfl) s Cₛ hs hCₛ (hhigh j)
  exact matrixmax_actual_whitened_score_tail μ F B hBm hB v hv w hw τ hτ
    K s (1+Cₛ) Cₛ δ hK hs (by positivity) hCₛ hδ hbudget hmean hsecond hhigh

theorem matrixmax_inverse_norm_transfer {d : ℕ} (A B I : Mat d)
    (hA : A.PosDef) (hB : B.PosDef) (hI : I.PosDef) (N : Vec d)
    (c ell ε : ℝ) (hc : 0<c) (hell : 0<ell) (hε : 0≤ε)
    (hAB : A≤B) (hBI : c • B≤I) (hBell : ell • (1:Mat d)≤B)
    (hscore : ε≤‖WithLp.toLp 2 (I⁻¹ *ᵥ N)‖) :
    ε*c*Real.sqrt ell≤‖WithLp.toLp 2 (Paper002.Moment.inverseSqrt A *ᵥ N)‖ := by
  have hquad (x : Vec d) : 1*(x ⬝ᵥ (A *ᵥ x))≤x ⬝ᵥ (B *ᵥ x) := by
    have h := (Matrix.le_iff.mp hAB).2 x
    simp only [star_trivial,Matrix.sub_mulVec,dotProduct_sub] at h
    linarith
  have henergy := Paper002.Moment.inverse_energy_comparison A B hA hB 1 zero_lt_one hquad N
  simp only [inv_one,one_mul] at henergy
  have hinv := matrixmax_inverse_score_bound B I hB hI c ell hc hell hBI hBell N
  have hnorm := Paper002.Moment.inverse_sqrt_energy A hA N
  have hmul := (le_div_iff₀ (mul_pos (mul_pos hc hc) hell)).mp hinv
  have hsquare := (sq_le_sq₀ hε (norm_nonneg _)).mpr hscore
  have hpow : (ε*c*Real.sqrt ell)^2≤
      ‖WithLp.toLp 2 (Paper002.Moment.inverseSqrt A *ᵥ N)‖^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hell.le,hnorm]
    have h := mul_le_mul_of_nonneg_right hsquare (mul_nonneg (sq_nonneg c) hell.le)
    nlinarith
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hpow

-- The tested event is the actual inverse score on G in a measurable layer.
-- Its probability is derived from the noise assumptions, not supplied as input.
theorem matrixmax_actual_layer_score_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {d : ℕ} (F : Filtration ℕ mΩ)
    (A : Ω → Mat d) (hAm : Measurable[F 0] A) (hA : ∀ ω,(A ω).PosDef)
    (B I : ℕ → Ω → Mat d) (hIm : ∀ t,Measurable (I t))
    (hB : ∀ t ω,(B t ω).PosDef) (hI : ∀ t ω,(I t ω).PosDef)
    (E : ℕ → Set Ω) (hE : ∀ t,MeasurableSet (E t)) (G : Set Ω) (hG : MeasurableSet G)
    (v : ℕ → Ω → Vec d) (hv : ∀ j,Measurable[F j] (v j))
    (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w (j+1)))
    (τ : Ω → ℕ) (hτ : Measurable[F 0] τ) (K s Cₛ c ell ε : ℝ)
    (hK : 0≤K) (hs : 2<s) (hCₛ : 0≤Cₛ) (hc : 0<c) (hell : 0<ell) (hε : 0<ε)
    (hbudget : ∀ ω,(∑ j ∈ Finset.range (τ ω), vecMulVec (v j ω) (v j ω))≤K • A ω)
    (hAB : ∀ t ω,t≤τ ω → ω∈E t → ω∈G → A ω≤B t ω)
    (hBI : ∀ t ω,t≤τ ω → ω∈E t → ω∈G → c • B t ω≤I t ω)
    (hBell : ∀ t ω,t≤τ ω → ω∈E t → ω∈G → ell • (1:Mat d)≤B t ω)
    (hmean : ∀ j,μ[w (j+1)|F j]=ᵐ[μ] fun _ => 0)
    (hhigh : ∀ j,Paper002.positiveConditionalMoment (F j) μ
      (fun ω => ENNReal.ofReal (|w (j+1) ω|^s))≤ᵐ[μ] fun _ => ENNReal.ofReal Cₛ) :
    μ[({ω | ∃ t : ℕ,t≤τ ω ∧ ω∈E t ∧ ω∈G ∧
        ε≤‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ Paper002.Moment.predictableSum v w t ω)‖}).indicator
      (fun _ => (1:ℝ)) | F 0]≤ᵐ[μ]
      fun _ => (Paper002.Moment.vectorConstant d s (1+Cₛ) Cₛ*(d:ℝ)^(s/2))*K^(s/2)/
        (ε*c*Real.sqrt ell)^s := by
  let N := Paper002.Moment.predictableSum v w
  have hNm (t : ℕ) : Measurable (N t) := by
    have h := Finset.measurable_sum (Finset.range t) (fun j _ =>
      ((hw j).mono (F.le (j+1)) le_rfl).smul ((hv j).mono (F.le j) le_rfl))
    simpa only [N,Paper002.Moment.predictableSum,Finset.sum_apply] using h
  have hscorem (t : ℕ) := Paper002.Moment.euclidean_norm_measurable _
    (Paper002.measurable_matrix_mulVec d (fun ω => (I t ω)⁻¹) (N t)
      ((Paper002.measurable_matrix_inverse d).comp (hIm t)) (hNm t))
  have hCm := Paper002.Moment.inverse_sqrt_measurable (mΩ := F 0) A hAm hA
  have hwhitem (t : ℕ) := Paper002.Moment.euclidean_norm_measurable _
    (Paper002.measurable_matrix_mulVec d (fun ω => Paper002.Moment.inverseSqrt (A ω)) (N t)
      (hCm.mono (F.le 0) le_rfl) (hNm t))
  let S : Set Ω := {ω | ∃ t : ℕ,t≤τ ω ∧ ω∈E t ∧ ω∈G ∧
    ε≤‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ N t ω)‖}
  let T : Set Ω := {ω | ∃ t : ℕ,t≤τ ω ∧
    ε*c*Real.sqrt ell≤‖WithLp.toLp 2 (Paper002.Moment.inverseSqrt (A ω) *ᵥ N t ω)‖}
  have hSm : MeasurableSet S := by
    simp only [S,Set.setOf_exists,Set.setOf_and]
    exact MeasurableSet.iUnion (fun t =>
      (measurableSet_le measurable_const (hτ.mono (F.le 0) le_rfl)).inter
        ((hE t).inter (hG.inter (measurableSet_le measurable_const (hscorem t)))))
  have hTm : MeasurableSet T := by
    simp only [T,Set.setOf_exists,Set.setOf_and]
    exact MeasurableSet.iUnion (fun t =>
      (measurableSet_le measurable_const (hτ.mono (F.le 0) le_rfl)).inter
        (measurableSet_le measurable_const (hwhitem t)))
  have hsub : S⊆T := by
    rintro ω ⟨t,ht,hEt,hGt,hscore⟩
    refine ⟨t,ht,?_⟩
    exact matrixmax_inverse_norm_transfer (A ω) (B t ω) (I t ω) (hA ω) (hB t ω) (hI t ω)
      (N t ω) c ell ε hc hell hε.le (hAB t ω ht hEt hGt) (hBI t ω ht hEt hGt)
      (hBell t ω ht hEt hGt) hscore
  have hind : S.indicator (fun _ => (1:ℝ))≤T.indicator (fun _ => (1:ℝ)) := by
    intro ω
    by_cases hω : ω∈S
    · rw [Set.indicator_of_mem hω,Set.indicator_of_mem (hsub hω)]
    · rw [Set.indicator_of_notMem hω]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hmono := condExp_mono (μ := μ) (m := F 0)
    ((integrable_const (1:ℝ)).indicator hSm) ((integrable_const (1:ℝ)).indicator hTm) (ae_of_all μ hind)
  have htail := matrixmax_source_noise_whitened_tail μ F A hAm hA v hv w hw τ hτ
    K s Cₛ (ε*c*Real.sqrt ell) hK hs hCₛ (by positivity) hbudget hmean hhigh
  exact hmono.trans htail

end GramCov
