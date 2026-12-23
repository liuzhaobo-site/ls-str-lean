import Paper.FirstExit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
namespace GramCov
open Matrix RLS MeasureTheory Filter
open scoped MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology

-- The same canonical finite-product Borel structure as Paper.ClosedLoop,
-- extended here locally to rectangular matrices used for [m,F].
local instance outerRectangularMeasurableSpace (d b : ℕ) :
    MeasurableSpace (Matrix (Fin d) (Fin b) ℝ) :=
  inferInstanceAs (MeasurableSpace (Fin d → Fin b → ℝ))
local instance outerRectangularBorelSpace (d b : ℕ) :
    BorelSpace (Matrix (Fin d) (Fin b) ℝ) :=
  inferInstanceAs (BorelSpace (Fin d → Fin b → ℝ))

noncomputable def augmentedInnovation {b : ℕ} (W : Vec b) : Vec (b+1) := Fin.cons 1 W
noncomputable def innovationSize {b : ℕ} (W : Vec b) : ℝ := ‖WithLp.toLp 2 W‖
noncomputable def innovationTail {b : ℕ} (T : ℝ) (W : Vec b) : Mat (b+1) :=
  if T < innovationSize W then vecMulVec (augmentedInnovation W) (augmentedInnovation W) else 0

theorem outer_product_identity_bound {d : ℕ} (v : Vec d) :
    vecMulVec v v ≤ (∑ i, v i^2) • (1:Mat d) := by
  apply Matrix.le_iff.mpr
  refine ⟨?_,?_⟩
  · exact ((Matrix.PosSemidef.one.smul (Finset.sum_nonneg (fun i _ => sq_nonneg (v i)))).isHermitian).sub
      (by simpa only [star_trivial] using (Matrix.posSemidef_vecMulVec_self_star v).isHermitian)
  · intro x
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v x
    simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_sub,dotProduct_smul,outer_action,dotProduct_smul,smul_eq_mul]
    have he : x ⬝ᵥ v=v ⬝ᵥ x := dotProduct_comm x v
    rw [he]
    simpa only [dotProduct,← sq] using sub_nonneg.mpr h

theorem matrix_scalar_entry_bound {d : ℕ} (A : Mat d) (a : ℝ)
    (hA : 0≤A) (hI : A≤a • (1:Mat d)) (i j : Fin d) : |A i j|≤a := by
  classical
  have he (B : Mat d) (u v : Fin d) :
      (Pi.single u (1:ℝ)) ⬝ᵥ (B *ᵥ Pi.single v (1:ℝ))=B u v := by simp
  have hd (u : Fin d) : A u u≤a := by
    have hh := (Matrix.le_iff.mp hI).2 (Pi.single u (1:ℝ))
    simp only [star_trivial,he,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one] at hh
    linarith
  have hp := hA.posSemidef.2 (Pi.single i (1:ℝ)+Pi.single j (1:ℝ))
  have hm := hA.posSemidef.2 (Pi.single i (1:ℝ)-Pi.single j (1:ℝ))
  simp only [star_trivial,Matrix.mulVec_add,Matrix.mulVec_sub,dotProduct_add,dotProduct_sub,
    add_dotProduct,sub_dotProduct,he] at hp hm
  have hs : A j i=A i j := by
    simpa only [conjTranspose_apply,star_trivial] using congrArg (fun B : Mat d => B i j) hA.posSemidef.1
  apply abs_le.mpr
  constructor <;> nlinarith [hd i,hd j]

theorem square_tail_rpow_bound (u T s : ℝ) (hT : 1≤T) (hs : 2<s) (hu : T<u) :
    1+u^2 ≤ (2*T^(2-s))*u^s := by
  have hT0 : 0<T := lt_of_lt_of_le zero_lt_one hT
  have hu0 : 0<u := hT0.trans hu
  have hp := Real.rpow_le_rpow_of_nonpos hT0 hu.le (by linarith : 2-s≤0)
  have he : u^2=u^s*u^(2-s) := by
    rw [← Real.rpow_add hu0]
    norm_num
  have hu1 : 1≤u := hT.trans hu.le
  have hsq : 1≤u^2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hu0.le s)
  rw [← he] at hm
  nlinarith

theorem innovation_tail_bound {b : ℕ} (T s : ℝ) (hT : 1≤T) (hs : 2<s) (W : Vec b) :
    0 ≤ innovationTail T W ∧ innovationTail T W≤
      ((2*T^(2-s))*innovationSize W^s) • (1:Mat (b+1)) := by
  classical
  have ha : (vecMulVec (augmentedInnovation W) (augmentedInnovation W)).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (augmentedInnovation W)
  by_cases ht : T < innovationSize W
  · rw [innovationTail,if_pos ht]
    refine ⟨ha.nonneg,(outer_product_identity_bound _).trans ?_⟩
    have he : (∑ i, augmentedInnovation W i^2)=1+innovationSize W^2 := by
      rw [show innovationSize W^2=∑ i,W i^2 by
        rw [innovationSize,euclidean_vector_norm_formula,Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (W i)))]]
      simp [augmentedInnovation,Fin.sum_univ_succ]
    rw [he]
    apply Matrix.le_iff.mpr
    rw [← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr (square_tail_rpow_bound _ T s hT hs ht))
  · rw [innovationTail,if_neg ht]
    refine ⟨le_rfl,?_⟩
    have hsize : 0 ≤ innovationSize W := norm_nonneg _
    exact (Matrix.PosSemidef.one.smul (by positivity : 0≤(2*T^(2-s))*innovationSize W^s)).nonneg


noncomputable def innovationOuter {b : ℕ} (W : Vec b) : Mat (b+1) :=
  vecMulVec (augmentedInnovation W) (augmentedInnovation W)
noncomputable def truncatedInnovation {b : ℕ} (T : ℝ) (W : Vec b) : Mat (b+1) :=
  if innovationSize W ≤ T then innovationOuter W else 0

theorem innovation_size_measurable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ}
    (W : Ω → Vec b) (hW : Measurable W) : Measurable (fun ω => innovationSize (W ω)) := by
  have he (v : Vec b) : innovationSize v = Real.sqrt (∑ i, v i ^ 2) :=
    euclidean_vector_norm_formula v
  simp_rw [he]
  fun_prop

theorem innovation_matrices_measurable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ}
    (W : Ω → Vec b) (hW : Measurable W) (T : ℝ) :
    Measurable (fun ω => innovationOuter (W ω)) ∧
    Measurable (fun ω => innovationTail T (W ω)) ∧
    Measurable (fun ω => truncatedInnovation T (W ω)) := by
  have hcoord (i : Fin (b+1)) : Measurable (fun ω => augmentedInnovation (W ω) i) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [augmentedInnovation,Fin.cons_zero] using (measurable_const : Measurable (fun _ : Ω => (1:ℝ)))
    · simpa only [augmentedInnovation,Fin.cons_succ] using (measurable_pi_apply i).comp hW
  have hA : Measurable (fun ω => innovationOuter (W ω)) := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact (hcoord i).mul (hcoord j)
  have hS := innovation_size_measurable W hW
  refine ⟨hA, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_const hS) hA measurable_const
  · exact Measurable.ite (measurableSet_le hS measurable_const) hA measurable_const

theorem innovation_power_outer_bound {b : ℕ} (W : Vec b) (s : ℝ) (hs : 2<s) :
    0 ≤ innovationOuter W ∧ innovationOuter W ≤
      (2*(1+innovationSize W^s)) • (1:Mat (b+1)) := by
  have hu : 0 ≤ innovationSize W := norm_nonneg _
  have he : (∑ i, augmentedInnovation W i^2)=1+innovationSize W^2 := by
    rw [show innovationSize W^2=∑ i,W i^2 by
      rw [innovationSize,euclidean_vector_norm_formula,Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (W i)))]]
    simp [augmentedInnovation,Fin.sum_univ_succ]
  have hb : 1+innovationSize W^2 ≤ 2*(1+innovationSize W^s) := by
    by_cases h : innovationSize W ≤ 1
    · nlinarith [Real.rpow_nonneg hu s]
    · have hp := square_tail_rpow_bound (innovationSize W) 1 s (by norm_num) hs (lt_of_not_ge h)
      norm_num at hp
      linarith
  have hpos : (innovationOuter W).PosSemidef := by
    simpa only [innovationOuter,star_trivial] using
      (Matrix.posSemidef_vecMulVec_self_star (augmentedInnovation W))
  refine ⟨hpos.nonneg,?_⟩
  unfold innovationOuter
  apply (outer_product_identity_bound _).trans
  rw [he]
  apply Matrix.le_iff.mpr
  rw [← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hb)

theorem innovation_tail_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {b : ℕ} (W : Ω → Vec b) (hW : Measurable W)
    (T s : ℝ) (hT : 1≤T) (hs : 2<s)
    (hP : Integrable (fun ω => innovationSize (W ω)^s) μ) (i j : Fin (b+1)) :
    Integrable (fun ω => innovationTail T (W ω) i j) μ := by
  have hm := (innovation_matrices_measurable W hW T).2.1
  apply (hP.const_mul (2*T^(2-s))).mono'
  · exact (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hm))).aestronglyMeasurable
  · filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact matrix_scalar_entry_bound _ _ (innovation_tail_bound T s hT hs (W ω)).1
      (innovation_tail_bound T s hT hs (W ω)).2 i j

theorem innovation_outer_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {b : ℕ} (W : Ω → Vec b) (hW : Measurable W)
    (s : ℝ) (hs : 2<s)
    (hP : Integrable (fun ω => innovationSize (W ω)^s) μ) (i j : Fin (b+1)) :
    Integrable (fun ω => innovationOuter (W ω) i j) μ := by
  have hm := (innovation_matrices_measurable W hW 1).1
  apply (((integrable_const (1:ℝ)).add hP).const_mul 2).mono'
  · exact (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hm))).aestronglyMeasurable
  · filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact matrix_scalar_entry_bound _ _ (innovation_power_outer_bound (W ω) s hs).1
      (innovation_power_outer_bound (W ω) s hs).2 i j

theorem conditional_scalar_identity {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ} (f : Ω → ℝ) :
    conditionalMatrix m μ (fun ω => f ω • (1:Mat d)) =ᵐ[μ]
      fun ω => μ[f | m] ω • (1:Mat d) := by
  classical
  have hh : ∀ᵐ ω ∂μ, ∀ i j : Fin d,
      μ[fun ω => (1:Mat d) i j * f ω | m] ω = (1:Mat d) i j * μ[f | m] ω :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => condExp_smul ((1:Mat d) i j) f m))
  filter_upwards [hh] with ω hω
  ext i j
  simpa only [conditionalMatrix,Matrix.smul_apply,smul_eq_mul,mul_comm] using hω i j

theorem conditional_innovation_tail_bound {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) {b : ℕ}
    (W : Ω → Vec b) (hW : Measurable W)
    (T s K : ℝ) (hT : 1≤T) (hs : 2<s)
    (hP : Integrable (fun ω => innovationSize (W ω)^s) μ)
    (hCE : μ[fun ω => innovationSize (W ω)^s | m] ≤ᵐ[μ] fun _ => K) :
    ∀ᵐ ω ∂μ, 0 ≤ conditionalMatrix m μ (fun ω => innovationTail T (W ω)) ω ∧
      conditionalMatrix m μ (fun ω => innovationTail T (W ω)) ω ≤
        ((2*T^(2-s))*K) • (1:Mat (b+1)) := by
  let f : Ω → ℝ := fun ω => (2*T^(2-s))*innovationSize (W ω)^s
  have hfi : Integrable f μ := hP.const_mul _
  have hTi := innovation_tail_integrable μ W hW T s hT hs hP
  have hm := conditional_matrix_mono m μ (fun ω => innovationTail T (W ω))
    (fun ω => f ω • (1:Mat (b+1))) hTi
    (fun i j => by simpa only [Matrix.smul_apply,smul_eq_mul] using hfi.mul_const ((1:Mat (b+1)) i j))
    (ae_of_all μ fun ω => (innovation_tail_bound T s hT hs (W ω)).2)
  have hn := conditional_matrix_nonnegative m μ (fun ω => innovationTail T (W ω)) hTi
    (ae_of_all μ fun ω => (innovation_tail_bound T s hT hs (W ω)).1)
  have he := conditional_scalar_identity m μ (d:=b+1) f
  have hc := condExp_smul (μ:=μ) (2*T^(2-s)) (fun ω => innovationSize (W ω)^s) m
  filter_upwards [hm,hn,he,hc,hCE] with ω hm hn he hc hCE
  refine ⟨hn,hm.trans ?_⟩
  rw [he]
  change μ[(2*T^(2-s)) • (fun ω => innovationSize (W ω)^s) | m] ω • (1:Mat (b+1)) ≤ _
  rw [hc]
  apply Matrix.le_iff.mpr
  rw [← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left hCE (by positivity : 0≤2*T^(2-s))))


-- A genuine nonnegative conditional-moment bound is given on all conditioning
-- measurable sets. This implies L1 before ordinary conditional expectation is used.
theorem nonnegative_conditional_bound_of_set_lintegrals {Ω : Type*}
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m≤mΩ) (f : Ω → ℝ) (hf : Measurable f)
    (h0 : ∀ ω, 0≤f ω) (K : ℝ) (hK : 0≤K)
    (hset : ∀ S, MeasurableSet[m] S →
      (∫⁻ ω in S, ENNReal.ofReal (f ω) ∂μ) ≤ ENNReal.ofReal K * μ S) :
    Integrable f μ ∧ μ[f | m] ≤ᵐ[μ] fun _ => K := by
  have hlin : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≤ ENNReal.ofReal K := by
    simpa using hset Set.univ MeasurableSet.univ
  have hfi : Integrable f μ :=
    ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all μ h0)).mpr
      (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  have hr (S : Set Ω) (hS : MeasurableSet[m] S) :
      (∫ ω in S, f ω ∂μ) ≤ ∫ _ in S, K ∂μ := by
    have hn : 0 ≤ᵐ[μ.restrict S] f := ae_of_all _ h0
    have hh := hset S hS
    rw [← ofReal_integral_eq_lintegral_ofReal hfi.integrableOn hn] at hh
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ S)) hh
    rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hK] at ht
    simpa only [setIntegral_const,smul_eq_mul,measureReal_def,mul_comm] using ht
  refine ⟨hfi,?_⟩
  apply ae_le_of_ae_le_trim (hm:=hm)
  apply ae_le_of_forall_setIntegral_le
    (integrable_condExp.trim hm stronglyMeasurable_condExp) (integrable_const K)
  intro S hS _
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hS,
    ← setIntegral_trim hm stronglyMeasurable_const hS,setIntegral_condExp hm hfi hS]
  exact hr S hS

noncomputable def augmentedCovariance (b : ℕ) (σ2 : ℝ) : Mat (b+1) :=
  Matrix.diagonal (Fin.cons 1 (fun _ : Fin b => σ2))

theorem conditional_augmented_covariance {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m≤mΩ) {b : ℕ} (W : Ω → Vec b) (σ2 : ℝ)
    (hmean : ∀ i, μ[fun ω => W ω i | m] =ᵐ[μ] fun _ => 0)
    (hcov : ∀ i j, μ[fun ω => W ω i*W ω j | m] =ᵐ[μ]
      fun _ => σ2*(1:Mat b) i j) :
    conditionalMatrix m μ (fun ω => innovationOuter (W ω)) =ᵐ[μ]
      fun _ => augmentedCovariance b σ2 := by
  classical
  have he (i j : Fin (b+1)) :
      μ[fun ω => innovationOuter (W ω) i j | m] =ᵐ[μ]
        fun _ => augmentedCovariance b σ2 i j := by
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp [innovationOuter,vecMulVec_apply,augmentedInnovation,augmentedCovariance,condExp_const hm]
      · have hne : (0:Fin (b+1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
        simpa [innovationOuter,vecMulVec_apply,augmentedInnovation,augmentedCovariance,Matrix.diagonal,hne] using hmean j
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa [innovationOuter,vecMulVec_apply,augmentedInnovation,augmentedCovariance,Matrix.diagonal] using hmean i
      · simpa [innovationOuter,vecMulVec_apply,augmentedInnovation,augmentedCovariance,Matrix.diagonal,Matrix.one_apply] using hcov i j
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => he i j))] with ω hω
  ext i j
  exact hω i j

theorem augmented_covariance_lower (b : ℕ) (σ2 : ℝ) :
    (min 1 σ2) • (1:Mat (b+1)) ≤ augmentedCovariance b σ2 := by
  classical
  apply Matrix.le_iff.mpr
  have he : augmentedCovariance b σ2-(min 1 σ2) • (1:Mat (b+1)) =
      Matrix.diagonal (fun i : Fin (b+1) => (Fin.cons (1:ℝ) (fun _ : Fin b => σ2) : Vec (b+1)) i-min 1 σ2) := by
    ext i j
    by_cases hij : i=j <;> simp [augmentedCovariance,Matrix.diagonal,hij]
  rw [he]
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa only [Fin.cons_zero] using sub_nonneg.mpr (min_le_left (1:ℝ) σ2)
  · simpa only [Fin.cons_succ] using sub_nonneg.mpr (min_le_right (1:ℝ) σ2)

theorem truncated_innovation_eq {b : ℕ} (T : ℝ) (W : Vec b) :
    truncatedInnovation T W = innovationOuter W-innovationTail T W := by
  classical
  by_cases ht : T < innovationSize W
  · simp [truncatedInnovation,innovationTail,innovationOuter,ht,not_le.mpr ht]
  · simp [truncatedInnovation,innovationTail,ht,le_of_not_gt ht]

theorem conditional_truncated_innovation_lower {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m≤mΩ) {b : ℕ} (W : Ω → Vec b) (hW : Measurable W)
    (T s K σ2 : ℝ) (hT : 1≤T) (hs : 2<s)
    (hP : Integrable (fun ω => innovationSize (W ω)^s) μ)
    (hCE : μ[fun ω => innovationSize (W ω)^s | m] ≤ᵐ[μ] fun _ => K)
    (hmean : ∀ i, μ[fun ω => W ω i | m] =ᵐ[μ] fun _ => 0)
    (hcov : ∀ i j, μ[fun ω => W ω i*W ω j | m] =ᵐ[μ]
      fun _ => σ2*(1:Mat b) i j)
    (hcut : (2*T^(2-s))*K ≤ (min 1 σ2)/2) :
    ∀ᵐ ω ∂μ, ((min 1 σ2)/2) • (1:Mat (b+1)) ≤
      conditionalMatrix m μ (fun ω => truncatedInnovation T (W ω)) ω := by
  have hTi := innovation_tail_integrable μ W hW T s hT hs hP
  have hAi := innovation_outer_integrable μ W hW s hs hP
  have he : conditionalMatrix m μ (fun ω => truncatedInnovation T (W ω)) =ᵐ[μ]
      fun ω => conditionalMatrix m μ (fun ω => innovationOuter (W ω)) ω-
        conditionalMatrix m μ (fun ω => innovationTail T (W ω)) ω := by
    simp_rw [truncated_innovation_eq]
    have hh : ∀ᵐ ω ∂μ, ∀ i j : Fin (b+1),
        μ[fun ω => innovationOuter (W ω) i j-innovationTail T (W ω) i j | m] ω =
        μ[fun ω => innovationOuter (W ω) i j | m] ω-
        μ[fun ω => innovationTail T (W ω) i j | m] ω :=
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => condExp_sub (hAi i j) (hTi i j) m))
    filter_upwards [hh] with ω hω
    ext i j
    exact hω i j
  have hd := conditional_augmented_covariance m μ hm W σ2 hmean hcov
  have ht := conditional_innovation_tail_bound m μ W hW T s K hT hs hP hCE
  filter_upwards [he,hd,ht] with ω he hd ht
  rw [he,hd]
  have hB : conditionalMatrix m μ (fun ω => innovationTail T (W ω)) ω ≤
      ((min 1 σ2)/2) • (1:Mat (b+1)) := by
    apply ht.2.trans
    apply Matrix.le_iff.mpr
    rw [← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hcut)
  have hh := sub_le_sub (augmented_covariance_lower b σ2) hB
  convert hh using 1
  rw [← sub_smul]
  congr 1
  ring

theorem exists_innovation_cutoff (s K σ2 : ℝ) (hs : 2<s) (hσ : 0<σ2) :
    ∃ T : ℝ, 1≤T ∧ (2*T^(2-s))*K ≤ (min 1 σ2)/2 := by
  have hδ : 0 < (min 1 σ2)/2 := div_pos (lt_min zero_lt_one hσ) (by norm_num)
  have hh := ((tendsto_rpow_neg_atTop (show 0<s-2 by linarith)).const_mul 2).mul_const K
  have he : (fun T : ℝ => (2*T^(2-s))*K) = fun T : ℝ => (2*T^(-(s-2)))*K := by
    have he : (2-s)=-(s-2) := by ring
    simp only [he]
  have ht : Tendsto (fun T : ℝ => (2*T^(2-s))*K) atTop (𝓝 0) := by
    rw [he]
    simpa using hh
  obtain ⟨T,hT,hb⟩ := ((eventually_ge_atTop (1:ℝ)).and (ht.eventually (gt_mem_nhds hδ))).exists
  exact ⟨T,hT,hb.le⟩


-- Predictable matrix conjugation, with all integrability conditions derived from
-- bounded coefficients and integrable entries rather than silently assumed.
theorem matrix_conjugate_expand {d b : ℕ} (C : Matrix (Fin d) (Fin b) ℝ)
    (A : Mat b) (i j : Fin d) :
    (C*A*Cᵀ) i j = ∑ kl : Fin b × Fin b, (C i kl.1*C j kl.2)*A kl.1 kl.2 := by
  classical
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem predictable_conjugate_integrable {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (hm : m≤mΩ) {d b : ℕ}
    (C : Ω → Matrix (Fin d) (Fin b) ℝ) (hC : ∀ i j, StronglyMeasurable[m] (fun ω => C ω i j))
    (B : ℝ) (hB : 0≤B) (hCb : ∀ ω i j, ‖C ω i j‖≤B)
    (A : Ω → Mat b) (hAi : ∀ i j, Integrable (fun ω => A ω i j) μ) (i j : Fin d) :
    Integrable (fun ω => (C ω*A ω*(C ω)ᵀ) i j) μ := by
  simp_rw [matrix_conjugate_expand]
  apply integrable_finset_sum
  intro kl _
  apply (hAi kl.1 kl.2).bdd_mul
  · exact (((hC i kl.1).mul (hC j kl.2)).mono hm).aestronglyMeasurable
  · refine ⟨B*B,fun ω => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hCb ω i kl.1) (hCb ω j kl.2) (norm_nonneg _) hB

theorem conditional_predictable_conjugate {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (hm : m≤mΩ) {d b : ℕ}
    (C : Ω → Matrix (Fin d) (Fin b) ℝ) (hC : ∀ i j, StronglyMeasurable[m] (fun ω => C ω i j))
    (B : ℝ) (hB : 0≤B) (hCb : ∀ ω i j, ‖C ω i j‖≤B)
    (A : Ω → Mat b) (hAi : ∀ i j, Integrable (fun ω => A ω i j) μ) :
    conditionalMatrix m μ (fun ω => C ω*A ω*(C ω)ᵀ) =ᵐ[μ]
      fun ω => C ω*conditionalMatrix m μ A ω*(C ω)ᵀ := by
  classical
  have he (i j : Fin d) :
      μ[fun ω => (C ω*A ω*(C ω)ᵀ) i j | m] =ᵐ[μ]
        fun ω => (C ω*conditionalMatrix m μ A ω*(C ω)ᵀ) i j := by
    let f : Fin b × Fin b → Ω → ℝ := fun kl ω => (C ω i kl.1*C ω j kl.2)*A ω kl.1 kl.2
    have hf (kl : Fin b × Fin b) : Integrable (f kl) μ := by
      apply (hAi kl.1 kl.2).bdd_mul
      · exact (((hC i kl.1).mul (hC j kl.2)).mono hm).aestronglyMeasurable
      · refine ⟨B*B,fun ω => ?_⟩
        rw [norm_mul]
        exact mul_le_mul (hCb ω i kl.1) (hCb ω j kl.2) (norm_nonneg _) hB
    have hp (kl : Fin b × Fin b) : μ[f kl | m] =ᵐ[μ]
        fun ω => (C ω i kl.1*C ω j kl.2)*conditionalMatrix m μ A ω kl.1 kl.2 :=
      condExp_mul_of_stronglyMeasurable_left ((hC i kl.1).mul (hC j kl.2)) (hf kl) (hAi kl.1 kl.2)
    have hs := condExp_finset_sum (μ:=μ) (s:=Finset.univ) (fun kl _ => hf kl) m
    have hps : ∀ᵐ ω ∂μ, ∀ kl, μ[f kl | m] ω =
      (C ω i kl.1*C ω j kl.2)*conditionalMatrix m μ A ω kl.1 kl.2 := ae_all_iff.mpr hp
    simp_rw [matrix_conjugate_expand]
    filter_upwards [hs,hps] with ω hs hps
    change μ[fun ω => ∑ kl, f kl ω | m] ω = _
    rw [show (fun ω => ∑ kl, f kl ω)=∑ kl, f kl by funext; simp]
    rw [hs]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun kl _ => hps kl)
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => he i j))] with ω hω
  ext i j
  exact hω i j

theorem matrix_conjugate_mono {d b : ℕ} (C : Matrix (Fin d) (Fin b) ℝ)
    (A B : Mat b) (hAB : A≤B) : C*A*Cᵀ ≤ C*B*Cᵀ := by
  apply Matrix.le_iff.mpr
  simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.conjTranspose_eq_transpose_of_trivial]
    using (Matrix.le_iff.mp hAB).mul_mul_conjTranspose_same C

theorem conditional_truncated_conjugate_lower {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m≤mΩ) {b d : ℕ} (W : Ω → Vec b) (hW : Measurable W)
    (C : Ω → Matrix (Fin d) (Fin (b+1)) ℝ)
    (hC : ∀ i j, StronglyMeasurable[m] (fun ω => C ω i j))
    (B : ℝ) (hB : 0≤B) (hCb : ∀ ω i j, ‖C ω i j‖≤B)
    (T s K σ2 : ℝ) (hT : 1≤T) (hs : 2<s)
    (hP : Integrable (fun ω => innovationSize (W ω)^s) μ)
    (hCE : μ[fun ω => innovationSize (W ω)^s | m] ≤ᵐ[μ] fun _ => K)
    (hmean : ∀ i, μ[fun ω => W ω i | m] =ᵐ[μ] fun _ => 0)
    (hcov : ∀ i j, μ[fun ω => W ω i*W ω j | m] =ᵐ[μ]
      fun _ => σ2*(1:Mat b) i j)
    (hcut : (2*T^(2-s))*K ≤ (min 1 σ2)/2) :
    ∀ᵐ ω ∂μ, ((min 1 σ2)/2) • (C ω*(C ω)ᵀ) ≤
      conditionalMatrix m μ (fun ω => C ω*truncatedInnovation T (W ω)*(C ω)ᵀ) ω := by
  have hTi (i j : Fin (b+1)) : Integrable (fun ω => truncatedInnovation T (W ω) i j) μ := by
    simp_rw [truncated_innovation_eq,Matrix.sub_apply]
    exact (innovation_outer_integrable μ W hW s hs hP i j).sub
      (innovation_tail_integrable μ W hW T s hT hs hP i j)
  have he := conditional_predictable_conjugate m μ hm C hC B hB hCb
    (fun ω => truncatedInnovation T (W ω)) hTi
  have hl := conditional_truncated_innovation_lower m μ hm W hW T s K σ2 hT hs hP hCE hmean hcov hcut
  filter_upwards [he,hl] with ω he hl
  rw [he]
  convert matrix_conjugate_mono (C ω) _ _ hl using 1
  simp only [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]


theorem matrix_conjugate_outer {d b : ℕ} (C : Matrix (Fin d) (Fin b) ℝ) (a : Vec b) :
    C*(vecMulVec a a)*Cᵀ = vecMulVec (C *ᵥ a) (C *ᵥ a) := by
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
  congr 1
  ext i
  simp only [Matrix.vecMul,Matrix.mulVec,Matrix.transpose_apply,dotProduct]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem matrix_vector_square_bound {d b : ℕ} (C : Matrix (Fin d) (Fin b) ℝ) (a : Vec b) :
    ∑ i, (C *ᵥ a) i^2 ≤ (∑ i, ∑ j, C i j^2)*(∑ j, a j^2) := by
  classical
  calc
    _ ≤ ∑ i, (∑ j, C i j^2)*(∑ j, a j^2) := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (C i) a
    _ = _ := by rw [Finset.sum_mul]

theorem bounded_coefficient_square_sum {d b : ℕ} (C : Matrix (Fin d) (Fin b) ℝ)
    (B : ℝ) (hCb : ∀ i j, ‖C i j‖≤B) :
    (∑ i, ∑ j, C i j^2) ≤ (d:ℝ)*(b:ℝ)*B^2 := by
  classical
  calc
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin b, B^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have hb : |C i j|≤B := by simpa only [Real.norm_eq_abs] using hCb i j
      exact sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
    _ = _ := by simp; ring

noncomputable def innovationMatrixBound (d b : ℕ) (B T : ℝ) : ℝ :=
  1+(d:ℝ)*(b+1:ℝ)*B^2*(1+T^2)

theorem innovation_matrix_bound_positive (d b : ℕ) (B T : ℝ) :
    0 < innovationMatrixBound d b B T := by
  unfold innovationMatrixBound
  positivity

theorem conjugate_truncated_innovation_bound {b d : ℕ} (T B : ℝ)
    (C : Matrix (Fin d) (Fin (b+1)) ℝ) (hCb : ∀ i j, ‖C i j‖≤B) (W : Vec b) :
    0 ≤ C*truncatedInnovation T W*Cᵀ ∧ C*truncatedInnovation T W*Cᵀ ≤
      innovationMatrixBound d b B T • (1:Mat d) := by
  classical
  by_cases ht : innovationSize W≤T
  · have hpos : (innovationOuter W).PosSemidef :=
      (innovation_power_outer_bound W 3 (by norm_num)).1.posSemidef
    have hn : 0 ≤ C*innovationOuter W*Cᵀ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hpos.mul_mul_conjTranspose_same C).nonneg
    simp only [truncatedInnovation,if_pos ht]
    refine ⟨hn,?_⟩
    rw [innovationOuter,matrix_conjugate_outer]
    apply (outer_product_identity_bound _).trans
    have hsize : 0 ≤ innovationSize W := norm_nonneg _
    have hT : 0≤T := hsize.trans ht
    have he : (∑ i, augmentedInnovation W i^2)=1+innovationSize W^2 := by
      rw [show innovationSize W^2=∑ i,W i^2 by
        rw [innovationSize,euclidean_vector_norm_formula,Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (W i)))]]
      simp [augmentedInnovation,Fin.sum_univ_succ]
    have hs := matrix_vector_square_bound C (augmentedInnovation W)
    rw [he] at hs
    have hbC : (∑ i, ∑ j, C i j^2) ≤ (d:ℝ)*(b+1:ℝ)*B^2 := by
      simpa only [Nat.cast_add,Nat.cast_one] using bounded_coefficient_square_sum C B hCb
    have hb := mul_le_mul hbC
      (show 1+innovationSize W^2≤1+T^2 by nlinarith) (by positivity : 0≤1+innovationSize W^2)
      (by positivity : 0≤(d:ℝ)*(b+1:ℝ)*B^2)
    apply Matrix.le_iff.mpr
    rw [← sub_smul]
    apply Matrix.PosSemidef.one.smul
    unfold innovationMatrixBound
    linarith [hs.trans hb]
  · simp only [truncatedInnovation,if_neg ht,Matrix.mul_zero,Matrix.zero_mul]
    exact ⟨le_rfl,(Matrix.PosSemidef.one.smul (innovation_matrix_bound_positive d b B T).le).nonneg⟩

theorem truncated_innovation_le_outer {b : ℕ} (T : ℝ) (W : Vec b) :
    truncatedInnovation T W ≤ innovationOuter W := by
  classical
  by_cases ht : innovationSize W≤T
  · simp only [truncatedInnovation,if_pos ht]
    exact le_rfl
  · simp only [truncatedInnovation,if_neg ht]
    exact (innovation_power_outer_bound W 3 (by norm_num)).1


theorem measurable_matrix_conjugate {Ω : Type*} [MeasurableSpace Ω] {b d : ℕ}
    (C : Ω → Matrix (Fin d) (Fin b) ℝ) (A : Ω → Mat b)
    (hC : Measurable C) (hA : Measurable A) :
    Measurable (fun ω => C ω*A ω*(C ω)ᵀ) := by
  classical
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  simp_rw [matrix_conjugate_expand]
  fun_prop

theorem lower_comparison_event_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (A : ℕ → Ω → Mat d) (hA : ∀ n, Measurable (A n)) (R : ℝ) :
    MeasurableSet {ω | ∀ n, A n ω ≤ R • (1:Mat d)} := by
  have he : {ω | ∀ n, A n ω ≤ R • (1:Mat d)} =
      ⋂ n, {ω | ¬ ¬ A n ω ≤ R • (1:Mat d)} := by ext ω; simp
  rw [he]
  apply MeasurableSet.iInter
  intro n
  exact (matrix_order_failure_measurable (A n) (hA n) _).compl

theorem bounded_matrix_comparison_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {d : ℕ} (hd : 0<d)
    (hTropp : NormalizedMatrixLowerBound μ ℱ d) (Z X G : ℕ → Ω → Mat d)
    (hZ : ∀ n, StronglyMeasurable[ℱ (n+1)] (Z n))
    (hX : ∀ n, Measurable (X n)) (hG : ∀ n, Measurable (G n))
    (K : ℝ) (hK : 0<K) (h0 : ∀ n ω, 0≤Z n ω)
    (h1 : ∀ n ω, Z n ω≤K • (1:Mat d))
    (hZX : ∀ n ω, Z n ω≤X n ω) (c : ℝ)
    (hCE : ∀ n, ∀ᵐ ω ∂μ, c • G n ω≤conditionalMatrix (ℱ n) μ (Z n) ω)
    (η : ℝ) (hη : 0<η) :
    (fun _ => 1-η) ≤ᵐ[μ]
      μ[({ω | ∀ n, ((1-Real.exp (-1))*c) • (∑ j ∈ Finset.range n, G j ω)
        -(∑ j ∈ Finset.range n, X j ω) ≤
          (K*matrixLowerRadius d η) • (1:Mat d)}.indicator (fun _ => (1:ℝ))) | ℱ 0] := by
  classical
  let R : ℝ := K*matrixLowerRadius d η
  let A : ℕ → Ω → Mat d := fun n ω =>
    (1-Real.exp (-1)) • (∑ j ∈ Finset.range n, conditionalMatrix (ℱ j) μ (Z j) ω)
      -(∑ j ∈ Finset.range n, Z j ω)
  let B : ℕ → Ω → Mat d := fun n ω =>
    ((1-Real.exp (-1))*c) • (∑ j ∈ Finset.range n, G j ω)
      -(∑ j ∈ Finset.range n, X j ω)
  let GoodA : Set Ω := {ω | ∀ n, A n ω≤R • (1:Mat d)}
  let GoodB : Set Ω := {ω | ∀ n, B n ω≤R • (1:Mat d)}
  have hAm (n : ℕ) : Measurable (A n) := by
    exact ((Finset.measurable_fun_sum (Finset.range n) (fun j _ => conditional_matrix_measurable (ℱ j) μ (ℱ.le j) (Z j))).const_smul (1-Real.exp (-1):ℝ)).sub
      (Finset.measurable_fun_sum (Finset.range n) (fun j _ => ((hZ j).mono (ℱ.le (j+1))).measurable))
  have hBm (n : ℕ) : Measurable (B n) := by
    exact ((Finset.measurable_fun_sum (Finset.range n) (fun j _ => hG j)).const_smul ((1-Real.exp (-1))*c:ℝ)).sub
      (Finset.measurable_fun_sum (Finset.range n) (fun j _ => hX j))
  have hAi : Integrable (GoodA.indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const 1).indicator (lower_comparison_event_measurable A hAm R)
  have hBi : Integrable (GoodB.indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const 1).indicator (lower_comparison_event_measurable B hBm R)
  have ha : 0≤1-Real.exp (-1) := by
    have hh : Real.exp (-1)<1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hAB : GoodA.indicator (fun _ => (1:ℝ)) ≤ᵐ[μ] GoodB.indicator (fun _ => (1:ℝ)) := by
    filter_upwards [ae_all_iff.mpr hCE] with ω hω
    by_cases hgood : ω∈GoodA
    · have hgoodB : ω∈GoodB := by
        intro n
        have hsum : c • (∑ j ∈ Finset.range n, G j ω) ≤
            ∑ j ∈ Finset.range n, conditionalMatrix (ℱ j) μ (Z j) ω := by
          rw [Finset.smul_sum]
          exact Finset.sum_le_sum (fun j _ => hω j)
        have hscaled := matrix_smul_mono _ _ (1-Real.exp (-1)) ha hsum
        rw [smul_smul] at hscaled
        have hraw : (∑ j ∈ Finset.range n, Z j ω)≤∑ j ∈ Finset.range n, X j ω :=
          Finset.sum_le_sum (fun j _ => hZX j ω)
        exact (sub_le_sub hscaled hraw).trans (hgood n)
      simp only [Set.indicator_of_mem hgood,Set.indicator_of_mem hgoodB,le_rfl]
    · simp only [Set.indicator_of_notMem hgood]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hb := bounded_matrix_lower_probability μ ℱ hd hTropp Z hZ K hK h0 h1 η hη
  exact hb.trans (condExp_mono hAi hBi hAB)


theorem augmented_innovation_lower_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {d b : ℕ} (hd : 0<d)
    (hTropp : NormalizedMatrixLowerBound μ ℱ d) (W : ℕ → Ω → Vec b)
    (hW : ∀ n, StronglyMeasurable[ℱ (n+1)] (W n))
    (C : ℕ → Ω → Matrix (Fin d) (Fin (b+1)) ℝ)
    (hC : ∀ n i j, StronglyMeasurable[ℱ n] (fun ω => C n ω i j))
    (B : ℝ) (hB : 0≤B) (hCb : ∀ n ω i j, ‖C n ω i j‖≤B)
    (s K σ2 : ℝ) (hs : 2<s) (hK : 0≤K) (hσ : 0<σ2)
    (hset : ∀ n S, MeasurableSet[ℱ n] S →
      (∫⁻ ω in S, ENNReal.ofReal (innovationSize (W n ω)^s) ∂μ) ≤ ENNReal.ofReal K*μ S)
    (hmean : ∀ n i, μ[fun ω => W n ω i | ℱ n] =ᵐ[μ] fun _ => 0)
    (hcov : ∀ n i j, μ[fun ω => W n ω i*W n ω j | ℱ n] =ᵐ[μ]
      fun _ => σ2*(1:Mat b) i j)
    (η : ℝ) (hη : 0<η) :
    ∃ T : ℝ, 1≤T ∧
      (fun _ => 1-η) ≤ᵐ[μ]
        μ[({ω | ∀ n, ((1-Real.exp (-1))*((min 1 σ2)/2)) •
          (∑ j ∈ Finset.range n, C j ω*(C j ω)ᵀ)
          -(∑ j ∈ Finset.range n, C j ω*innovationOuter (W j ω)*(C j ω)ᵀ) ≤
          (innovationMatrixBound d b B T*matrixLowerRadius d η) • (1:Mat d)}.indicator (fun _ => (1:ℝ))) | ℱ 0] := by
  classical
  obtain ⟨T,hT,hcut⟩ := exists_innovation_cutoff s K σ2 hs hσ
  let Z : ℕ → Ω → Mat d := fun n ω => C n ω*truncatedInnovation T (W n ω)*(C n ω)ᵀ
  let X : ℕ → Ω → Mat d := fun n ω => C n ω*innovationOuter (W n ω)*(C n ω)ᵀ
  let G : ℕ → Ω → Mat d := fun n ω => C n ω*(C n ω)ᵀ
  have hWm (n : ℕ) : Measurable (W n) := ((hW n).mono (ℱ.le (n+1))).measurable
  have hCm (n : ℕ) : Measurable (C n) := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact ((hC n i j).mono (ℱ.le n)).measurable
  have hZa (n : ℕ) : StronglyMeasurable[ℱ (n+1)] (Z n) := by
    letI : MeasurableSpace Ω := ℱ (n+1)
    have hCC : Measurable (C n) := by
      apply measurable_pi_iff.mpr
      intro i
      apply measurable_pi_iff.mpr
      intro j
      exact ((hC n i j).mono (ℱ.mono (Nat.le_succ n))).measurable
    exact (measurable_matrix_conjugate (C n) (fun ω => truncatedInnovation T (W n ω))
      hCC (innovation_matrices_measurable (W n) (hW n).measurable T).2.2).stronglyMeasurable
  have hXm (n : ℕ) : Measurable (X n) :=
    measurable_matrix_conjugate (C n) (fun ω => innovationOuter (W n ω)) (hCm n)
      (innovation_matrices_measurable (W n) (hWm n) T).1
  have hGm (n : ℕ) : Measurable (G n) := by
    have hm := measurable_matrix_conjugate (C n) (fun _ => (1:Mat (b+1))) (hCm n) measurable_const
    simpa only [Matrix.mul_one] using hm
  have hCE (n : ℕ) : ∀ᵐ ω ∂μ, ((min 1 σ2)/2) • G n ω≤conditionalMatrix (ℱ n) μ (Z n) ω := by
    have hM := nonnegative_conditional_bound_of_set_lintegrals (ℱ n) μ (ℱ.le n)
      (fun ω => innovationSize (W n ω)^s) ((innovation_size_measurable (W n) (hWm n)).pow_const s)
      (fun ω => Real.rpow_nonneg (norm_nonneg _) s) K hK (hset n)
    exact conditional_truncated_conjugate_lower (ℱ n) μ (ℱ.le n) (W n) (hWm n)
      (C n) (hC n) B hB (hCb n) T s K σ2 hT hs hM.1 hM.2 (hmean n) (hcov n) hcut
  refine ⟨T,hT,?_⟩
  exact bounded_matrix_comparison_probability μ ℱ hd hTropp Z X G hZa hXm hGm
    (innovationMatrixBound d b B T) (innovation_matrix_bound_positive d b B T)
    (fun n ω => (conjugate_truncated_innovation_bound T B (C n ω) (hCb n ω) (W n ω)).1)
    (fun n ω => (conjugate_truncated_innovation_bound T B (C n ω) (hCb n ω) (W n ω)).2)
    (fun n ω => matrix_conjugate_mono (C n ω) _ _ (truncated_innovation_le_outer T (W n ω)))
    ((min 1 σ2)/2) hCE η hη

noncomputable def affineInnovationCoefficients {d b : ℕ} (v : Vec d)
    (F : Matrix (Fin d) (Fin b) ℝ) : Matrix (Fin d) (Fin (b+1)) ℝ :=
  fun i => Fin.cons (v i) (F i)

theorem affine_innovation_action {d b : ℕ} (v : Vec d) (F : Matrix (Fin d) (Fin b) ℝ) (W : Vec b) :
    affineInnovationCoefficients v F *ᵥ augmentedInnovation W = v+F *ᵥ W := by
  ext i
  simp [affineInnovationCoefficients,augmentedInnovation,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

theorem affine_innovation_gram {d b : ℕ} (v : Vec d) (F : Matrix (Fin d) (Fin b) ℝ) :
    affineInnovationCoefficients v F*(affineInnovationCoefficients v F)ᵀ =
      vecMulVec v v+F*Fᵀ := by
  ext i j
  simp [affineInnovationCoefficients,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.add_apply,vecMulVec_apply,Fin.sum_univ_succ]

theorem outer_comparison_constant_positive (σ2 : ℝ) (hσ : 0<σ2) :
    0<(1-Real.exp (-1))*((min 1 σ2)/2) := by
  have hα : 0<1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  exact mul_pos hα (div_pos (lt_min zero_lt_one hσ) (by norm_num))


theorem affine_innovation_lower_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {d b : ℕ} (hd : 0<d)
    (hTropp : NormalizedMatrixLowerBound μ ℱ d) (W : ℕ → Ω → Vec b)
    (hW : ∀ n, StronglyMeasurable[ℱ (n+1)] (W n))
    (v : ℕ → Ω → Vec d) (F : ℕ → Ω → Matrix (Fin d) (Fin b) ℝ)
    (hv : ∀ n i, StronglyMeasurable[ℱ n] (fun ω => v n ω i))
    (hF : ∀ n i j, StronglyMeasurable[ℱ n] (fun ω => F n ω i j))
    (B : ℝ) (hB : 0≤B) (hvb : ∀ n ω i, ‖v n ω i‖≤B)
    (hFb : ∀ n ω i j, ‖F n ω i j‖≤B)
    (s K σ2 : ℝ) (hs : 2<s) (hK : 0≤K) (hσ : 0<σ2)
    (hset : ∀ n S, MeasurableSet[ℱ n] S →
      (∫⁻ ω in S, ENNReal.ofReal (innovationSize (W n ω)^s) ∂μ) ≤ ENNReal.ofReal K*μ S)
    (hmean : ∀ n i, μ[fun ω => W n ω i | ℱ n] =ᵐ[μ] fun _ => 0)
    (hcov : ∀ n i j, μ[fun ω => W n ω i*W n ω j | ℱ n] =ᵐ[μ]
      fun _ => σ2*(1:Mat b) i j)
    (η : ℝ) (hη : 0<η) :
    ∃ T : ℝ, 1≤T ∧
      (fun _ => 1-η) ≤ᵐ[μ]
        μ[({ω | ∀ n, ((1-Real.exp (-1))*((min 1 σ2)/2)) •
          (∑ j ∈ Finset.range n, (vecMulVec (v j ω) (v j ω) + F j ω*(F j ω)ᵀ))
          -(∑ j ∈ Finset.range n,
            vecMulVec (v j ω + F j ω *ᵥ W j ω) (v j ω + F j ω *ᵥ W j ω)) ≤
          (innovationMatrixBound d b B T*matrixLowerRadius d η) • (1:Mat d)}.indicator (fun _ => (1:ℝ))) | ℱ 0] := by
  let C : ℕ → Ω → Matrix (Fin d) (Fin (b+1)) ℝ :=
    fun n ω => affineInnovationCoefficients (v n ω) (F n ω)
  have hC (n : ℕ) (i : Fin d) (j : Fin (b+1)) :
      StronglyMeasurable[ℱ n] (fun ω => C n ω i j) := by
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [C,affineInnovationCoefficients,Fin.cons_zero] using hv n i
    · simpa only [C,affineInnovationCoefficients,Fin.cons_succ] using hF n i j
  have hCb (n : ℕ) (ω : Ω) (i : Fin d) (j : Fin (b+1)) : ‖C n ω i j‖≤B := by
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [C,affineInnovationCoefficients,Fin.cons_zero] using hvb n ω i
    · simpa only [C,affineInnovationCoefficients,Fin.cons_succ] using hFb n ω i j
  obtain ⟨T,hT,hprob⟩ := augmented_innovation_lower_probability μ ℱ hd hTropp W hW C hC
    B hB hCb s K σ2 hs hK hσ hset hmean hcov η hη
  refine ⟨T,hT,?_⟩
  simpa only [C,innovationOuter,matrix_conjugate_outer,affine_innovation_action,affine_innovation_gram] using hprob

end GramCov
