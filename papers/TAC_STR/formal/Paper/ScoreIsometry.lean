import Paper.LSProbability
import Paper.PredictableIsometry
import Paper.NoiseRecursion

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.AuxiliaryScore

theorem predictable_product_square_integrable {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (a w : Ω → ℝ) (ha : Measurable[m] a) (hw : Measurable w)
    (ha2 : Integrable (fun ω => a ω ^ 2) μ) (hw2 : Integrable (fun ω => w ω ^ 2) μ)
    (v : ℝ) (hvar : μ[(fun ω => w ω ^ 2) | m] =ᵐ[μ] fun _ => v) :
    Integrable (fun ω => (a ω * w ω) ^ 2) μ := by
  let Y : Ω → ℝ := fun ω => (a ω * w ω) ^ 2
  have hY : Measurable Y := ((ha.mono hm le_rfl).mul hw).pow_const 2
  have hY0 (ω : Ω) : 0 ≤ Y ω := sq_nonneg _
  have hpull := positive_moment_pullout m μ hm (fun ω => ENNReal.ofReal (w ω ^ 2))
    (fun ω => ENNReal.ofReal (a ω ^ 2)) (hw.pow_const 2).ennreal_ofReal (ha.pow_const 2).ennreal_ofReal
  have hwce := positive_moment_ofReal m μ hm (fun ω => w ω ^ 2) (hw.pow_const 2) hw2
    (ae_of_all μ fun ω => sq_nonneg _)
  have hid : (fun ω => ENNReal.ofReal (Y ω)) = fun ω =>
      ENNReal.ofReal (a ω ^ 2) * ENNReal.ofReal (w ω ^ 2) := by
    funext ω
    rw [show Y ω = a ω ^ 2 * w ω ^ 2 by dsimp [Y]; ring, ENNReal.ofReal_mul (sq_nonneg _)]
  have hce : positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (Y ω)) =ᵐ[μ]
      fun ω => ENNReal.ofReal v * ENNReal.ofReal (a ω ^ 2) := by
    rw [hid]
    filter_upwards [hpull, hwce, hvar] with ω he hce hv
    rw [he, hce, hv, mul_comm]
  have he := positive_moment_set_integral m μ hm (fun ω => ENNReal.ofReal (Y ω))
    hY.ennreal_ofReal Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at he
  refine ⟨hY.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all μ hY0)).mpr ?_⟩
  rw [← he, lintegral_congr_ae hce, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((hasFiniteIntegral_iff_ofReal (ae_of_all μ fun ω => sq_nonneg (a ω))).mp ha2.2)

theorem predictable_noise_product_L2 {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (a w : Ω → ℝ) (ha : Measurable[m] a) (hw : Measurable w)
    (ha2 : MemLp a 2 μ) (hw2 : MemLp w 2 μ)
    (v : ℝ) (hvar : μ[(fun ω => w ω ^ 2) | m] =ᵐ[μ] fun _ => v) :
    MemLp (fun ω => a ω * w ω) 2 μ := by
  apply (memLp_two_iff_integrable_sq ((ha.mono hm le_rfl).mul hw).aestronglyMeasurable).mpr
  exact predictable_product_square_integrable m μ hm a w ha hw ha2.integrable_sq hw2.integrable_sq v hvar

theorem score_product_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (a w : ℕ → Ω → ℝ) (ha : ∀ i, StronglyMeasurable[F i] (a i))
    (ha2 : ∀ i, MemLp (a i) 2 μ) (hw : ∀ i, StronglyMeasurable[F (i+1)] (w i))
    (hw2 : ∀ i, MemLp (w i) 2 μ) (v : ℝ)
    (hvar : ∀ i, μ[(fun ω => w i ω * w i ω) | F i] =ᵐ[μ] fun _ => v) (i j : ℕ) :
    Integrable (fun ω => (a i ω * w i ω) * (a j ω * w j ω)) μ := by
  have hp (k : ℕ) : MemLp (fun ω => a k ω * w k ω) 2 μ :=
    predictable_noise_product_L2 (F k) μ (F.le k) (a k) (w k) (ha k).measurable
      ((hw k).mono (F.le (k+1))).measurable (ha2 k) (hw2 k) v (by simpa only [pow_two] using hvar k)
  exact (hp i).integrable_mul (hp j)

theorem predictable_cross_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (a w : ℕ → Ω → ℝ) (ha : ∀ i, StronglyMeasurable[ℱ i] (a i))
    (ha2 : ∀ i, MemLp (a i) 2 μ)
    (hw : ∀ i, StronglyMeasurable[ℱ (i+1)] (w i))
    (hL2 : ∀ i, MemLp (w i) 2 μ)
    (variance : ℝ) (hvar : ∀ i, μ[fun ω => w i ω*w i ω | ℱ i] =ᵐ[μ] fun _ => variance)
    (hmean : ∀ i, μ[w i | ℱ i] =ᵐ[μ] fun _ => 0) (i j : ℕ) (hij : i<j) :
    μ[fun ω => (a i ω*w i ω)*(a j ω*w j ω) | ℱ 0] =ᵐ[μ] fun _ => 0 := by
  have hcoef : StronglyMeasurable[ℱ j] (fun ω => (a i ω*w i ω)*a j ω) :=
    (((ha i).mono (ℱ.mono hij.le)).mul ((hw i).mono (ℱ.mono (Nat.succ_le_of_lt hij)))).mul (ha j)
  have hi : Integrable (fun ω => ((a i ω*w i ω)*a j ω)*w j ω) μ := by
    convert score_product_integrable μ ℱ a w ha ha2 hw hL2 variance hvar i j using 1
    funext ω
    ring
  have hp := condExp_mul_of_stronglyMeasurable_left hcoef hi ((hL2 j).integrable (by norm_num))
  have hz : μ[fun ω => (a i ω*w i ω)*(a j ω*w j ω) | ℱ j] =ᵐ[μ] fun _ => 0 := by
    have he : (fun ω => (a i ω*w i ω)*(a j ω*w j ω)) =
        (fun ω => ((a i ω*w i ω)*a j ω)*w j ω) := by funext ω; ring
    rw [he]
    filter_upwards [hp,hmean j] with ω hp hm
    simpa only [Pi.mul_apply,hm,mul_zero] using hp
  exact (condExp_condExp_of_le (ℱ.mono (Nat.zero_le j)) (ℱ.le j)).symm.trans
    ((condExp_congr_ae hz).trans (EventuallyEq.of_eq (condExp_const (ℱ.le 0) 0)))

theorem predictable_square_diagonal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (a w : ℕ → Ω → ℝ) (ha : ∀ i, StronglyMeasurable[ℱ i] (a i))
    (ha2 : ∀ i, MemLp (a i) 2 μ) (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hw : ∀ i, StronglyMeasurable[ℱ (i+1)] (w i))
    (variance : ℝ) (hvar : ∀ i, μ[fun ω => w i ω*w i ω | ℱ i] =ᵐ[μ] fun _ => variance)
    (i : ℕ) :
    μ[fun ω => (a i ω*w i ω)^2 | ℱ 0] =ᵐ[μ]
      fun ω => variance*μ[fun ω => a i ω^2 | ℱ 0] ω := by
  have hi : Integrable (fun ω => a i ω^2*(w i ω*w i ω)) μ := by
    convert score_product_integrable μ ℱ a w ha ha2 hw hL2 variance hvar i i using 1
    funext ω
    ring
  have hp := condExp_mul_of_stronglyMeasurable_left ((ha i).pow 2) hi ((hL2 i).integrable_mul (hL2 i))
  have he : (fun ω => (a i ω*w i ω)^2) = (fun ω => a i ω^2*(w i ω*w i ω)) := by funext ω; ring
  rw [he]
  have hdiag : μ[fun ω => a i ω^2*(w i ω*w i ω) | ℱ i] =ᵐ[μ]
      fun ω => variance*a i ω^2 := by
    filter_upwards [hp,hvar i] with ω hp hv
    simpa only [Pi.mul_apply,hv,mul_comm] using hp
  exact (condExp_condExp_of_le (ℱ.mono (Nat.zero_le i)) (ℱ.le i)).symm.trans
    ((condExp_congr_ae hdiag).trans (condExp_smul variance (fun ω => a i ω^2) (ℱ 0)))

theorem predictable_square_isometry {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (a w : ℕ → Ω → ℝ) (ha : ∀ i, StronglyMeasurable[ℱ i] (a i))
    (ha2 : ∀ i, MemLp (a i) 2 μ)
    (hw : ∀ i, StronglyMeasurable[ℱ (i+1)] (w i))
    (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hmean : ∀ i, μ[w i | ℱ i] =ᵐ[μ] fun _ => 0)
    (variance : ℝ) (hvar : ∀ i, μ[fun ω => w i ω*w i ω | ℱ i] =ᵐ[μ] fun _ => variance)
    (N : ℕ) :
    μ[fun ω => (∑ i ∈ Finset.range N, a i ω*w i ω)^2 | ℱ 0] =ᵐ[μ]
      fun ω => variance*μ[fun ω => ∑ i ∈ Finset.range N, a i ω^2 | ℱ 0] ω := by
  classical
  let f := fun i j ω => (a i ω*w i ω)*(a j ω*w j ω)
  have hi (i j : ℕ) : Integrable (f i j) μ := score_product_integrable μ ℱ a w ha ha2 hw hL2 variance hvar i j
  have he (i j : ℕ) : μ[f i j | ℱ 0] =ᵐ[μ]
      fun ω => if i=j then variance*μ[fun ω => a i ω^2 | ℱ 0] ω else 0 := by
    by_cases hij : i=j
    · subst j
      simpa only [f, pow_two, ↓reduceIte] using predictable_square_diagonal μ ℱ a w ha ha2 hL2 hw variance hvar i
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · simpa only [f,hij,↓reduceIte] using predictable_cross_zero μ ℱ a w ha ha2 hw hL2 variance hvar hmean i j hlt
      · have hz := predictable_cross_zero μ ℱ a w ha ha2 hw hL2 variance hvar hmean j i hgt
        simpa only [f,hij,↓reduceIte,mul_comm] using hz
  have hai (i : ℕ) : Integrable (fun ω => a i ω^2) μ := (ha2 i).integrable_sq
  have hx : (fun ω => (∑ i ∈ Finset.range N, a i ω*w i ω)^2) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f i j := by
    funext ω
    simp only [Finset.sum_apply, sq, Finset.sum_mul, Finset.mul_sum, f]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hx]
  have hout := condExp_finset_sum (s:=Finset.range N) (f:=fun i => ∑ j ∈ Finset.range N, f i j)
    (fun i _ => integrable_finset_sum' (Finset.range N) (fun j _ => hi i j)) (ℱ 0)
  have hin : ∀ᵐ ω ∂μ, ∀ i, μ[∑ j ∈ Finset.range N, f i j | ℱ 0] ω =
      ∑ j ∈ Finset.range N, μ[f i j | ℱ 0] ω := ae_all_iff.mpr (fun i => by
        filter_upwards [condExp_finset_sum (s:=Finset.range N) (fun j _ => hi i j) (ℱ 0)] with ω h
        simpa only [Finset.sum_apply] using h)
  have hall : ∀ᵐ ω ∂μ, ∀ i j, μ[f i j | ℱ 0] ω =
      if i=j then variance*μ[fun ω => a i ω^2 | ℱ 0] ω else 0 :=
        ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => he i j))
  have hsum := condExp_finset_sum (s:=Finset.range N) (fun i _ => hai i) (ℱ 0)
  filter_upwards [hout,hin,hall,hsum] with ω ho hin hall hs
  simp only [Finset.sum_apply] at ho hs
  rw [ho]
  simp only [hin,hall]
  have hfun : (∑ i ∈ Finset.range N, fun ω => a i ω^2) =
      (fun ω => ∑ i ∈ Finset.range N, a i ω^2) := by funext ω; simp only [Finset.sum_apply]
  rw [hfun] at hs
  rw [hs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi]


end GramCov.AuxiliaryScore
