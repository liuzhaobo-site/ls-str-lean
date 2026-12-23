import Paper.InitialEnergy
import Paper.ConditionalSeries

set_option autoImplicit false
namespace GramCov
open MeasureTheory Filter
open scoped ProbabilityTheory BigOperators

theorem predictable_product_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (a w : ℕ → Ω → ℝ)
    (ha : ∀ i, StronglyMeasurable[ℱ i] (a i))
    (hab : ∀ i, ∃ C, ∀ ω, ‖a i ω‖ ≤ C)
    (hw : ∀ i, MemLp (w i) 2 μ) (i j : ℕ) :
    Integrable (fun ω => (a i ω*w i ω)*(a j ω*w j ω)) μ := by
  obtain ⟨Ci,hCi⟩ := hab i
  obtain ⟨Cj,hCj⟩ := hab j
  have hi := ((hw i).integrable_mul (hw j)).bdd_mul
    (((ha i).mono (ℱ.le i)).mul ((ha j).mono (ℱ.le j))).aestronglyMeasurable
    (show ∃ C, ∀ ω, ‖a i ω*a j ω‖ ≤ C from
      ⟨Ci*Cj,fun ω => by
        rw [norm_mul]
        exact mul_le_mul (hCi ω) (hCj ω) (norm_nonneg _) ((norm_nonneg _).trans (hCi ω))⟩)
  convert hi using 1
  funext ω
  simp only [Pi.mul_apply]
  ring

theorem predictable_cross_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (a w : ℕ → Ω → ℝ) (ha : ∀ i, StronglyMeasurable[ℱ i] (a i))
    (hab : ∀ i, ∃ C, ∀ ω, ‖a i ω‖ ≤ C)
    (hw : ∀ i, StronglyMeasurable[ℱ (i+1)] (w i))
    (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hmean : ∀ i, μ[w i | ℱ i] =ᵐ[μ] fun _ => 0) (i j : ℕ) (hij : i<j) :
    μ[fun ω => (a i ω*w i ω)*(a j ω*w j ω) | ℱ 0] =ᵐ[μ] fun _ => 0 := by
  have hcoef : StronglyMeasurable[ℱ j] (fun ω => (a i ω*w i ω)*a j ω) :=
    (((ha i).mono (ℱ.mono hij.le)).mul ((hw i).mono (ℱ.mono (Nat.succ_le_of_lt hij)))).mul (ha j)
  have hi : Integrable (fun ω => ((a i ω*w i ω)*a j ω)*w j ω) μ := by
    convert predictable_product_integrable μ ℱ a w ha hab hL2 i j using 1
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
    (hab : ∀ i, ∃ C, ∀ ω, ‖a i ω‖ ≤ C) (hL2 : ∀ i, MemLp (w i) 2 μ)
    (variance : ℝ) (hvar : ∀ i, μ[fun ω => w i ω*w i ω | ℱ i] =ᵐ[μ] fun _ => variance)
    (i : ℕ) :
    μ[fun ω => (a i ω*w i ω)^2 | ℱ 0] =ᵐ[μ]
      fun ω => variance*μ[fun ω => a i ω^2 | ℱ 0] ω := by
  have hi : Integrable (fun ω => a i ω^2*(w i ω*w i ω)) μ := by
    convert predictable_product_integrable μ ℱ a w ha hab hL2 i i using 1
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
    (hab : ∀ i, ∃ C, ∀ ω, ‖a i ω‖ ≤ C)
    (hw : ∀ i, StronglyMeasurable[ℱ (i+1)] (w i))
    (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hmean : ∀ i, μ[w i | ℱ i] =ᵐ[μ] fun _ => 0)
    (variance : ℝ) (hvar : ∀ i, μ[fun ω => w i ω*w i ω | ℱ i] =ᵐ[μ] fun _ => variance)
    (N : ℕ) :
    μ[fun ω => (∑ i ∈ Finset.range N, a i ω*w i ω)^2 | ℱ 0] =ᵐ[μ]
      fun ω => variance*μ[fun ω => ∑ i ∈ Finset.range N, a i ω^2 | ℱ 0] ω := by
  classical
  let f := fun i j ω => (a i ω*w i ω)*(a j ω*w j ω)
  have hi (i j : ℕ) : Integrable (f i j) μ := predictable_product_integrable μ ℱ a w ha hab hL2 i j
  have he (i j : ℕ) : μ[f i j | ℱ 0] =ᵐ[μ]
      fun ω => if i=j then variance*μ[fun ω => a i ω^2 | ℱ 0] ω else 0 := by
    by_cases hij : i=j
    · subst j
      simpa only [f, pow_two, ↓reduceIte] using predictable_square_diagonal μ ℱ a w ha hab hL2 variance hvar i
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · simpa only [f,hij,↓reduceIte] using predictable_cross_zero μ ℱ a w ha hab hw hL2 hmean i j hlt
      · have hz := predictable_cross_zero μ ℱ a w ha hab hw hL2 hmean j i hgt
        simpa only [f,hij,↓reduceIte,mul_comm] using hz
  have ha2 (i : ℕ) : Integrable (fun ω => a i ω^2) μ := by
    obtain ⟨C,hC⟩ := hab i
    apply Integrable.of_bound (((ha i).mono (ℱ.le i)).pow 2).aestronglyMeasurable (C^2)
    filter_upwards with ω
    change ‖a i ω^2‖ ≤ C^2
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2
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
  have hsum := condExp_finset_sum (s:=Finset.range N) (fun i _ => ha2 i) (ℱ 0)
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

theorem predictable_score_square_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (a w : ℕ → Ω → ℝ) (ha : ∀ i, StronglyMeasurable[ℱ i] (a i))
    (hab : ∀ i, ∃ C, ∀ ω, ‖a i ω‖ ≤ C)
    (hw : ∀ i, StronglyMeasurable[ℱ (i+1)] (w i))
    (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hmean : ∀ i, μ[w i | ℱ i] =ᵐ[μ] fun _ => 0)
    (variance B : ℝ) (hv : 0 ≤ variance)
    (hvar : ∀ i, μ[fun ω => w i ω*w i ω | ℱ i] =ᵐ[μ] fun _ => variance)
    (N : ℕ) (hB : ∀ ω, (∑ i ∈ Finset.range N, a i ω^2) ≤ B) :
    Integrable (fun ω => (∑ i ∈ Finset.range N, a i ω*w i ω)^2) μ ∧
    μ[fun ω => (∑ i ∈ Finset.range N, a i ω*w i ω)^2 | ℱ 0] ≤ᵐ[μ]
      fun _ => variance*B := by
  have hi := integrable_weighted_square μ (fun i : Fin N => w i.val) (fun i : Fin N => a i.val)
    (fun i => (ha i.val).mono (ℱ.le i.val)) (fun i => hab i.val)
    (fun i j => (hL2 i.val).integrable_mul (hL2 j.val))
  have his : Integrable (fun ω => (∑ i ∈ Finset.range N, a i ω*w i ω)^2) μ := by
    convert hi using 1
    funext ω
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
  refine ⟨his, ?_⟩
  have hgi : Integrable (fun ω => ∑ i ∈ Finset.range N, a i ω^2) μ := by
    apply Integrable.of_bound
      (Finset.aestronglyMeasurable_fun_sum (Finset.range N) (fun i _ =>
        (((ha i).mono (ℱ.le i)).pow 2).aestronglyMeasurable)) B
    filter_upwards with ω
    change ‖∑ i ∈ Finset.range N, a i ω^2‖ ≤ B
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    exact hB ω
  have hc := condExp_mono hgi (integrable_const B) (Eventually.of_forall hB) (m:=ℱ 0)
  have hs := predictable_square_isometry μ ℱ a w ha hab hw hL2 hmean variance hvar N
  filter_upwards [hc,hs] with ω hc hs
  rw [condExp_const (ℱ.le 0) B] at hc
  rw [hs]
  exact mul_le_mul_of_nonneg_left hc hv

end GramCov

