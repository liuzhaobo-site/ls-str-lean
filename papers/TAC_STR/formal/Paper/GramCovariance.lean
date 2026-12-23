import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Martingale.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace GramCov

open MeasureTheory
open scoped ProbabilityTheory

theorem finite_filter_energy {I J : Type*} [Fintype I] [Fintype J]
    (k : I → J → ℝ) (a : J → ℝ) (row col : ℝ)
    (hrow : ∀ i, ∑ j, |k i j| ≤ row) (hcol : ∀ j, ∑ i, |k i j| ≤ col)
    (hrow0 : 0 ≤ row) :
    (∑ i, (∑ j, k i j * a j) ^ 2) ≤ row * col * ∑ j, a j ^ 2 := by
  classical
  have hcs (i : I) : (∑ j, k i j * a j) ^ 2 ≤ row * ∑ j, |k i j| * a j ^ 2 := by
    calc
      _ ≤ (∑ j, |k i j|) * ∑ j, |k i j| * a j ^ 2 := by
        apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
        · intro j _; exact abs_nonneg _
        · intro j _; exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
        · intro j _; rw [mul_pow, ← mul_assoc, ← sq, sq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow i)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  calc
    _ ≤ ∑ i, row * ∑ j, |k i j| * a j ^ 2 := Finset.sum_le_sum fun i _ => hcs i
    _ = row * ∑ j, (∑ i, |k i j|) * a j ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ row * ∑ j, col * a j ^ 2 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) hrow0
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem integrable_weighted_square {Ω I : Type*} [Fintype I]
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (w a : I → Ω → ℝ)
    (ha : ∀ i, StronglyMeasurable (a i))
    (hab : ∀ i, ∃ C, ∀ ω, ‖a i ω‖ ≤ C)
    (hw : ∀ i j, Integrable (fun ω => w i ω * w j ω) μ) :
    Integrable (fun ω => (∑ i, a i ω * w i ω) ^ 2) μ := by
  classical
  have hi (i j : I) : Integrable (fun ω => (a i ω * a j ω) * (w i ω * w j ω)) μ := by
    obtain ⟨Ci, hCi⟩ := hab i
    obtain ⟨Cj, hCj⟩ := hab j
    apply (hw i j).bdd_mul ((ha i).mul (ha j)).aestronglyMeasurable
    refine ⟨Ci * Cj, fun ω => ?_⟩
    change ‖a i ω * a j ω‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hCi ω) (hCj ω) (norm_nonneg _) ((norm_nonneg _).trans (hCi ω))
  have h := integrable_finset_sum Finset.univ fun i _ =>
    integrable_finset_sum Finset.univ fun j _ => hi i j
  convert h using 1
  funext ω
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem conditional_weighted_square {Ω I : Type*} [Fintype I] [DecidableEq I]
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (hm : m ≤ mΩ) (w a : I → Ω → ℝ) (variance : ℝ)
    (ha : ∀ i, StronglyMeasurable[m] (a i))
    (hab : ∀ i, ∃ C, ∀ ω, ‖a i ω‖ ≤ C)
    (hw : ∀ i j, Integrable (fun ω => w i ω * w j ω) μ)
    (horth : ∀ i j, μ[fun ω => w i ω * w j ω | m] =ᵐ[μ]
      fun _ => if i = j then variance else 0) :
    μ[fun ω => (∑ i, a i ω * w i ω) ^ 2 | m] =ᵐ[μ]
      fun ω => variance * ∑ i, a i ω ^ 2 := by
  classical
  let f : I → I → Ω → ℝ := fun i j ω => (a i ω * a j ω) * (w i ω * w j ω)
  have hi (i j : I) : Integrable (f i j) μ := by
    obtain ⟨Ci, hCi⟩ := hab i
    obtain ⟨Cj, hCj⟩ := hab j
    apply (hw i j).bdd_mul (((ha i).mul (ha j)).mono hm).aestronglyMeasurable
    refine ⟨Ci * Cj, fun ω => ?_⟩
    change ‖a i ω * a j ω‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hCi ω) (hCj ω) (norm_nonneg _) ((norm_nonneg _).trans (hCi ω))
  have he (i j : I) : μ[f i j | m] =ᵐ[μ]
      fun ω => (a i ω * a j ω) * (if i = j then variance else 0) := by
    exact (condExp_mul_of_stronglyMeasurable_left ((ha i).mul (ha j))
      (hi i j) (hw i j)).trans (Filter.EventuallyEq.rfl.mul (horth i j))
  have expand : (fun ω => (∑ i, a i ω * w i ω) ^ 2) = ∑ i, ∑ j, f i j := by
    funext ω
    simp only [Finset.sum_apply, sq, Finset.sum_mul, Finset.mul_sum, f]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [expand]
  have hs := condExp_finset_sum (μ := μ) (s := Finset.univ) (f := fun i => ∑ j, f i j)
    (fun i _ => integrable_finset_sum' Finset.univ fun j _ => hi i j) m
  have all : ∀ᵐ ω ∂μ, ∀ i j, μ[f i j | m] ω =
      (a i ω * a j ω) * (if i = j then variance else 0) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => he i j
  have inner : ∀ᵐ ω ∂μ, ∀ i, μ[∑ j, f i j | m] ω = ∑ j, μ[f i j | m] ω :=
    ae_all_iff.mpr fun i => by
      filter_upwards [condExp_finset_sum (s := Finset.univ) (fun j _ => hi i j) m] with ω h
      simpa only [Finset.sum_apply] using h
  filter_upwards [hs, all, inner] with ω hs hall hinner
  simp only [Finset.sum_apply] at hs
  rw [hs]
  simp only [hinner, hall]
  simp [← sq, Finset.mul_sum, mul_comm]

theorem innovation_conditional_covariance {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (variance : ℝ)
    (hw : ∀ i, StronglyMeasurable[F (i + 1)] (w i))
    (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hmean : ∀ i, μ[w i | F i] =ᵐ[μ] fun _ => 0)
    (hvar : ∀ i, μ[fun ω => w i ω * w i ω | F i] =ᵐ[μ] fun _ => variance)
    (i j : ℕ) :
    μ[fun ω => w i ω * w j ω | F 0] =ᵐ[μ]
      fun _ => if i = j then variance else 0 := by
  have off (i j : ℕ) (hij : i < j) :
      μ[fun ω => w i ω * w j ω | F 0] =ᵐ[μ] fun _ => 0 := by
    have hp := condExp_mul_of_stronglyMeasurable_left
      ((hw i).mono (F.mono (Nat.succ_le_of_lt hij)))
      ((hL2 i).integrable_mul (hL2 j)) ((hL2 j).integrable (by norm_num))
    have hz : μ[fun ω => w i ω * w j ω | F j] =ᵐ[μ] fun _ => 0 := by
      filter_upwards [hp, hmean j] with ω hp hm
      simpa [hm] using hp
    exact (condExp_condExp_of_le (F.mono (Nat.zero_le j)) (F.le j)).symm.trans
      ((condExp_congr_ae hz).trans (Filter.EventuallyEq.of_eq (condExp_const (F.le 0) 0)))
  rcases lt_trichotomy i j with hij | rfl | hji
  · simpa [ne_of_lt hij] using off i j hij
  · simpa using (condExp_condExp_of_le (F.mono (Nat.zero_le i)) (F.le i)).symm.trans
      ((condExp_congr_ae (hvar i)).trans (Filter.EventuallyEq.of_eq
        (condExp_const (F.le 0) variance)))
  · have h := off j i hji
    simpa [mul_comm, ne_of_gt hji] using h

theorem conditional_filter_energy {Ω I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (hm : m ≤ mΩ) (w : I → Ω → ℝ) (a : J → Ω → ℝ)
    (k : I → J → ℝ) (variance row col : ℝ)
    (hv : 0 ≤ variance) (hrow0 : 0 ≤ row)
    (hrow : ∀ i, ∑ j, |k i j| ≤ row) (hcol : ∀ j, ∑ i, |k i j| ≤ col)
    (ha : ∀ j, StronglyMeasurable[m] (a j))
    (hab : ∀ j, ∃ C, ∀ ω, ‖a j ω‖ ≤ C)
    (hw : ∀ i j, Integrable (fun ω => w i ω * w j ω) μ)
    (horth : ∀ i j, μ[fun ω => w i ω * w j ω | m] =ᵐ[μ]
      fun _ => if i = j then variance else 0) :
    μ[fun ω => (∑ j, (∑ i, k i j * w i ω) * a j ω) ^ 2 | m] ≤ᵐ[μ]
      fun ω => variance * row * col * ∑ j, a j ω ^ 2 := by
  classical
  let b : I → Ω → ℝ := fun i ω => ∑ j, k i j * a j ω
  have hb (i : I) : StronglyMeasurable[m] (b i) :=
    Finset.stronglyMeasurable_fun_sum _ fun j _ => (ha j).const_mul (k i j)
  choose C hC using hab
  have hbb (i : I) : ∃ D, ∀ ω, ‖b i ω‖ ≤ D := by
    refine ⟨∑ j, |k i j| * C j, fun ω => ?_⟩
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC j ω) (abs_nonneg _))
  have he := conditional_weighted_square m μ hm w b variance hb hbb hw horth
  have expand : (fun ω => (∑ j, (∑ i, k i j * w i ω) * a j ω) ^ 2) =
      fun ω => (∑ i, b i ω * w i ω) ^ 2 := by
    funext ω
    congr 1
    simp only [Finset.sum_mul, b]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [expand]
  filter_upwards [he] with ω he
  rw [he]
  have h := mul_le_mul_of_nonneg_left (finite_filter_energy k (fun j => a j ω)
    row col hrow hcol hrow0) hv
  simpa only [b, mul_assoc] using h

theorem conditional_vector_filter_energy {Ω I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (hm : m ≤ mΩ) (w : I → Ω → ℝ) (a : J → Ω → ℝ)
    (k : K → I → J → ℝ) (variance : ℝ) (row col : K → ℝ)
    (hv : 0 ≤ variance) (hrow0 : ∀ r, 0 ≤ row r)
    (hrow : ∀ r i, ∑ j, |k r i j| ≤ row r)
    (hcol : ∀ r j, ∑ i, |k r i j| ≤ col r)
    (ha : ∀ j, StronglyMeasurable[m] (a j))
    (hab : ∀ j, ∃ C, ∀ ω, ‖a j ω‖ ≤ C)
    (hw : ∀ i j, Integrable (fun ω => w i ω * w j ω) μ)
    (horth : ∀ i j, μ[fun ω => w i ω * w j ω | m] =ᵐ[μ]
      fun _ => if i = j then variance else 0) :
    μ[fun ω => ∑ r, (∑ j, (∑ i, k r i j * w i ω) * a j ω) ^ 2 | m] ≤ᵐ[μ]
      fun ω => variance * (∑ r, row r * col r) * ∑ j, a j ω ^ 2 := by
  classical
  let b : K → I → Ω → ℝ := fun r i ω => ∑ j, k r i j * a j ω
  have hb (r : K) (i : I) : StronglyMeasurable[m] (b r i) :=
    Finset.stronglyMeasurable_fun_sum _ fun j _ => (ha j).const_mul _
  choose C hC using hab
  have hbb (r : K) (i : I) : ∃ D, ∀ ω, ‖b r i ω‖ ≤ D := by
    refine ⟨∑ j, |k r i j| * C j, fun ω => ?_⟩
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC j ω) (abs_nonneg _))
  have expand (r : K) : (fun ω => (∑ j, (∑ i, k r i j * w i ω) * a j ω) ^ 2) =
      fun ω => (∑ i, b r i ω * w i ω) ^ 2 := by
    funext ω
    congr 1
    simp only [Finset.sum_mul, b]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hint (r : K) : Integrable
      (fun ω => (∑ j, (∑ i, k r i j * w i ω) * a j ω) ^ 2) μ := by
    rw [expand r]
    exact integrable_weighted_square μ w (b r) (fun i => (hb r i).mono hm) (hbb r) hw
  have hs := condExp_finset_sum (μ := μ) (s := Finset.univ) (fun r _ => hint r) m
  have bounds : ∀ᵐ ω ∂μ, ∀ r, μ[fun ω =>
      (∑ j, (∑ i, k r i j * w i ω) * a j ω) ^ 2 | m] ω ≤
      variance * row r * col r * ∑ j, a j ω ^ 2 := by
    exact ae_all_iff.mpr fun r => conditional_filter_energy m μ hm w a (k r)
      variance (row r) (col r) hv (hrow0 r) (hrow r) (hcol r) ha (fun j => ⟨C j, hC j⟩) hw horth
  have he : (fun ω => ∑ r, (∑ j, (∑ i, k r i j * w i ω) * a j ω) ^ 2) =
      ∑ r, fun ω => (∑ j, (∑ i, k r i j * w i ω) * a j ω) ^ 2 := by
    funext ω
    simp only [Finset.sum_apply]
  rw [he]
  filter_upwards [hs, bounds] with ω hs hbnd
  simp only [Finset.sum_apply] at hs
  rw [hs]
  calc
    _ ≤ ∑ r, variance * row r * col r * ∑ j, a j ω ^ 2 :=
      Finset.sum_le_sum fun r _ => hbnd r
    _ = (∑ r, variance * row r * col r) * ∑ j, a j ω ^ 2 := by
      rw [Finset.sum_mul]
    _ = _ := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring

end GramCov
