import Paper.ConditionalGram
import Mathlib.Analysis.Matrix.Order

set_option autoImplicit false
namespace GramCov
open Matrix RLS MeasureTheory Filter
open scoped MatrixOrder ProbabilityTheory

theorem conditional_matrix_hermitian {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (A : Ω → Mat d)
    (hA : ∀ᵐ ω ∂μ, (A ω).IsHermitian) :
    ∀ᵐ ω ∂μ, (conditionalMatrix m μ A ω).IsHermitian := by
  have he : ∀ᵐ ω ∂μ, ∀ i j, conditionalMatrix m μ A ω j i = conditionalMatrix m μ A ω i j := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    apply condExp_congr_ae
    filter_upwards [hA] with ω hω
    simpa only [conjTranspose_apply,star_trivial] using congrArg (fun B : Mat d => B i j) hω
  filter_upwards [he] with ω hω
  ext i j
  simpa only [conjTranspose_apply,star_trivial] using hω i j

theorem matrix_quadratic_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (A : Ω → Mat d)
    (hA : ∀ i j, Integrable (fun ω => A ω i j) μ) (x : Vec d) :
    Integrable (fun ω => x ⬝ᵥ (A ω *ᵥ x)) μ := by
  simpa only [Matrix.mulVec,dotProduct,Finset.mul_sum] using
    integrable_finset_sum Finset.univ (fun i _ =>
      integrable_finset_sum Finset.univ (fun j _ => ((hA i j).mul_const (x j)).const_mul (x i)))

theorem conditional_matrix_nonnegative {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (A : Ω → Mat d)
    (hAi : ∀ i j, Integrable (fun ω => A ω i j) μ) (hA : ∀ᵐ ω ∂μ, 0 ≤ A ω) :
    ∀ᵐ ω ∂μ, 0 ≤ conditionalMatrix m μ A ω := by
  have hq : ∀ᵐ ω ∂μ, ∀ q : Fin d → ℚ,
      0 ≤ (fun i => (q i:ℝ)) ⬝ᵥ (conditionalMatrix m μ A ω *ᵥ (fun i => (q i:ℝ))) := by
    apply ae_all_iff.mpr
    intro q
    have hn : 0 ≤ᵐ[μ] (fun ω => (fun i => (q i:ℝ)) ⬝ᵥ (A ω *ᵥ (fun i => (q i:ℝ)))) := by
      filter_upwards [hA] with ω hω
      simpa only [star_trivial] using hω.posSemidef.2 (fun i => (q i:ℝ))
    filter_upwards [condExp_nonneg (m := m) hn,
      conditional_quadratic m μ A hAi (fun i => (q i:ℝ))] with ω hn he
    rwa [he] at hn
  have hH := conditional_matrix_hermitian m μ A (hA.mono fun ω hω => hω.posSemidef.isHermitian)
  filter_upwards [hq,hH] with ω hq hH
  apply Matrix.nonneg_iff_posSemidef.mpr
  refine ⟨hH,fun x => ?_⟩
  have hh := quadratic_mono_of_rational (0:Mat d) (conditionalMatrix m μ A ω) (fun q => by simpa using hq q) x
  simpa only [star_trivial,zero_mulVec,dotProduct_zero] using hh

theorem conditional_matrix_mono {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (A B : Ω → Mat d)
    (hAi : ∀ i j, Integrable (fun ω => A ω i j) μ)
    (hBi : ∀ i j, Integrable (fun ω => B ω i j) μ) (hAB : ∀ᵐ ω ∂μ, A ω ≤ B ω) :
    ∀ᵐ ω ∂μ, conditionalMatrix m μ A ω ≤ conditionalMatrix m μ B ω := by
  have hp := conditional_matrix_nonnegative m μ (fun ω => B ω-A ω)
    (fun i j => (hBi i j).sub (hAi i j)) (hAB.mono fun ω hω => Matrix.nonneg_iff_posSemidef.mpr (Matrix.le_iff.mp hω))
  have he : ∀ᵐ ω ∂μ, conditionalMatrix m μ (fun ω => B ω-A ω) ω =
      conditionalMatrix m μ B ω-conditionalMatrix m μ A ω := by
    have hh : ∀ᵐ ω ∂μ, ∀ i j, μ[fun ω => B ω i j-A ω i j | m] ω =
        μ[fun ω => B ω i j | m] ω-μ[fun ω => A ω i j | m] ω :=
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => condExp_sub (hBi i j) (hAi i j) m))
    filter_upwards [hh] with ω hω
    ext i j
    exact hω i j
  filter_upwards [hp,he] with ω hp he
  change (conditionalMatrix m μ B ω-conditionalMatrix m μ A ω).PosSemidef
  rw [← he]
  exact hp.posSemidef

theorem conditional_matrix_affine {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {d : ℕ} (A : Ω → Mat d) (hAi : ∀ i j, Integrable (fun ω => A ω i j) μ) (c : ℝ) :
    ∀ᵐ ω ∂μ, conditionalMatrix m μ (fun ω => 1-c • A ω) ω =
      1-c • conditionalMatrix m μ A ω := by
  have hh : ∀ᵐ ω ∂μ, ∀ i j, μ[fun ω => (1:Mat d) i j-c*A ω i j | m] ω =
      (1:Mat d) i j-c*μ[fun ω => A ω i j | m] ω := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    filter_upwards [condExp_sub (integrable_const ((1:Mat d) i j)) ((hAi i j).const_mul c) m,
      condExp_smul (μ := μ) c (fun ω => A ω i j) m] with ω hsub hmul
    change μ[fun ω => (1:Mat d) i j-c*A ω i j | m] ω =
      μ[fun _ => (1:Mat d) i j | m] ω-μ[fun ω => c*A ω i j | m] ω at hsub
    change μ[fun ω => c*A ω i j | m] ω = c*μ[fun ω => A ω i j | m] ω at hmul
    rw [condExp_const (m := m) (m₀ := mΩ) (μ := μ) hm ((1:Mat d) i j),hmul] at hsub
    exact hsub
  filter_upwards [hh] with ω hω
  ext i j
  exact hω i j

end GramCov
