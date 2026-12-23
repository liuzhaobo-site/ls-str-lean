import Paper.GramInverse
import Paper.StableKernel
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.FunProp

set_option autoImplicit false

namespace GramCov
open Matrix RLS MeasureTheory
open scoped ProbabilityTheory

noncomputable def conditionalMatrix {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ} (A : Ω → Mat d) : Ω → Mat d :=
  fun ω i j => μ[fun ω => A ω i j | m] ω

theorem conditional_finite_linear {Ω I : Type*} [Fintype I]
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (f : I → Ω → ℝ) (a : I → ℝ) (hf : ∀ i, Integrable (f i) μ) :
    μ[fun ω => ∑ i, a i * f i ω | m] =ᵐ[μ]
      fun ω => ∑ i, a i * μ[f i | m] ω := by
  classical
  have he : (fun ω => ∑ i, a i * f i ω) = ∑ i, a i • f i := by
    funext ω
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  have hs := condExp_finset_sum (μ := μ) (s := Finset.univ)
    (fun i _ => (hf i).smul (a i)) m
  have hl : ∀ᵐ ω ∂μ, ∀ i, μ[a i • f i | m] ω = a i * μ[f i | m] ω := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [condExp_smul (a i) (f i) m] with ω h
    exact h
  filter_upwards [hs, hl] with ω hs hl
  simp only [Finset.sum_apply] at hs
  rw [hs]
  exact Finset.sum_congr rfl fun i _ => hl i

theorem conditional_quadratic {Ω : Type*}
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (A : Ω → Mat d) (hA : ∀ i j, Integrable (fun ω => A ω i j) μ) (x : Vec d) :
    μ[fun ω => x ⬝ᵥ (A ω *ᵥ x) | m] =ᵐ[μ]
      fun ω => x ⬝ᵥ (conditionalMatrix m μ A ω *ᵥ x) := by
  have h := conditional_finite_linear m μ
    (fun ij : Fin d × Fin d => fun ω => A ω ij.1 ij.2)
    (fun ij => x ij.1 * x ij.2) (fun ij => hA ij.1 ij.2)
  have he (B : Mat d) : x ⬝ᵥ (B *ᵥ x) =
      ∑ ij : Fin d × Fin d, (x ij.1 * x ij.2) * B ij.1 ij.2 := by
    simp only [Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  simpa only [Fintype.sum_prod_type, conditionalMatrix] using h

theorem quadratic_mono_of_rational {d : ℕ} (A B : Mat d)
    (h : ∀ q : Fin d → ℚ, (fun i => (q i : ℝ)) ⬝ᵥ (A *ᵥ (fun i => (q i : ℝ))) ≤
      (fun i => (q i : ℝ)) ⬝ᵥ (B *ᵥ (fun i => (q i : ℝ)))) :
    ∀ x : Vec d, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
  have hd : DenseRange (fun q : Fin d → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  have hc : IsClosed {x : Vec d | x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)} := by
    apply isClosed_le <;> unfold Matrix.mulVec dotProduct <;> fun_prop
  have hi : Set.range (fun q : Fin d → ℚ => fun i => (q i : ℝ)) ⊆
      {x : Vec d | x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)} := by
    rintro _ ⟨q, rfl⟩
    exact h q
  intro x
  exact closure_minimal hi hc (hd x)

theorem conditional_matrix_domination {Ω : Type*}
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (A G : Ω → Mat d) (κ : ℝ)
    (hA : ∀ i j, Integrable (fun ω => A ω i j) μ)
    (hcov : ∀ x : Vec d, μ[fun ω => x ⬝ᵥ (A ω *ᵥ x) | m] ≤ᵐ[μ]
      fun ω => κ * (x ⬝ᵥ (G ω *ᵥ x))) :
    ∀ᵐ ω ∂μ, ∀ x : Vec d, x ⬝ᵥ (conditionalMatrix m μ A ω *ᵥ x) ≤
      κ * (x ⬝ᵥ (G ω *ᵥ x)) := by
  have hq : ∀ᵐ ω ∂μ, ∀ q : Fin d → ℚ,
      (fun i => (q i : ℝ)) ⬝ᵥ (conditionalMatrix m μ A ω *ᵥ (fun i => (q i : ℝ))) ≤
      κ * ((fun i => (q i : ℝ)) ⬝ᵥ (G ω *ᵥ (fun i => (q i : ℝ)))) := by
    apply ae_all_iff.mpr
    intro q
    filter_upwards [conditional_quadratic m μ A hA (fun i => (q i : ℝ)),
      hcov (fun i => (q i : ℝ))] with ω he hc
    rwa [he] at hc
  filter_upwards [hq] with ω hq
  have h := quadratic_mono_of_rational (conditionalMatrix m μ A ω) (κ • G ω)
    (fun q => by simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hq q)
  simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using h

theorem cross_gram_quadratic {m d : ℕ} (C : Matrix (Fin m) (Fin d) ℝ) (x : Vec d) :
    x ⬝ᵥ ((Cᵀ * C) *ᵥ x) = ∑ r, (C *ᵥ x) r ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, sq]

theorem reference_cross_entry_memLp {Ω I : Type*} [Fintype I]
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (hm : m ≤ mΩ)
    {b d : ℕ} (z : I → Ω → Vec b) (v : I → Ω → Vec d)
    (hz : ∀ j r, MemLp (fun ω => z j ω r) 2 μ)
    (hv : ∀ j i, StronglyMeasurable[m] (fun ω => v j ω i))
    (hvb : ∀ j i, ∃ D, ∀ ω, ‖v j ω i‖ ≤ D) (r : Fin b) (i : Fin d) :
    MemLp (fun ω => referenceCross (fun j => z j ω) (fun j => v j ω) r i) 2 μ := by
  have hprod (j : I) : MemLp (fun ω => z j ω r * v j ω i) 2 μ := by
    obtain ⟨D, hD⟩ := hvb j i
    simpa only [mul_comm] using (hz j r).mul (r := 2) (memLp_top_of_bound ((hv j i).mono hm).aestronglyMeasurable D
      (Filter.Eventually.of_forall hD))
  simpa only [referenceCross, Matrix.sum_apply, Matrix.vecMulVec_apply] using
    memLp_finset_sum Finset.univ (fun j _ => hprod j)

theorem conditional_reference_gram_domination {Ω I : Type*} [Fintype I]
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (hm : m ≤ mΩ)
    {b d : ℕ} (z : I → Ω → Vec b) (v : I → Ω → Vec d) (κ : ℝ)
    (hz : ∀ j r, MemLp (fun ω => z j ω r) 2 μ)
    (hv : ∀ j i, StronglyMeasurable[m] (fun ω => v j ω i))
    (hvb : ∀ j i, ∃ D, ∀ ω, ‖v j ω i‖ ≤ D)
    (hcov : ∀ x : Vec d,
      μ[fun ω => ∑ r, (referenceCross (fun j => z j ω) (fun j => v j ω) *ᵥ x) r ^ 2 | m] ≤ᵐ[μ]
      fun ω => κ * ∑ j, (v j ω ⬝ᵥ x) ^ 2) :
    ∀ᵐ ω ∂μ, ∀ x : Vec d,
      x ⬝ᵥ (conditionalMatrix m μ (fun ω =>
        (referenceCross (fun j => z j ω) (fun j => v j ω))ᵀ *
        referenceCross (fun j => z j ω) (fun j => v j ω)) ω *ᵥ x) ≤
      κ * (x ⬝ᵥ (referenceGram (fun j => v j ω) *ᵥ x)) := by
  let C := fun ω => referenceCross (fun j => z j ω) (fun j => v j ω)
  have hC (r : Fin b) (i : Fin d) : MemLp (fun ω => C ω r i) 2 μ :=
    reference_cross_entry_memLp m μ hm z v hz hv hvb r i
  apply conditional_matrix_domination m μ (fun ω => (C ω)ᵀ * C ω)
    (fun ω => referenceGram (fun j => v j ω)) κ
  · intro i j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using
      integrable_finset_sum Finset.univ (fun r _ => (hC r i).integrable_mul (hC r j))
  · intro x
    simpa only [C, cross_gram_quadratic, reference_gram_quadratic] using hcov x

noncomputable def finiteNoiseState {Ω : Type*} {b : ℕ} (c : Fin b → ℕ → ℝ)
    (w : ℕ → Ω → ℝ) (n : ℕ) (j : Fin n) (ω : Ω) : Vec b :=
  fun r => ∑ i : Fin n, causalKernel (c r) i j * w i.val ω

theorem finite_noise_state_memLp {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    {b : ℕ} (c : Fin b → ℕ → ℝ) (w : ℕ → Ω → ℝ)
    (hw : ∀ i, MemLp (w i) 2 μ) (n : ℕ) (j : Fin n) (r : Fin b) :
    MemLp (fun ω => finiteNoiseState c w n j ω r) 2 μ :=
  memLp_finset_sum Finset.univ fun i _ => (hw i.val).const_mul _

theorem finite_reference_projection_bound {Ω I : Type*} [Fintype I] {d : ℕ}
    (v : I → Ω → Vec d) (hvb : ∀ j i, ∃ D, ∀ ω, ‖v j ω i‖ ≤ D) (x : Vec d) (j : I) :
    ∃ D, ∀ ω, ‖v j ω ⬝ᵥ x‖ ≤ D := by
  choose D hD using hvb
  refine ⟨∑ i, D j i * |x i|, fun ω => ?_⟩
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_mul, Real.norm_eq_abs (x i)]
    exact mul_le_mul_of_nonneg_right (hD j i ω) (abs_nonneg _))

theorem finite_state_gram_covariance {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (variance : ℝ) (hvar0 : 0 ≤ variance)
    (hw : ∀ i, StronglyMeasurable[F (i + 1)] (w i)) (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hmean : ∀ i, μ[w i | F i] =ᵐ[μ] fun _ => 0)
    (hvar : ∀ i, μ[fun ω => w i ω * w i ω | F i] =ᵐ[μ] fun _ => variance)
    {b d : ℕ} (c : Fin b → ℕ → ℝ) (hc : ∀ r, Summable (fun j => |c r j|))
    (n : ℕ) (v : Fin n → Ω → Vec d)
    (hv : ∀ j i, StronglyMeasurable[F 0] (fun ω => v j ω i))
    (hvb : ∀ j i, ∃ D, ∀ ω, ‖v j ω i‖ ≤ D) :
    ∀ᵐ ω ∂μ, ∀ x : Vec d,
      x ⬝ᵥ (conditionalMatrix (F 0) μ (fun ω =>
        (referenceCross (fun j => finiteNoiseState c w n j ω) (fun j => v j ω))ᵀ *
        referenceCross (fun j => finiteNoiseState c w n j ω) (fun j => v j ω)) ω *ᵥ x) ≤
      (variance * ∑ r, (∑' j, |c r j|) ^ 2) *
        (x ⬝ᵥ (referenceGram (fun j => v j ω) *ᵥ x)) := by
  apply conditional_reference_gram_domination (F 0) μ (F.le 0)
    (finiteNoiseState c w n) v _ (finite_noise_state_memLp μ c w hL2 n) hv hvb
  intro x
  have ha (j : Fin n) : StronglyMeasurable[F 0] (fun ω => v j ω ⬝ᵥ x) :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ => (hv j i).mul_const (x i)
  have h := martingale_stable_filter_covariance μ F w variance hvar0 hw hL2 hmean hvar
    c hc n (fun j ω => v j ω ⬝ᵥ x) ha (finite_reference_projection_bound v hvb x)
  have he (ω : Ω) (r : Fin b) :
      (referenceCross (fun j => finiteNoiseState c w n j ω) (fun j => v j ω) *ᵥ x) r =
        ∑ j, (∑ i, causalKernel (c r) i j * w i.val ω) * (v j ω ⬝ᵥ x) := by
    rw [cross_action]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, finiteNoiseState, mul_comm]
  simpa only [he, mul_assoc] using h

end GramCov
