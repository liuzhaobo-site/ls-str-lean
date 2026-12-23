import TAC.VectorScore
import Paper.SourceFilterGram
import Paper.SourceInformationUpper
namespace TAC
open Paper002 Matrix GramCov.RecordMeasure
open scoped MatrixOrder
set_option maxHeartbeats 1500000
-- main.tex 288–310, 358–376. Stop the proposed row before a Gram overshoot.
-- Only the prefix energy of the actual noise is used.
theorem filter_budget {d : ℕ} (A : Mat d) (ha : A.PosDef) (N : ℕ)
    (v z : ℕ → Vec d) (w : ℕ → ℝ) (c : Vec d → ℕ → ℝ)
    (L C D : ℝ) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hw : ∑ j ∈ Finset.range N, w j^2 ≤ D*(L+N))
    (hs : ∀ x, Summable fun j => |c x j|)
    (hr : ∀ x, ∑ j ∈ Finset.range N, (x ⬝ᵥ z j)^2 ≤ energy A x)
    (hb : ∀ x, (∑' j, |c x j|)^2 * (L+N) ≤ C * energy A x)
    (he : ∀ x, ∀ j < N, x ⬝ᵥ v j = x ⬝ᵥ z j +
      PowerSeries.coeff j (PowerSeries.mk (c x)*PowerSeries.mk w)) :
    (∑ j ∈ Finset.range N, vecMulVec (v j) (v j)) ≤ (2+2*D*C) • A := by
  have hp : (∑ j ∈ Finset.range N, vecMulVec (v j) (v j)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun j _ => (Paper002.Moment.outer_positive (v j)).nonneg)
  apply Matrix.le_iff.mpr
  refine ⟨(ha.posSemidef.smul (show 0 ≤ 2+2*D*C by positivity)).isHermitian.sub hp.isHermitian,?_⟩
  intro x
  simp only [star_trivial,Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  apply sub_nonneg.mpr
  have hi := information_quadratic_prefix 0 v N x
  simp only [information,zero_add,zero_mulVec,dotProduct_zero] at hi
  rw [hi]
  let f := fun j => PowerSeries.coeff j (PowerSeries.mk (c x)*PowerSeries.mk w)
  have hf : ∑ j ∈ Finset.range N, (f j)^2 ≤ D*(C*energy A x) := by
    refine (summable_convolution_prefix_energy (c x) w (hs x) N).trans
      ((mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans ?_)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hb x) hd
  have hu : ∑ j ∈ Finset.range N, (x ⬝ᵥ v j)^2 ≤
      ∑ j ∈ Finset.range N, (2*(x ⬝ᵥ z j)^2 + 2*(f j)^2) := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [he x j (Finset.mem_range.mp hj)]
    unfold f
    nlinarith [sq_nonneg (x ⬝ᵥ z j - PowerSeries.coeff j (PowerSeries.mk (c x)*PowerSeries.mk w))]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hu
  unfold energy at *
  linarith only [hr x,hf,hu]

open MeasureTheory GramCov Paper002.Moment
open scoped ProbabilityTheory ENNReal
-- main.tex 358–376. Filtered noise times the next innovation. No deterministic Gram
-- budget on the random regressors is required.
theorem filtered_score {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {d : ℕ} (F : Filtration ℕ mΩ) (B : ℕ → Ω → Mat d)
    (hBm : ∀ t,Measurable[F 0] (B t)) (hB : ∀ t ω,(B t ω).PosDef)
    (hmono : ∀ ω,Monotone (fun t => B t ω))
    (v : ℕ → Ω → Vec d) (hv : ∀ j,Measurable[F j] (v j))
    (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w (j+1)))
    (J D s C₂ Cₛ ε L : ℝ)
    (hJ : 0≤J) (hD : 0≤D) (hs : 2<s) (hC₂ : 0≤C₂) (hCₛ : 0≤Cₛ) (hε : 0<ε) (hL : 1≤L)
    (hmean : ∀ j,μ[w (j+1)|F j]=ᵐ[μ] fun _ => 0)
    (hsecond : ∀ j,positiveConditionalMoment (F j) μ
      (fun ω => ENNReal.ofReal (w (j+1) ω^2))≤ᵐ[μ] fun _ => ENNReal.ofReal C₂)
    (hhigh : ∀ j,positiveConditionalMoment (F j) μ
      (fun ω => ENNReal.ofReal (|w (j+1) ω|^s))≤ᵐ[μ] fun _ => ENNReal.ofReal Cₛ)
    (C : ℝ) (hC : 0 ≤ C) (hCL : C ≤ L)
    (hLbound : ∀ ω,L • (1:Mat d)≤B 0 ω)
    (hupper : ∀ t ω,B t ω≤B 0 ω+(C*(t:ℝ)) • (1:Mat d))
    (z : ℕ → Ω → Vec d) (c : Ω → Vec d → ℕ → ℝ)
    (hsum : ∀ ω x, Summable fun j => |c ω x j|)
    (href : ∀ ω N x, ∑ j ∈ Finset.range N, (x ⬝ᵥ z j ω)^2 ≤ energy (B N ω) x)
    (hcoef : ∀ ω (N : ℕ) x, (∑' j, |c ω x j|)^2 * (L+(N:ℝ)) ≤ J * energy (B N ω) x)
    (heq : ∀ ω x j, x ⬝ᵥ v j ω = x ⬝ᵥ z j ω +
      PowerSeries.coeff j (PowerSeries.mk (c ω x)*PowerSeries.mk (fun i => w (i+1) ω))) :
    let V := vectorConstant d s C₂ Cₛ * (d:ℝ)^(s/2)
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤
        |V*2^(s/2)/ε^s*(2+2*D*J)^(s/2)| *((1+1/(s/2-1))*L^(1-s/2))) ∧
      ∀ ω ∉ E, ∀ t,
        (∀ N ≤ t, (∑ i ∈ Finset.range N, w (i+1) ω ^2) ≤ D*(L+N)) →
        ‖WithLp.toLp 2 (inverseSqrt (B t ω) *ᵥ predictableSum v w t ω)‖ ≤
          ε*Real.sqrt (2*(1+d/Real.log 2))*Real.sqrt ⌊L+Real.log (1+(t:ℝ))⌋₊  := by
  intro V
  obtain ⟨E,he,hp,ha⟩ := score_before μ F B hBm hB hmono v hv w hw (2+2*D*J) s C₂ Cₛ ε L
    (by positivity) hs hC₂ hCₛ hε hL hmean hsecond hhigh C hC hCL hLbound hupper
  refine ⟨E,he,hp,fun ω hω t ht => ha ω hω t fun j hj => ?_⟩
  exact filter_budget (B (j+1) ω) (hB _ _) (j+1) (fun i => v i ω) (fun i => z i ω)
    (fun i => w (i+1) ω) (c ω) L J D hJ hD (ht _ hj) (hsum ω) (href ω _) (hcoef ω _)
    (fun x i _ => heq ω x i)
end TAC
