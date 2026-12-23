import Paper.LiteratureTroppResolvent
import Paper.BoundedMatrix

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace GramCov.LiteratureTropp
open Matrix RLS MeasureTheory Filter
open scoped GramCov MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology

theorem conditional_sandwich_trace {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {d : ℕ} (P D : Ω → Mat d)
    (hP : ∀ i j, StronglyMeasurable[m] (fun ω => P ω i j))
    (hD : ∀ i j, Integrable (fun ω => D ω i j) μ)
    (ht : Integrable (fun ω => Matrix.trace (P ω*D ω*P ω)) μ) :
    μ[fun ω => Matrix.trace (P ω*D ω*P ω) | m] =ᵐ[μ]
      fun ω => Matrix.trace (P ω*conditionalMatrix m μ D ω*P ω) := by
  have hc (ω : Ω) (A : Mat d) : Matrix.trace (P ω*A*P ω)=Matrix.trace ((P ω*P ω)*A) := by
    exact (Matrix.trace_mul_cycle (P ω) A (P ω)).trans (by rw [Matrix.mul_assoc])
  have hp (i j : Fin d) : StronglyMeasurable[m] (fun ω => (P ω*P ω) i j) := by
    simpa only [Matrix.mul_apply] using Finset.stronglyMeasurable_fun_sum Finset.univ
      (fun k _ => (hP i k).mul (hP k j))
  have ht' : Integrable (fun ω => Matrix.trace ((P ω*P ω)*D ω)) μ := by
    simpa only [hc] using ht
  have hh := conditional_random_trace m μ hm (fun ω => P ω*P ω) D hp hD ht'
  simpa only [hc] using hh

theorem trace_mono {d : ℕ} (A B : Mat d) (h : A ≤ B) : Matrix.trace A ≤ Matrix.trace B := by
  have hh := (Matrix.le_iff.mp h).trace_nonneg
  simpa only [Matrix.trace_sub, sub_nonneg] using hh

theorem sandwich_mono {d : ℕ} (P A B : Mat d) (hP : P.IsHermitian) (h : A ≤ B) :
    P*A*P ≤ P*B*P := by
  have hh := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same P
  have hP' : Pᴴ=P := hP
  apply Matrix.le_iff.mpr
  convert hh using 1 <;> simp only [hP', Matrix.mul_sub, Matrix.sub_mul]

theorem conditional_trace_step {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {d : ℕ} (P Q D M : Ω → Mat d) (a b κ : ℝ) (hκ : 0 ≤ κ)
    (hscale : κ*b ≤ a)
    (hP : ∀ i j, StronglyMeasurable[m] (fun ω => P ω i j))
    (hPH : ∀ ω, (P ω).IsHermitian) (hM0 : ∀ ω, 0 ≤ M ω)
    (hPi : Integrable (fun ω => Matrix.trace (P ω)) μ)
    (hQi : Integrable (fun ω => Matrix.trace (Q ω)) μ)
    (hDi : ∀ i j, Integrable (fun ω => D ω i j) μ)
    (hDDi : ∀ i j, Integrable (fun ω => (D ω*D ω) i j) μ)
    (hPDi : Integrable (fun ω => Matrix.trace (P ω*D ω*P ω)) μ)
    (hPDDi : Integrable (fun ω => Matrix.trace (P ω*(D ω*D ω)*P ω)) μ)
    (hmean : conditionalMatrix m μ D =ᵐ[μ] fun ω => -(a • M ω))
    (hsecond : conditionalMatrix m μ (fun ω => D ω*D ω) ≤ᵐ[μ] fun ω => b • M ω)
    (hstep : ∀ᵐ ω ∂μ, Q ω ≤ P ω+P ω*D ω*P ω+κ • (P ω*(D ω*D ω)*P ω)) :
    μ[fun ω => Matrix.trace (Q ω) | m] ≤ᵐ[μ] fun ω => Matrix.trace (P ω) := by
  have hti := (hPi.add hPDi).add (hPDDi.const_mul κ)
  have horder : (fun ω => Matrix.trace (Q ω)) ≤ᵐ[μ]
      fun ω => Matrix.trace (P ω)+Matrix.trace (P ω*D ω*P ω)+
        κ*Matrix.trace (P ω*(D ω*D ω)*P ω) := by
    filter_upwards [hstep] with ω hω
    simpa only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] using trace_mono _ _ hω
  have hpmeas : StronglyMeasurable[m] (fun ω => Matrix.trace (P ω)) := by
    exact Finset.stronglyMeasurable_fun_sum Finset.univ (fun i _ => hP i i)
  have hcondP := condExp_of_stronglyMeasurable hm hpmeas hPi
  have hlin1 := condExp_add hPi hPDi m
  have hlin2 := condExp_add (hPi.add hPDi) (hPDDi.const_mul κ) m
  have hlin3 := condExp_smul (μ := μ) κ (fun ω => Matrix.trace (P ω*(D ω*D ω)*P ω)) m
  have hfirst := conditional_sandwich_trace m μ hm P D hP hDi hPDi
  have hsec := conditional_sandwich_trace m μ hm P (fun ω => D ω*D ω) hP hDDi hPDDi
  have hce := condExp_mono (m := m) hQi hti horder
  filter_upwards [hce,hlin1,hlin2,hlin3,hfirst,hsec,hmean,hsecond]
      with ω hce hlin1 hlin2 hlin3 hfirst hsec hmean hsecond
  have hs : Matrix.trace (P ω*conditionalMatrix m μ (fun ω => D ω*D ω) ω*P ω) ≤
      b*Matrix.trace (P ω*M ω*P ω) := by
    have hh := trace_mono _ _ (sandwich_mono (P ω) _ _ (hPH ω) hsecond)
    simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] using hh
  have hz : 0 ≤ Matrix.trace (P ω*M ω*P ω) := by
    have hh := (hM0 ω).posSemidef.conjTranspose_mul_mul_same (P ω)
    have hP' : (P ω)ᴴ=P ω := hPH ω
    rw [hP'] at hh
    exact hh.trace_nonneg
  have hcoef := mul_le_mul_of_nonneg_right hscale hz
  have hsk := mul_le_mul_of_nonneg_left hs hκ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlin1 hlin2 hlin3
  change μ[fun ω => κ*Matrix.trace (P ω*(D ω*D ω)*P ω) | m] ω=
    κ*μ[fun ω => Matrix.trace (P ω*(D ω*D ω)*P ω) | m] ω at hlin3
  rw [hlin2,hlin1,hcondP,hlin3,hfirst,hsec,hmean] at hce
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul] at hce
  nlinarith

end GramCov.LiteratureTropp
