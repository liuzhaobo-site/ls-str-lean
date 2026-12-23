import Paper.LocalNoiseEnvelope
import LegacyPaper002.ConditionalUnion
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

-- main.tex449: the terminal state is controlled by a true moment tail, summed over all times.
theorem initial_power_linear_crossing {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (f : ℕ→Ω→ℝ) (hf : ∀n,Measurable (f n))
    (p C ε : ℝ) (hp : 1<p) (hC : 0≤C) (hε : 0<ε)
    (hbound : ∀n,positiveConditionalMoment m μ (fun ω=>ENNReal.ofReal (|f n ω|^p))≤ᵐ[μ]
      fun _=>ENNReal.ofReal C) (R : ℝ) (hR : 1≤R) :
    μ[({ω | ∃n : ℕ,ε*(R+n)< |f n ω|}).indicator (fun _=>(1:ℝ))|m]≤ᵐ[μ]
      fun _=>(C*ε^(-p)*(1+1/(p-1)))*R^(1-p) := by
  let E:=fun n : ℕ=>{ω | ε*(R+n)< |f n ω|}
  let a:=fun n : ℕ=>(C*ε^(-p))*(R+n)^(-p)
  let B:=(C*ε^(-p)*(1+1/(p-1)))*R^(1-p)
  have hE (n : ℕ) : MeasurableSet (E n):=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hf n))
  have ht (n : ℕ) : μ[(E n).indicator (fun _=>(1:ℝ))|m]≤ᵐ[μ]fun _=>a n := by
    have hpos : 0<ε*(R+(n:ℝ)):=mul_pos hε (by positivity)
    have hh:=GramCov.LinearMartingale.conditional_tail_of_subset m μ hm
      (fun ω=>ENNReal.ofReal (|f n ω|^p))
      ((continuous_abs.measurable.comp (hf n)).pow_const p).ennreal_ofReal
      (E n) (hE n) ((ε*(R+n))^p) C (Real.rpow_pos_of_pos hpos _) hC
      (by intro ω hω;exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hpos.le hω.le (by linarith)))
      (hbound n)
    have he : C/(ε*(R+(n:ℝ)))^p=a n := by
      rw [Real.mul_rpow hε.le (by positivity),div_eq_mul_inv,_root_.mul_inv_rev]
      rw [←Real.rpow_neg hε.le,←Real.rpow_neg (by positivity : 0≤R+(n:ℝ))]
      dsimp [a]
      ring
    simpa only [he] using hh
  have hh:=conditional_union_bound m μ hm E hE (fun n _=>a n) (fun _=>B)
    (fun _=>integrable_const _) (integrable_const _) stronglyMeasurable_const ht
    (by
      intro N ω
      dsimp only [a,B]
      rw [←Finset.mul_sum]
      have hb:=mul_le_mul_of_nonneg_left (GramCov.LocalEnergy.shifted_power_prefix_budget R p hR hp N)
        (mul_nonneg hC (Real.rpow_nonneg hε.le (-p)))
      simpa only [mul_assoc] using hb)
  have he : (⋃n,E n)={ω | ∃n : ℕ,ε*(R+n)< |f n ω|} := by ext ω;simp [E]
  simpa only [he,B] using hh

end GramCov.StableEstimates
