import Paper.ReferenceFiltration
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Order.LiminfLimsup

set_option autoImplicit false
namespace GramCov
open Matrix RLS MeasureTheory Filter Asymptotics
open scoped ProbabilityTheory Topology BigOperators

theorem normalized_cross_square_bound (a b : ℕ → ℝ) (N : ℕ) :
    ((∑ j ∈ Finset.range N, a j*b j)/(N:ℝ))^2 ≤
    ((∑ j ∈ Finset.range N, a j^2)/(N:ℝ))*((∑ j ∈ Finset.range N, b j^2)/(N:ℝ)) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) a b
  have he : ((∑ j ∈ Finset.range N, a j^2)/(N:ℝ))*((∑ j ∈ Finset.range N, b j^2)/(N:ℝ)) =
      ((∑ j ∈ Finset.range N, a j^2)*(∑ j ∈ Finset.range N, b j^2))/(N:ℝ)^2 := by ring
  rw [he,div_pow]
  exact div_le_div_of_nonneg_right h (sq_nonneg (N:ℝ))

theorem residual_cross_mean_tendsto_zero (a b : ℕ → ℝ) (v : ℝ)
    (ha : Tendsto (fun N => (∑ j ∈ Finset.range N, a j^2)/(N:ℝ)) atTop (𝓝 0))
    (hb : Tendsto (fun N => (∑ j ∈ Finset.range N, b j^2)/(N:ℝ)) atTop (𝓝 v)) :
    Tendsto (fun N => (∑ j ∈ Finset.range N, a j*b j)/(N:ℝ)) atTop (𝓝 0) := by
  have hp := ha.mul hb
  simp only [zero_mul] at hp
  have hs := squeeze_zero (fun N => sq_nonneg ((∑ j ∈ Finset.range N, a j*b j)/(N:ℝ)))
    (fun N => normalized_cross_square_bound a b N) hp
  have habs := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  change Tendsto (fun N => Real.sqrt (((∑ j ∈ Finset.range N, a j*b j)/(N:ℝ))^2)) atTop (𝓝 (Real.sqrt 0)) at habs
  simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] at habs
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)

theorem tracking_mean_of_residual_energy (a b : ℕ → ℝ) (v : ℝ)
    (ha : (fun N => ∑ j ∈ Finset.range N, a j^2) =o[atTop] (fun N => (N:ℝ)))
    (hb : Tendsto (fun N => (∑ j ∈ Finset.range N, b j^2)/(N:ℝ)) atTop (𝓝 v)) :
    Tendsto (fun N => (∑ j ∈ Finset.range N, (a j+b j)^2)/(N:ℝ)) atTop (𝓝 v) := by
  have ha' : Tendsto (fun N => (∑ j ∈ Finset.range N, a j^2)/(N:ℝ)) atTop (𝓝 0) := by
    apply (isLittleO_iff_tendsto (fun N hN => ?_)).mp ha
    have hn : N=0 := by exact_mod_cast hN
    simp [hn]
  have hc := residual_cross_mean_tendsto_zero a b v ha' hb
  have hlim := (ha'.add ((tendsto_const_nhds (x := (2:ℝ))).mul hc)).add hb
  simp only [mul_zero,zero_add] at hlim
  have he (N : ℕ) : (∑ j ∈ Finset.range N, (a j+b j)^2)/(N:ℝ) =
      (∑ j ∈ Finset.range N, a j^2)/(N:ℝ)+2*((∑ j ∈ Finset.range N, a j*b j)/(N:ℝ))+
      (∑ j ∈ Finset.range N, b j^2)/(N:ℝ) := by
    have hh : (∑ j ∈ Finset.range N, (a j+b j)^2) =
      (∑ j ∈ Finset.range N, a j^2)+2*(∑ j ∈ Finset.range N, a j*b j)+(∑ j ∈ Finset.range N, b j^2) := by
      simp only [add_sq,Finset.sum_add_distrib,mul_assoc]
      rw [← Finset.mul_sum]
    rw [hh]
    ring
  simp_rw [he]
  exact hlim

theorem closed_tracking_mean_of_residual_rate {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : Ω → ClosedState p q)
    (r w : ℕ → Ω → ℝ) (v : ℝ)
    (hR : ∀ᵐ ω ∂μ, (fun N => ∑ j ∈ Finset.range N,
      closedResidual p q truth (s₀ ω) (fun k => r k ω) (fun k => w k ω) j^2) =o[atTop] (fun N => (N:ℝ)))
    (hW : ∀ᵐ ω ∂μ, Tendsto (fun N => (∑ j ∈ Finset.range N, w j ω^2)/(N:ℝ)) atTop (𝓝 v)) :
    ∀ᵐ ω ∂μ, Tendsto (fun N => (∑ j ∈ Finset.range N,
      ((closedRun p q truth (s₀ ω) (fun k => r k ω) (fun k => w k ω) (j+1)).2.1 0-r j ω)^2)/(N:ℝ)) atTop (𝓝 v) := by
  filter_upwards [hR,hW] with ω hR hW
  have h := tracking_mean_of_residual_energy
    (fun j => closedResidual p q truth (s₀ ω) (fun k => r k ω) (fun k => w k ω) j)
    (fun j => w j ω) v hR hW
  have he (j : ℕ) : (closedRun p q truth (s₀ ω) (fun k => r k ω) (fun k => w k ω) (j+1)).2.1 0-r j ω =
      closedResidual p q truth (s₀ ω) (fun k => r k ω) (fun k => w k ω) j+w j ω := by
    rw [closed_output_equation,closedResidual]
    ring
  simpa only [he] using h

end GramCov
