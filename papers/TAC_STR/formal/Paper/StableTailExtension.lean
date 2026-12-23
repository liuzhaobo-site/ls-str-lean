import Paper.StableFiniteTails
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

theorem conditional_event_le_one {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ) (E : Set Ω) (hE : MeasurableSet E) :
    μ[E.indicator (fun _=>(1:ℝ))|m]≤ᵐ[μ]fun _=>1 := by
  have hh:=condExp_mono (m:=m) ((integrable_const (1:ℝ)).indicator hE)
    (integrable_const (1:ℝ)) (ae_of_all μ (fun ω=>by
      by_cases hω : ω∈E <;> simp [hω]))
  simpa only [condExp_const hm] using hh

theorem extend_conditional_power_tail {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (E : ℝ→Set Ω) (hE : ∀R,MeasurableSet (E R)) (p C R0 : ℝ)
    (hp : 1<p) (hC : 0≤C) (hR0 : 1≤R0)
    (ht : ∀R : ℝ,R0≤R→μ[(E R).indicator (fun _=>(1:ℝ))|m]≤ᵐ[μ]fun _=>C*R^(1-p)) :
    ∃K : ℝ,0≤K ∧ ∀R : ℝ,1≤R→
      μ[(E R).indicator (fun _=>(1:ℝ))|m]≤ᵐ[μ]fun _=>K*R^(1-p) := by
  let K:=C+R0^(p-1)
  refine ⟨K,by dsimp [K];positivity,?_⟩
  intro R hR
  by_cases hlarge : R0≤R
  · exact (ht R hlarge).trans (ae_of_all μ (fun _=>mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (by linarith) _)))
  · have hRpos : 0<R:=by linarith
    have hR0pos : 0<R0:=by linarith
    have hr:=Real.rpow_le_rpow_of_nonpos hRpos (le_of_not_ge hlarge) (show 1-p≤0 by linarith)
    have hh : 1≤R0^(p-1)*R^(1-p) := by
      have he : R0^(p-1)*R0^(1-p)=1 := by
        rw [←Real.rpow_add hR0pos,show p-1+(1-p)=0 by ring,Real.rpow_zero]
      calc
        1=R0^(p-1)*R0^(1-p):=he.symm
        _≤R0^(p-1)*R^(1-p):=mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hR0pos.le (p-1))
    exact (conditional_event_le_one m μ hm (E R) (hE R)).trans (ae_of_all μ (fun _=>
      hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (Real.rpow_nonneg hRpos.le _))))

end GramCov.StableEstimates
