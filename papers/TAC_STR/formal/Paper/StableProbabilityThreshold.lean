import Paper.StableTailExtension
set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace GramCov.StableEstimates

theorem simultaneous_tail_probability_threshold (p Ccross Ctail α : ℝ)
    (hp : 1<p) (hα : 0<α) :
    ∃R : ℝ,1≤R ∧ 3*(Ccross/R+Ctail*R^(1-p))≤α := by
  have h1 : Tendsto (fun R : ℝ=>Ccross/R) atTop (nhds 0):=tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun R : ℝ=>Ctail*R^(1-p)) atTop (nhds 0):=by
    simpa only [neg_sub,mul_zero] using
      (tendsto_rpow_neg_atTop (show 0<p-1 by linarith)).const_mul Ctail
  have ht : Tendsto (fun R : ℝ=>3*(Ccross/R+Ctail*R^(1-p))) atTop (nhds 0):=by
    simpa only [add_zero,mul_zero] using (h1.add h2).const_mul 3
  have he:=ht.eventually (eventually_le_nhds hα)
  obtain ⟨R,hR⟩:=eventually_atTop.mp he
  exact ⟨max 1 R,le_max_left _ _,hR _ (le_max_right _ _)⟩

end GramCov.StableEstimates
