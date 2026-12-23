import Paper.StableDelayedMax
import Paper.StableConditionalSum
import LegacyPaper002.CompanionNorm
set_option autoImplicit false
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

-- main.tex412–418: the exact4 maximal Frobenius estimate for the actual convolution.
theorem actual_cross_maximal_square {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {b d : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (w : ℕ→Ω→ℝ) (v : ℕ→Ω→GramCov.RLS.Vec d) (variance : ℝ)
    (hv0 : 0≤variance) (hw : ∀j,StronglyMeasurable[fil (j+1)] (w j))
    (hL2 : ∀j,MemLp (w j) 2 μ)
    (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|fil j]=ᵐ[μ]fun _=>variance)
    (hv : ∀j i,StronglyMeasurable[fil 0] (fun ω=>v j ω i))
    (hvb : ∀j i,∃K,∀ω,‖v j ω i‖≤K) (N : ℕ) :
    let C:=fun t ω=>∑j∈range t,vecMulVec (GramCov.linearNoiseRun F c w j ω) (v j ω)
    let S:=∑a∈range N,‖WithLp.toLp 2 ((F^a)*ᵥc)‖
    positiveConditionalMoment (fil 0) μ
      (fun ω=>ENNReal.ofReal ((Doob.runMax (fun t ω=>‖matrixEuclidean (C t ω)‖) N ω)^2))≤ᵐ[μ]
      fun ω=>ENNReal.ofReal (4*variance*S^2*∑j∈range N,∑i,v j ω i^2) := by
  classical
  dsimp only
  let C:=fun t ω=>∑j∈range t,vecMulVec (GramCov.linearNoiseRun F c w j ω) (v j ω)
  let h:=fun a=>‖WithLp.toLp 2 ((F^a)*ᵥc)‖
  let S:=∑a∈range N,h a
  let X:=fun ω=>(Doob.runMax (fun t ω=>‖matrixEuclidean (C t ω)‖) N ω)^2
  let Y:=fun ω=>∑a∈range N,(S*h a)*delayedMaxEnergy w v N a ω
  have hwa (j : ℕ) : Measurable (w j):=(hw j).measurable.mono (fil.le (j+1)) le_rfl
  have hva (j : ℕ) (i : Fin d) : Measurable (fun ω=>v j ω i):=(hv j i).measurable.mono (fil.le 0) le_rfl
  have hEnergy (a : ℕ) : Measurable (delayedMaxEnergy w v N a):=
    delayed_max_energy_measurable w v hwa hva N a
  have hC (t : ℕ) : Measurable (fun ω=>matrixEuclidean (C t ω)) := by
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    apply measurable_pi_lambda
    intro ij
    simpa only [C,Matrix.sum_apply,Matrix.vecMulVec_apply] using
      Finset.measurable_sum (range t) (fun j _=>
      (GramCov.initial_reference_response_measurable mΩ F c w (fun n=>(hw n).mono (fil.le (n+1))) j ij.1).measurable.mul (hva j ij.2))
  have hXm : Measurable X := by
    apply Measurable.pow_const
    exact Finset.measurable_range_sup'' (fun t _=>(hC t).norm)
  have hYm : Measurable Y := Finset.measurable_sum _ (fun a _=>measurable_const.mul (hEnergy a))
  have hdom : X≤ᵐ[μ]Y := by
    apply ae_of_all
    intro ω
    obtain ⟨t,ht,he⟩:=Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n:=N))
      (fun t=>‖matrixEuclidean (C t ω)‖)
    have htN : t≤N:=Nat.le_of_lt_succ (mem_range.mp ht)
    change ((range (N+1)).sup' _ (fun t=>‖matrixEuclidean (C t ω)‖))^2≤Y ω
    rw [he]
    have hh:=actual_cross_maximum_domination F c w v N t htN ω
    simpa only [Y,S,h,C,Finset.mul_sum,mul_assoc] using hh
  have hm:=positive_moment_mono (fil 0) μ (fil.le 0) _ _ hXm.ennreal_ofReal hYm.ennreal_ofReal
    (hdom.mono (fun _ hh=>ENNReal.ofReal_le_ofReal hh))
  have hb:=positive_weighted_sum_bound (fil 0) μ (fil.le 0) (range N) (fun a=>S*h a)
    (fun a _=>mul_nonneg (sum_nonneg (fun _ _=>norm_nonneg _)) (norm_nonneg _))
    (fun a=>delayedMaxEnergy w v N a) hEnergy
    (fun _ _=>sum_nonneg (fun _ _=>sq_nonneg _))
    (fun ω=>4*variance*∑j∈range N,∑i,v j ω i^2)
    (fun a _=>delayed_max_energy_bound μ fil w v variance hv0 hw hL2 hmean hvar hv hvb N a)
  filter_upwards [hm,hb] with ω hm hb
  refine hm.trans (hb.trans_eq ?_)
  congr 1
  rw [←mul_sum]
  dsimp only [S]
  ring

theorem stable_euclidean_impulse_summable {b : ℕ} (F : GramCov.RLS.Mat b)
    (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1) :
    Summable (fun a : ℕ=>‖WithLp.toLp 2 ((F^a)*ᵥc)‖) := by
  have hs:=GramCov.stable_matrix_impulse_summable F c hF
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun a=>Paper002.Moment.euclidean_norm_le_coordinate_abs ((F^a)*ᵥc))
  exact summable_sum (fun i _=>hs i)

-- Same exact source SF, with stability discharging its finiteness.
theorem stable_cross_maximal_square {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {b d : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (w : ℕ→Ω→ℝ) (v : ℕ→Ω→GramCov.RLS.Vec d) (variance : ℝ)
    (hv0 : 0≤variance) (hw : ∀j,StronglyMeasurable[fil (j+1)] (w j))
    (hL2 : ∀j,MemLp (w j) 2 μ)
    (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|fil j]=ᵐ[μ]fun _=>variance)
    (hv : ∀j i,StronglyMeasurable[fil 0] (fun ω=>v j ω i))
    (hvb : ∀j i,∃K,∀ω,‖v j ω i‖≤K) (N : ℕ) :
    let C:=fun t ω=>∑j∈range t,vecMulVec (GramCov.linearNoiseRun F c w j ω) (v j ω)
    let SF:=∑'a : ℕ,‖WithLp.toLp 2 ((F^a)*ᵥc)‖
    positiveConditionalMoment (fil 0) μ
      (fun ω=>ENNReal.ofReal ((Doob.runMax (fun t ω=>‖matrixEuclidean (C t ω)‖) N ω)^2))≤ᵐ[μ]
      fun ω=>ENNReal.ofReal (4*variance*SF^2*∑j∈range N,∑i,v j ω i^2) := by
  dsimp only
  have hb:=actual_cross_maximal_square μ fil F c w v variance hv0 hw hL2 hmean hvar hv hvb N
  have hs:=stable_euclidean_impulse_summable F c hF
  have hpart: (∑a∈range N,‖WithLp.toLp 2 ((F^a)*ᵥc)‖)≤∑'a : ℕ,‖WithLp.toLp 2 ((F^a)*ᵥc)‖:=
    hs.sum_le_tsum _ (fun _ _=>norm_nonneg _)
  filter_upwards [hb] with ω hb
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg (fun _ _=>norm_nonneg _)) hpart 2)
      (by positivity : 0≤4*variance)) (sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>sq_nonneg _)))

end GramCov.StableEstimates
