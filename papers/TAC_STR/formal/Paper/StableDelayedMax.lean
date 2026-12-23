import Paper.StableConvolution
import Paper.StableFrobenius
import Paper.StableMaximal

set_option autoImplicit false
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

noncomputable def delayedMaxEnergy {Ω : Type*} {d : ℕ} (w : ℕ→Ω→ℝ)
    (v : ℕ→Ω→GramCov.RLS.Vec d) (N a : ℕ) (ω : Ω) : ℝ :=
  ∑i, (Doob.runMax (fun n ω=>|∑j∈range n,v (j+a+1) ω i*w j ω|) (N-(a+1)) ω)^2

-- main.tex440–444: every actual cross prefix is bounded by the same delayed martingale maxima.
theorem actual_cross_maximum_domination {Ω : Type*} {b d : ℕ}
    (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (w : ℕ→Ω→ℝ) (v : ℕ→Ω→GramCov.RLS.Vec d)
    (N t : ℕ) (ht : t≤N) (ω : Ω) :
    ‖matrixEuclidean (∑j∈range t,vecMulVec (GramCov.linearNoiseRun F c w j ω) (v j ω))‖^2≤
      (∑a∈range N,‖WithLp.toLp 2 ((F^a)*ᵥc)‖)*
        (∑a∈range N,‖WithLp.toLp 2 ((F^a)*ᵥc)‖*delayedMaxEnergy w v N a ω) := by
  let h:=fun a=>‖WithLp.toLp 2 ((F^a)*ᵥc)‖
  let vv:=fun a=>∑i∈range (t-(a+1)),w i ω • v (i+a+1) ω
  have hv (a : ℕ) : ‖WithLp.toLp 2 (vv a)‖^2≤delayedMaxEnergy w v N a ω := by
    rw [EuclideanSpace.norm_sq_eq]
    apply sum_le_sum
    intro i hi
    have hmax : |∑j∈range (t-(a+1)),v (j+a+1) ω i*w j ω|≤
        Doob.runMax (fun n ω=>|∑j∈range n,v (j+a+1) ω i*w j ω|) (N-(a+1)) ω := by
      exact Finset.le_sup' (fun n=>|∑j∈range n,v (j+a+1) ω i*w j ω|)
        (mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le_sub_right ht _)))
    have he : vv a i=∑j∈range (t-(a+1)),v (j+a+1) ω i*w j ω := by
      simp only [vv,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    simpa only [PiLp.toLp_apply,Real.norm_eq_abs,he] using
      pow_le_pow_left₀ (abs_nonneg _) hmax 2
  rw [actual_cross_convolution]
  have hb:=finite_outer_frobenius_square (range t) (fun a=>(F^a)*ᵥc) vv
  have hsum : (∑a∈range t,h a)≤∑a∈range N,h a :=
    sum_le_sum_of_subset_of_nonneg (range_mono ht) (fun _ _ _=>norm_nonneg _)
  have hinner : (∑a∈range t,h a*‖WithLp.toLp 2 (vv a)‖^2)≤
      ∑a∈range N,h a*delayedMaxEnergy w v N a ω := by
    calc
      _≤∑a∈range t,h a*delayedMaxEnergy w v N a ω :=
        sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (hv a) (norm_nonneg _))
      _≤_ := sum_le_sum_of_subset_of_nonneg (range_mono ht)
        (fun _ _ _=>mul_nonneg (norm_nonneg _) (sum_nonneg (fun _ _=>sq_nonneg _)))
  exact hb.trans (mul_le_mul hsum hinner
    (sum_nonneg (fun _ _=>mul_nonneg (norm_nonneg _) (sq_nonneg _)))
    (sum_nonneg (fun _ _=>norm_nonneg _)))

theorem shifted_nonnegative_sum_le (f : ℕ→ℝ) (hf : ∀j,0≤f j) (N a : ℕ) :
    (∑j∈range (N-a),f (j+a))≤∑j∈range N,f j := by
  classical
  rw [←Finset.sum_image (f:=f) (g:=fun j : ℕ=>j+a) (by
    intro i hi j hj he
    dsimp only at he
    omega)]
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hj
    have hiN:=mem_range.mp hi
    exact mem_range.mpr (by omega)
  · intro j hj hjnot
    exact hf j

-- The exact delayed-martingale energy bound; no probabilistic target is assumed.
theorem delayed_max_energy_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (w : ℕ→Ω→ℝ) {d : ℕ} (v : ℕ→Ω→GramCov.RLS.Vec d) (variance : ℝ)
    (hv0 : 0≤variance) (hw : ∀j,StronglyMeasurable[F (j+1)] (w j))
    (hL2 : ∀j,MemLp (w j) 2 μ)
    (hmean : ∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|F j]=ᵐ[μ]fun _=>variance)
    (hv : ∀j i,StronglyMeasurable[F 0] (fun ω=>v j ω i))
    (hvb : ∀j i,∃K,∀ω,‖v j ω i‖≤K) (N a : ℕ) :
    positiveConditionalMoment (F 0) μ
      (fun ω=>ENNReal.ofReal (delayedMaxEnergy w v N a ω))≤ᵐ[μ]
      fun ω=>ENNReal.ofReal (4*variance*∑j∈range N,∑i,v j ω i^2) := by
  classical
  let X:=fun i : Fin d=>fun ω=>
    (Doob.runMax (fun n ω=>|∑j∈range n,v (j+a+1) ω i*w j ω|) (N-(a+1)) ω)^2
  have hXm (i : Fin d) : Measurable (X i) := by
    apply Measurable.pow_const
    apply Finset.measurable_range_sup''
    intro n hn
    apply continuous_abs.measurable.comp
    exact Finset.measurable_sum _ (fun j _=>
      ((hv (j+a+1) i).measurable.mono (F.le 0) le_rfl).mul
        ((hw j).measurable.mono (F.le (j+1)) le_rfl))
  have heq : (fun ω=>ENNReal.ofReal (delayedMaxEnergy w v N a ω))=
      fun ω=>∑i,ENNReal.ofReal (X i ω) := by
    funext ω
    exact ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg _)
  rw [heq]
  have hs:=positive_moment_finset_sum Finset.univ (F 0) μ (F.le 0)
    (fun i ω=>ENNReal.ofReal (X i ω)) (fun i=>(hXm i).ennreal_ofReal)
  have hb : ∀ᵐω∂μ,∀i : Fin d,
      positiveConditionalMoment (F 0) μ (fun x=>ENNReal.ofReal (X i x)) ω≤
      ENNReal.ofReal (4*variance*∑j∈range (N-(a+1)),v (j+a+1) ω i^2) := by
    apply ae_all_iff.mpr
    intro i
    exact initially_weighted_doob_square μ F w (fun j ω=>v (j+a+1) ω i)
      variance hw hL2 hmean hvar (fun j=>hv (j+a+1) i) (fun j=>hvb (j+a+1) i) _
  filter_upwards [hs,hb] with ω hs hb
  rw [hs]
  calc
    _≤∑i,ENNReal.ofReal (4*variance*∑j∈range (N-(a+1)),v (j+a+1) ω i^2) :=
      sum_le_sum (fun i _=>hb i)
    _=ENNReal.ofReal (4*variance*∑j∈range (N-(a+1)),∑i,v (j+a+1) ω i^2) := by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>by positivity)]
      congr 1
      rw [←mul_sum,sum_comm]
    _≤_ := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0≤4*variance)
      have hh:=shifted_nonnegative_sum_le (fun j=>∑i,v j ω i^2)
        (fun _=>sum_nonneg (fun _ _=>sq_nonneg _)) N (a+1)
      simpa only [Nat.add_assoc] using hh

theorem delayed_max_energy_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (w : ℕ→Ω→ℝ) (v : ℕ→Ω→GramCov.RLS.Vec d)
    (hw : ∀j,Measurable (w j)) (hv : ∀j i,Measurable (fun ω=>v j ω i)) (N a : ℕ) :
    Measurable (delayedMaxEnergy w v N a) := by
  apply Finset.measurable_sum
  intro i hi
  apply Measurable.pow_const
  apply Finset.measurable_range_sup''
  intro n hn
  apply continuous_abs.measurable.comp
  exact Finset.measurable_sum _ (fun j _=>(hv (j+a+1) i).mul (hw j))

end GramCov.StableEstimates
