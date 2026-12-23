import Paper.StableDirectionalCovariance
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

theorem positive_conditional_cross_quadratic {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    {b d : ℕ} (C : Ω→Matrix (Fin b) (Fin d) ℝ)
    (hCm : ∀r i,Measurable (fun ω=>C ω r i))
    (hC : ∀r i,MemLp (fun ω=>C ω r i) 2 μ) (x : GramCov.RLS.Vec d) :
    positiveConditionalMoment m μ (fun ω=>ENNReal.ofReal (‖WithLp.toLp 2 (C ω*ᵥx)‖^2))=ᵐ[μ]
      fun ω=>ENNReal.ofReal (x⬝ᵥ(GramCov.conditionalMatrix m μ (fun ω=>(C ω)ᵀ*C ω) ω*ᵥx)) := by
  classical
  have hA (i j : Fin d) : Integrable (fun ω=>((C ω)ᵀ*C ω) i j) μ:=by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply] using
      integrable_finset_sum univ (fun r _=>(hC r i).integrable_mul (hC r j))
  have hX : Measurable (fun ω=>‖WithLp.toLp 2 (C ω*ᵥx)‖^2):=by
    apply Measurable.pow_const
    apply euclidean_norm_measurable
    apply measurable_pi_lambda
    intro r
    simpa only [Matrix.mulVec,dotProduct] using
      Finset.measurable_sum univ (fun i _=>(hCm r i).mul_const (x i))
  have hI : Integrable (fun ω=>‖WithLp.toLp 2 (C ω*ᵥx)‖^2) μ:=by
    have hi (r : Fin b) : MemLp (fun ω=>(C ω*ᵥx) r) 2 μ:=by
      simpa only [Matrix.mulVec,dotProduct] using memLp_finset_sum univ (fun i _=>(hC r i).mul_const (x i))
    convert integrable_finset_sum univ (fun r _=>(hi r).integrable_mul (hi r)) using 1
    funext ω
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,PiLp.toLp_apply,Pi.mul_apply,←pow_two,sq_abs]
  have hp:=Paper002.positive_moment_ofReal m μ hm _ hX hI (ae_of_all μ (fun _=>sq_nonneg _))
  have hq:=GramCov.conditional_quadratic m μ (fun ω=>(C ω)ᵀ*C ω) hA x
  have he : (fun ω=>‖WithLp.toLp 2 (C ω*ᵥx)‖^2)=(fun ω=>x⬝ᵥ(((C ω)ᵀ*C ω)*ᵥx)):=
    funext (fun ω=>reference_cross_action_square (C ω) x)
  rw [←he] at hq
  filter_upwards [hp,hq] with ω hp hq
  rw [hp,hq]

theorem conditional_cross_quadratic_nonnegative {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {b d : ℕ} (C : Ω→Matrix (Fin b) (Fin d) ℝ)
    (hC : ∀r i,MemLp (fun ω=>C ω r i) 2 μ) :
    ∀ᵐω∂μ,∀x : GramCov.RLS.Vec d,0≤x⬝ᵥ(GramCov.conditionalMatrix m μ
      (fun ω=>(C ω)ᵀ*C ω) ω*ᵥx) := by
  have hA (i j : Fin d) : Integrable (fun ω=>((C ω)ᵀ*C ω) i j) μ:=by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply] using
      integrable_finset_sum univ (fun r _=>(hC r i).integrable_mul (hC r j))
  have hrat (q : Fin d→ℚ) : ∀ᵐω∂μ,0≤(fun i=>(q i:ℝ))⬝ᵥ
      (GramCov.conditionalMatrix m μ (fun ω=>(C ω)ᵀ*C ω) ω*ᵥ(fun i=>(q i:ℝ))) := by
    let x:=fun i=>(q i:ℝ)
    have hq:=GramCov.conditional_quadratic m μ (fun ω=>(C ω)ᵀ*C ω) hA x
    have hp:=condExp_nonneg (m:=m) (ae_of_all μ (fun ω=>show 0≤x⬝ᵥ(((C ω)ᵀ*C ω)*ᵥx) from by
      rw [GramCov.cross_gram_quadratic]
      exact sum_nonneg (fun _ _=>sq_nonneg _)))
    filter_upwards [hq,hp] with ω hq hp
    rwa [hq] at hp
  filter_upwards [ae_all_iff.mpr hrat] with ω hh
  have hb:=GramCov.quadratic_mono_of_rational (0 : GramCov.RLS.Mat d)
    (GramCov.conditionalMatrix m μ (fun ω=>(C ω)ᵀ*C ω) ω)
    (fun q=>by simpa only [Matrix.zero_mulVec,dotProduct_zero] using hh q)
  simpa only [Matrix.zero_mulVec,dotProduct_zero] using hb

theorem conditional_cross_symmetric {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) {b d : ℕ}
    (C : Ω→Matrix (Fin b) (Fin d) ℝ) (ω : Ω) :
    (GramCov.conditionalMatrix m μ (fun ω=>(C ω)ᵀ*C ω) ω).IsSymm := by
  ext i j
  change (μ[(fun ω=>((C ω)ᵀ*C ω) j i)|m]) ω=(μ[(fun ω=>((C ω)ᵀ*C ω) i j)|m]) ω
  congr 2
  funext ω
  simp only [Matrix.mul_apply,Matrix.transpose_apply,mul_comm]

-- A.4's nonnegative conditional matrix version for a finite, possibly nonintegrable reference record.
-- The same matrix has the Loewner inequality simultaneously in all real test directions.
theorem stable_cross_covariance_finite_version {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {b d : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (w : ℕ→Ω→ℝ) (variance : ℝ) (hv0 : 0<variance)
    (hw : ∀j,StronglyMeasurable[fil (j+1)] (w j)) (hL2 : ∀j,MemLp (w j) 2 μ)
    (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|fil j]=ᵐ[μ]fun _=>variance)
    (N : ℕ) (v : Fin N→Ω→GramCov.RLS.Vec d)
    (hv : ∀j i,StronglyMeasurable[fil 0] (fun ω=>v j ω i)) :
    let C:=fun ω=>GramCov.referenceCross (fun j=>GramCov.linearNoiseRun F c w j.val ω) (fun j=>v j ω)
    let G:=fun ω=>GramCov.referenceGram (fun j=>v j ω)
    let SF:=∑'a : ℕ,‖WithLp.toLp 2 ((F^a)*ᵥc)‖
    ∃M : Ω→GramCov.RLS.Mat d,(∀i j,Measurable[fil 0] (fun ω=>M ω i j)) ∧
      (∀ω,(M ω).IsSymm) ∧ (∀x : GramCov.RLS.Vec d,positiveConditionalMoment (fil 0) μ
        (fun ω=>ENNReal.ofReal (‖WithLp.toLp 2 (C ω*ᵥx)‖^2))=ᵐ[μ]
        fun ω=>ENNReal.ofReal (x⬝ᵥ(M ω*ᵥx))) ∧
      (∀ᵐω∂μ,∀x : GramCov.RLS.Vec d,0≤x⬝ᵥ(M ω*ᵥx) ∧ x⬝ᵥ(M ω*ᵥx)≤
        (variance*SF^2)*(x⬝ᵥ(G ω*ᵥx))) := by
  classical
  dsimp only
  let size:=fun ω=>∑j : Fin N,∑i : Fin d,|v j ω i|
  have hsize : Measurable[fil 0] size:=Finset.measurable_sum _ (fun j _=>
    Finset.measurable_sum _ (fun i _=>continuous_abs.measurable.comp (hv j i).measurable))
  let E:=fun k : ℕ=>{ω | size ω≤k}
  have hE (k : ℕ) : MeasurableSet[fil 0] (E k):=by
    letI : MeasurableSpace Ω:=fil 0
    exact measurableSet_le hsize measurable_const
  let vv:=fun (k : ℕ) j ω i=>(E k).indicator (fun ω=>v j ω i) ω
  have hvm (k : ℕ) (j : Fin N) (i : Fin d) : StronglyMeasurable[fil 0] (fun ω=>vv k j ω i):=
    (hv j i).indicator (hE k)
  have hvb (k : ℕ) (j : Fin N) (i : Fin d) : ∃K,∀ω,‖vv k j ω i‖≤K := by
    refine ⟨k,fun ω=>?_⟩
    by_cases hω : ω∈E k
    · simp only [vv,Set.indicator_of_mem hω,Real.norm_eq_abs]
      exact (single_le_sum (f:=fun i : Fin d=>|v j ω i|) (fun _ _=>abs_nonneg _) (mem_univ i)).trans
        ((single_le_sum (f:=fun j : Fin N=>∑i : Fin d,|v j ω i|)
          (fun _ _=>sum_nonneg (fun _ _=>abs_nonneg _)) (mem_univ j)).trans hω)
    · simp only [vv,Set.indicator_of_notMem hω,norm_zero]
      exact Nat.cast_nonneg _
  have hveq (k : ℕ) (ω : Ω) (hω : ω∈E k) : (fun j=>vv k j ω)=(fun j=>v j ω) := by
    funext j i
    exact Set.indicator_of_mem hω _
  let CC:=fun k ω=>GramCov.referenceCross (fun j=>GramCov.linearNoiseRun F c w j.val ω) (fun j=>vv k j ω)
  let MC:=fun k ω=>GramCov.conditionalMatrix (fil 0) μ (fun ω=>(CC k ω)ᵀ*CC k ω) ω
  have hcover (ω : Ω) : ∃k : ℕ,ω∈E k:=by
    obtain ⟨k,hk⟩:=exists_nat_gt (size ω)
    exact ⟨k,hk.le⟩
  let M:=fun ω=>MC (Nat.find (hcover ω)) ω
  have hMm (i j : Fin d) : Measurable[fil 0] (fun ω=>M ω i j) := by
    apply Measurable.find (f:=fun k ω=>MC k ω i j) (p:=fun k ω=>ω∈E k)
    · intro k
      exact stronglyMeasurable_condExp.measurable
    · exact hE
  have hbound (k : ℕ) : ∀ᵐω∂μ,∀x : GramCov.RLS.Vec d,
      x⬝ᵥ(MC k ω*ᵥx)≤(variance*(∑'a : ℕ,‖WithLp.toLp 2 ((F^a)*ᵥc)‖)^2)*
        (x⬝ᵥ(GramCov.referenceGram (fun j=>vv k j ω)*ᵥx)) :=
    stable_cross_loewner_exact_impulse μ fil F c hF w variance hv0 hw hmean hvar N (vv k) (hvm k) (hvb k)
  have hCC2 (k : ℕ) (r : Fin b) (i : Fin d) : MemLp (fun ω=>CC k ω r i) 2 μ:=
    GramCov.reference_cross_entry_memLp (fil 0) μ (fil.le 0) _ (vv k)
      (fun j r=>linear_noise_memLp_two μ F c w hL2 j.val r) (hvm k) (hvb k) r i
  have hpos (k : ℕ) : ∀ᵐω∂μ,∀x : GramCov.RLS.Vec d,0≤x⬝ᵥ(MC k ω*ᵥx):=
    conditional_cross_quadratic_nonnegative (fil 0) μ (CC k) (hCC2 k)
  refine ⟨M,hMm,(fun ω=>conditional_cross_symmetric (fil 0) μ (CC (Nat.find (hcover ω))) ω),?_ ,?_⟩
  · intro x
    let X:=fun (rr : Fin N→Ω→GramCov.RLS.Vec d) ω=>ENNReal.ofReal
      (‖WithLp.toLp 2 ((GramCov.referenceCross (fun j=>GramCov.linearNoiseRun F c w j.val ω)
        (fun j=>rr j ω))*ᵥx)‖^2)
    have hlocal (k : ℕ) : ∀ᵐω∂μ,ω∈E k→positiveConditionalMoment (fil 0) μ (X v) ω=
        ENNReal.ofReal (x⬝ᵥ(MC k ω*ᵥx)) := by
      have hpeq:=positive_moment_known_piece_congr (fil 0) μ (fil.le 0) (E k) (hE k)
        (X v) (X (vv k)) (stable_cross_action_measurable fil F c w hw N v hv x).ennreal_ofReal
        (stable_cross_action_measurable fil F c w hw N (vv k) (hvm k) x).ennreal_ofReal
        (fun ω hω=>by dsimp only [X];rw [hveq k ω hω])
      have hCCm (r : Fin b) (i : Fin d) : Measurable (fun ω=>CC k ω r i):=by
        simpa only [CC,GramCov.referenceCross,Matrix.sum_apply,Matrix.vecMulVec_apply] using
          Finset.measurable_sum univ (fun j _=>
            ((linear_noise_adapted fil F c w hw j.val r).measurable.mono (fil.le j.val) le_rfl).mul
              ((hvm k j i).measurable.mono (fil.le 0) le_rfl))
      have hp:=positive_conditional_cross_quadratic (fil 0) μ (fil.le 0) (CC k) hCCm (hCC2 k) x
      filter_upwards [hpeq,hp] with ω he hp hω
      exact (he hω).trans hp
    filter_upwards [ae_all_iff.mpr hlocal] with ω hh
    exact hh (Nat.find (hcover ω)) (Nat.find_spec (hcover ω))
  · filter_upwards [ae_all_iff.mpr hbound,ae_all_iff.mpr hpos] with ω hh hp x
    have hv':=hveq (Nat.find (hcover ω)) ω (Nat.find_spec (hcover ω))
    refine ⟨hp (Nat.find (hcover ω)) x,?_⟩
    simpa only [M,hv'] using hh (Nat.find (hcover ω)) x

end GramCov.StableEstimates
