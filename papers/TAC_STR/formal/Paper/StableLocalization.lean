import Paper.StableCrossMax
set_option autoImplicit false
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

theorem positive_moment_known_piece_congr {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (E : Set Ω) (hE : MeasurableSet[m] E) (X Y : Ω→ℝ≥0∞)
    (hX : Measurable X) (hY : Measurable Y) (heq : ∀ω∈E,X ω=Y ω) :
    ∀ᵐω∂μ,ω∈E→positiveConditionalMoment m μ X ω=positiveConditionalMoment m μ Y ω := by
  let W : Ω→ℝ≥0∞:=E.indicator (fun _=>1)
  have hW : Measurable[m] W:=measurable_const.indicator hE
  have hid : (fun ω=>W ω*X ω)=(fun ω=>W ω*Y ω) := by
    funext ω
    by_cases hω : ω∈E
    · simp only [W,Set.indicator_of_mem hω,one_mul,heq ω hω]
    · simp only [W,Set.indicator_of_notMem hω,zero_mul]
  have hpX:=positive_moment_pullout m μ hm X W hX hW
  have hpY:=positive_moment_pullout m μ hm Y W hY hW
  rw [hid] at hpX
  filter_upwards [hpX,hpY] with ω hx hy hω
  simpa only [W,Set.indicator_of_mem hω,one_mul] using hx.symm.trans hy

-- main.tex409–418: cap only the finite initially measurable record; no global b-bound remains.
theorem stable_cross_maximal_square_finite_reference {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {b d : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (w : ℕ→Ω→ℝ) (v : ℕ→Ω→GramCov.RLS.Vec d) (variance : ℝ)
    (hv0 : 0≤variance) (hw : ∀j,StronglyMeasurable[fil (j+1)] (w j))
    (hL2 : ∀j,MemLp (w j) 2 μ)
    (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|fil j]=ᵐ[μ]fun _=>variance)
    (hv : ∀j i,StronglyMeasurable[fil 0] (fun ω=>v j ω i)) (N : ℕ) :
    let C:=fun t ω=>∑j∈range t,vecMulVec (GramCov.linearNoiseRun F c w j ω) (v j ω)
    let SF:=∑'a : ℕ,‖WithLp.toLp 2 ((F^a)*ᵥc)‖
    positiveConditionalMoment (fil 0) μ
      (fun ω=>ENNReal.ofReal ((Doob.runMax (fun t ω=>‖matrixEuclidean (C t ω)‖) N ω)^2))≤ᵐ[μ]
      fun ω=>ENNReal.ofReal (4*variance*SF^2*∑j∈range N,∑i,v j ω i^2) := by
  classical
  dsimp only
  let size:=fun ω=>∑j∈range N,∑i,|v j ω i|
  have hsize : Measurable[fil 0] size := Finset.measurable_sum _ (fun j _=>
    Finset.measurable_sum _ (fun i _=>continuous_abs.measurable.comp (hv j i).measurable))
  let X:=fun (vv : ℕ→Ω→GramCov.RLS.Vec d) ω=>ENNReal.ofReal
    ((Doob.runMax (fun t ω=>‖matrixEuclidean
      (∑j∈range t,vecMulVec (GramCov.linearNoiseRun F c w j ω) (vv j ω))‖) N ω)^2)
  have hXm (vv : ℕ→Ω→GramCov.RLS.Vec d)
      (hvvm : ∀j i,Measurable (fun ω=>vv j ω i)) : Measurable (X vv) := by
    apply Measurable.ennreal_ofReal
    apply Measurable.pow_const
    apply Finset.measurable_range_sup''
    intro t ht
    apply Measurable.norm
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    apply measurable_pi_lambda
    intro ij
    simpa only [matrixEuclidean,Matrix.sum_apply,Matrix.vecMulVec_apply] using
      Finset.measurable_sum (range t) (fun j _=>
        (GramCov.initial_reference_response_measurable mΩ F c w (fun n=>(hw n).mono (fil.le (n+1))) j ij.1).measurable.mul (hvvm j ij.2))
  have hlocal (k : ℕ) : ∀ᵐω∂μ,size ω≤k→
      positiveConditionalMoment (fil 0) μ (X v) ω≤
        ENNReal.ofReal (4*variance*(∑'a : ℕ,‖WithLp.toLp 2 ((F^a)*ᵥc)‖)^2*
          ∑j∈range N,∑i,v j ω i^2) := by
    let E : Set Ω:={ω|size ω≤k}
    have hE : MeasurableSet[fil 0] E := by
      letI : MeasurableSpace Ω:=fil 0
      exact measurableSet_le hsize measurable_const
    let vv:=fun j ω i=>if j<N then E.indicator (fun ω=>v j ω i) ω else 0
    have hvm (j : ℕ) (i : Fin d) : StronglyMeasurable[fil 0] (fun ω=>vv j ω i) := by
      dsimp only [vv]
      split_ifs
      · exact (hv j i).indicator hE
      · exact stronglyMeasurable_const
    have hbefore (j : ℕ) (hj : j<N) (ω : Ω) (hω : ω∈E) (i : Fin d) : vv j ω i=v j ω i := by
      simp only [vv,if_pos hj,Set.indicator_of_mem hω]
    have hbound (j : ℕ) (i : Fin d) : ∃K,∀ω,‖vv j ω i‖≤K := by
      refine ⟨k,fun ω=>?_⟩
      by_cases hj : j<N
      · by_cases hω : ω∈E
        · rw [hbefore j hj ω hω i,Real.norm_eq_abs]
          have hi : |v j ω i|≤∑i,|v j ω i|:=single_le_sum (f:=fun ii : Fin d=>|v j ω ii|) (fun _ _=>abs_nonneg _) (mem_univ i)
          have hj' : (∑i,|v j ω i|)≤size ω:=single_le_sum (f:=fun jj=>∑i : Fin d,|v jj ω i|)
            (fun _ _=>sum_nonneg (fun _ _=>abs_nonneg _)) (mem_range.mpr hj)
          exact hi.trans (hj'.trans hω)
        · simp only [vv,if_pos hj,Set.indicator_of_notMem hω,norm_zero]
          exact Nat.cast_nonneg k
      · simp only [vv,if_neg hj,norm_zero]
        exact Nat.cast_nonneg k
    have hXeq (ω : Ω) (hω : ω∈E) : X v ω=X vv ω := by
      apply congrArg ENNReal.ofReal
      apply congrArg (fun x : ℝ=>x^2)
      apply Finset.sup'_congr _ rfl
      intro t ht
      apply congrArg norm
      apply congrArg matrixEuclidean
      apply sum_congr rfl
      intro j hj
      have htN:=mem_range.mp ht
      have hjt:=mem_range.mp hj
      ext r i
      rw [Matrix.vecMulVec_apply,Matrix.vecMulVec_apply,hbefore j (by omega) ω hω i]
    have heq:=positive_moment_known_piece_congr (fil 0) μ (fil.le 0) E hE
      (X v) (X vv) (hXm v (fun j i=>(hv j i).measurable.mono (fil.le 0) le_rfl))
      (hXm vv (fun j i=>(hvm j i).measurable.mono (fil.le 0) le_rfl)) hXeq
    have hb:=stable_cross_maximal_square μ fil F c hF w vv variance hv0 hw hL2 hmean hvar hvm hbound N
    filter_upwards [heq,hb] with ω heq hb hω
    rw [heq hω]
    convert hb using 1
    congr 2
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro i hi
    rw [hbefore j (mem_range.mp hj) ω hω i]
  have hall : ∀ᵐω∂μ,∀k : ℕ,size ω≤k→_ := ae_all_iff.mpr hlocal
  filter_upwards [hall] with ω hh
  obtain ⟨k,hk⟩:=exists_nat_gt (size ω)
  exact hh k hk.le

end GramCov.StableEstimates
