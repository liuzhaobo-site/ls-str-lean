import Paper.StableLoewner
import Paper.StableLocalization
import Paper.StableGramDifferences
import Paper.StableFiniteTails
import LegacyPaper002.NoiseReplacement
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

theorem reference_cross_action_square {b d : ℕ} (C : Matrix (Fin b) (Fin d) ℝ)
    (x : GramCov.RLS.Vec d) :
    ‖WithLp.toLp 2 (C*ᵥx)‖^2=x⬝ᵥ((Cᵀ*C)*ᵥx) := by
  rw [GramCov.cross_gram_quadratic,←Paper002.coordinate_square_euclidean]
  rfl

theorem stable_cross_action_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (fil : Filtration ℕ mΩ) {b d : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (w : ℕ→Ω→ℝ) (hw : ∀j,StronglyMeasurable[fil (j+1)] (w j))
    (N : ℕ) (v : Fin N→Ω→GramCov.RLS.Vec d)
    (hv : ∀j i,StronglyMeasurable[fil 0] (fun ω=>v j ω i)) (x : GramCov.RLS.Vec d) :
    Measurable (fun ω=>‖WithLp.toLp 2 ((GramCov.referenceCross
      (fun j=>GramCov.linearNoiseRun F c w j.val ω) (fun j=>v j ω))*ᵥx)‖^2) := by
  apply Measurable.pow_const
  apply euclidean_norm_measurable
  apply measurable_pi_lambda
  intro r
  simp only [Matrix.mulVec,dotProduct,GramCov.referenceCross,Matrix.sum_apply,Matrix.vecMulVec_apply]
  exact Finset.measurable_sum _ (fun i _=>(Finset.measurable_sum _ (fun j _=>
    ((linear_noise_adapted fil F c w hw j.val r).measurable.mono (fil.le j.val) le_rfl).mul
      ((hv j i).measurable.mono (fil.le 0) le_rfl))).mul_const _)

-- Bounded cap intermediate; the next theorem removes this cap without assuming reference L2.
theorem stable_cross_positive_covariance_bounded {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {b d : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (w : ℕ→Ω→ℝ) (variance : ℝ) (hv0 : 0<variance)
    (hw : ∀j,StronglyMeasurable[fil (j+1)] (w j)) (hL2 : ∀j,MemLp (w j) 2 μ)
    (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|fil j]=ᵐ[μ]fun _=>variance)
    (N : ℕ) (v : Fin N→Ω→GramCov.RLS.Vec d)
    (hv : ∀j i,StronglyMeasurable[fil 0] (fun ω=>v j ω i))
    (hvb : ∀j i,∃K,∀ω,‖v j ω i‖≤K) (x : GramCov.RLS.Vec d) :
    let C:=fun ω=>GramCov.referenceCross (fun j=>GramCov.linearNoiseRun F c w j.val ω) (fun j=>v j ω)
    let G:=fun ω=>GramCov.referenceGram (fun j=>v j ω)
    let SF:=∑'a : ℕ,‖WithLp.toLp 2 ((F^a)*ᵥc)‖
    positiveConditionalMoment (fil 0) μ
      (fun ω=>ENNReal.ofReal (‖WithLp.toLp 2 (C ω*ᵥx)‖^2))≤ᵐ[μ]
      fun ω=>ENNReal.ofReal ((variance*SF^2)*(x⬝ᵥ(G ω*ᵥx))) := by
  classical
  dsimp only
  let C:=fun ω=>GramCov.referenceCross (fun j=>GramCov.linearNoiseRun F c w j.val ω) (fun j=>v j ω)
  have hC (r : Fin b) (i : Fin d) : MemLp (fun ω=>C ω r i) 2 μ:=
    GramCov.reference_cross_entry_memLp (fil 0) μ (fil.le 0) _ v
      (fun j r=>linear_noise_memLp_two μ F c w hL2 j.val r) hv hvb r i
  have hA (i j : Fin d) : Integrable (fun ω=>((C ω)ᵀ*C ω) i j) μ := by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply] using
      integrable_finset_sum univ (fun r _=>(hC r i).integrable_mul (hC r j))
  have hI : Integrable (fun ω=>‖WithLp.toLp 2 (C ω*ᵥx)‖^2) μ := by
    have hi (r : Fin b) : MemLp (fun ω=>(C ω*ᵥx) r) 2 μ:=by
      simpa only [Matrix.mulVec,dotProduct] using memLp_finset_sum univ (fun i _=>(hC r i).mul_const (x i))
    convert integrable_finset_sum univ (fun r _=>(hi r).integrable_mul (hi r)) using 1
    funext ω
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,PiLp.toLp_apply,Pi.mul_apply,←pow_two,sq_abs]
  have hp:=Paper002.positive_moment_ofReal (fil 0) μ (fil.le 0) _
    (stable_cross_action_measurable fil F c w hw N v hv x) hI (ae_of_all μ (fun _=>sq_nonneg _))
  have hq:=GramCov.conditional_quadratic (fil 0) μ (fun ω=>(C ω)ᵀ*C ω) hA x
  have he : (fun ω=>‖WithLp.toLp 2 (C ω*ᵥx)‖^2)=(fun ω=>x⬝ᵥ(((C ω)ᵀ*C ω)*ᵥx)) :=
    funext (fun ω=>reference_cross_action_square (C ω) x)
  rw [←he] at hq
  have hb:=stable_cross_loewner_exact_impulse μ fil F c hF w variance hv0 hw hmean hvar N v hv hvb
  filter_upwards [hp,hq,hb] with ω hp hq hb
  rw [hp,hq]
  exact ENNReal.ofReal_le_ofReal (hb x)

-- A.4 first line, for arbitrary finite F0-measurable references: generalized nonnegative conditional expectation.
theorem stable_cross_positive_covariance_finite_reference {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {b d : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (w : ℕ→Ω→ℝ) (variance : ℝ) (hv0 : 0<variance)
    (hw : ∀j,StronglyMeasurable[fil (j+1)] (w j)) (hL2 : ∀j,MemLp (w j) 2 μ)
    (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|fil j]=ᵐ[μ]fun _=>variance)
    (N : ℕ) (v : Fin N→Ω→GramCov.RLS.Vec d)
    (hv : ∀j i,StronglyMeasurable[fil 0] (fun ω=>v j ω i)) (x : GramCov.RLS.Vec d) :
    let C:=fun ω=>GramCov.referenceCross (fun j=>GramCov.linearNoiseRun F c w j.val ω) (fun j=>v j ω)
    let G:=fun ω=>GramCov.referenceGram (fun j=>v j ω)
    let SF:=∑'a : ℕ,‖WithLp.toLp 2 ((F^a)*ᵥc)‖
    positiveConditionalMoment (fil 0) μ
      (fun ω=>ENNReal.ofReal (‖WithLp.toLp 2 (C ω*ᵥx)‖^2))≤ᵐ[μ]
      fun ω=>ENNReal.ofReal ((variance*SF^2)*(x⬝ᵥ(G ω*ᵥx))) := by
  classical
  dsimp only
  let size:=fun ω=>∑j : Fin N,∑i : Fin d,|v j ω i|
  have hsize : Measurable[fil 0] size:=Finset.measurable_sum _ (fun j _=>
    Finset.measurable_sum _ (fun i _=>continuous_abs.measurable.comp (hv j i).measurable))
  let X:=fun (vv : Fin N→Ω→GramCov.RLS.Vec d) ω=>ENNReal.ofReal
    (‖WithLp.toLp 2 ((GramCov.referenceCross (fun j=>GramCov.linearNoiseRun F c w j.val ω)
      (fun j=>vv j ω))*ᵥx)‖^2)
  have hlocal (k : ℕ) : ∀ᵐω∂μ,size ω≤k→positiveConditionalMoment (fil 0) μ (X v) ω≤
      ENNReal.ofReal ((variance*(∑'a : ℕ,‖WithLp.toLp 2 ((F^a)*ᵥc)‖)^2)*
        (x⬝ᵥ(GramCov.referenceGram (fun j=>v j ω)*ᵥx))) := by
    let E : Set Ω:={ω | size ω≤k}
    have hE : MeasurableSet[fil 0] E:=by
      letI : MeasurableSpace Ω:=fil 0
      exact measurableSet_le hsize measurable_const
    let vv:=fun j ω i=>E.indicator (fun ω=>v j ω i) ω
    have hvm (j : Fin N) (i : Fin d) : StronglyMeasurable[fil 0] (fun ω=>vv j ω i):=
      (hv j i).indicator hE
    have hvb (j : Fin N) (i : Fin d) : ∃K,∀ω,‖vv j ω i‖≤K := by
      refine ⟨k,fun ω=>?_⟩
      by_cases hω : ω∈E
      · simp only [vv,Set.indicator_of_mem hω,Real.norm_eq_abs]
        exact (single_le_sum (f:=fun i : Fin d=>|v j ω i|) (fun _ _=>abs_nonneg _) (mem_univ i)).trans
          ((single_le_sum (f:=fun j : Fin N=>∑i : Fin d,|v j ω i|)
            (fun _ _=>sum_nonneg (fun _ _=>abs_nonneg _)) (mem_univ j)).trans hω)
      · simp only [vv,Set.indicator_of_notMem hω,norm_zero]
        exact Nat.cast_nonneg _
    have hveq (ω : Ω) (hω : ω∈E) : (fun j=>vv j ω)=(fun j=>v j ω) := by
      funext j i
      exact Set.indicator_of_mem hω _
    have hpeq:=positive_moment_known_piece_congr (fil 0) μ (fil.le 0) E hE
      (X v) (X vv) (stable_cross_action_measurable fil F c w hw N v hv x).ennreal_ofReal
      (stable_cross_action_measurable fil F c w hw N vv hvm x).ennreal_ofReal
      (fun ω hω=>by dsimp only [X];rw [hveq ω hω])
    have hb:=stable_cross_positive_covariance_bounded μ fil F c hF w variance hv0 hw hL2 hmean hvar N vv hvm hvb x
    filter_upwards [hpeq,hb] with ω he hb hω
    rw [he hω]
    simpa only [hveq ω hω] using hb
  filter_upwards [ae_all_iff.mpr hlocal] with ω hω
  obtain ⟨k,hk⟩:=exists_nat_gt (size ω)
  exact hω k hk.le

end GramCov.StableEstimates
