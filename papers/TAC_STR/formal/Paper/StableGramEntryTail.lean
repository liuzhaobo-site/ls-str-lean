import Paper.StableGramMoment
import Paper.MartingaleSource
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

theorem actual_gram_difference_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (fil : Filtration ℕ mΩ) {b : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (w : ℕ→Ω→ℝ) (hw : ∀j,Measurable[fil (j+1)] (w j)) (v : ℝ)
    (j : ℕ) (r s : Fin b) : Measurable[fil (j+1)] (fun ω=>actualGramDifference F c w v j ω r s) := by
  have hz (i : Fin b) : Measurable[fil (j+1)] (fun ω=>GramCov.linearNoiseRun F c w j ω i) :=
    ((linear_noise_adapted fil F c w (fun j=>(hw j).stronglyMeasurable) j i).measurable).mono
      (fil.mono (Nat.le_succ j)) le_rfl
  have hu (i : Fin b) : Measurable[fil (j+1)] (fun ω=>(F*ᵥGramCov.linearNoiseRun F c w j ω) i) := by
    simpa only [Matrix.mulVec,dotProduct] using
      Finset.measurable_sum Finset.univ (fun k _=>(hz k).const_mul (F i k))
  simp_rw [actual_gram_difference_expansion]
  exact ((hw j).mul (((hu s).const_mul _).add ((hu r).const_mul _))).add
    ((((hw j).mul (hw j)).sub_const v).mul_const _)

-- main.tex449: the actual matrix martingale entries obey A.1 with p=s/2; no fourth moment is introduced.
theorem actual_gram_entry_linear_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {b : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (w : ℕ→Ω→ℝ) (hw : ∀j,Measurable[fil (j+1)] (w j))
    (p K variance ε : ℝ) (hp : 1<p) (hp2 : p≤2) (hK : 0≤K) (hε : 0<ε)
    (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|fil j]=ᵐ[μ]fun _=>variance)
    (hhigh : ∀j,positiveConditionalMoment (fil j) μ (fun ω=>ENNReal.ofReal (|w j ω|^(2*p)))≤ᵐ[μ]
      fun _=>ENNReal.ofReal K) :
    ∃C : ℝ,0≤C ∧ ∀(r s : Fin b) (R : ℝ),1≤R→
      μ[({ω | ∃n : ℕ,ε*n+R< |∑j∈range n,actualGramDifference F c w variance j ω r s|}).indicator
        (fun _=>(1:ℝ))|fil 0]≤ᵐ[μ]fun _=>C*R^(1-p) := by
  obtain ⟨C,hC,hbound⟩:=actual_gram_difference_initial_moment μ fil F c hF w hw p K variance hp.le hK hhigh
  obtain ⟨Ct,hCt,ht⟩:=GramCov.LinearMartingale.linear_martingale_tail (μ:=μ) p C ε hp hp2 hC hε
  have hwL2 (j : ℕ) : MemLp (w j) 2 μ :=
    (memLp_of_positive_power_bound (fil j) μ (fil.le j) (w j)
      ((hw j).mono (fil.le (j+1)) le_rfl) (2*p) K (by linarith) (hhigh j)).mono_exponent (by
      simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (show (2:ℝ)≤2*p by linarith))
  refine ⟨Ct,hCt,?_⟩
  intro r s R hR
  have hm (j : ℕ) := actual_gram_difference_adapted fil F c w hw variance j r s
  have hi (j : ℕ) : Integrable (fun ω=>actualGramDifference F c w variance j ω r s) μ :=
    (memLp_of_positive_power_bound (fil 0) μ (fil.le 0) _ ((hm j).mono (fil.le (j+1)) le_rfl)
      p C (by linarith) (hbound j r s)).integrable (by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le)
  exact ht fil _ hm hi
    (fun j=>actual_gram_difference_mean_zero μ fil F c w variance
      (fun j=>(hw j).stronglyMeasurable) hwL2 hmean hvar j r s)
    (fun j=>hbound j r s) R hR

end GramCov.StableEstimates
