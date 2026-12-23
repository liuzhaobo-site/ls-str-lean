import Paper.StableStateMoment
import Paper.MartingaleSource
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

-- main.tex450: centered true noise squares use exactly p=s/2, and the original variance identity.
theorem actual_noise_square_linear_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    (w : ℕ→Ω→ℝ) (hw : ∀j,Measurable[fil (j+1)] (w j))
    (p K variance ε : ℝ) (hp : 1<p) (hp2 : p≤2) (hK : 0≤K) (hε : 0<ε)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|fil j]=ᵐ[μ]fun _=>variance)
    (hhigh : ∀j,positiveConditionalMoment (fil j) μ (fun ω=>ENNReal.ofReal (|w j ω|^(2*p)))≤ᵐ[μ]
      fun _=>ENNReal.ofReal K) :
    ∃C : ℝ,0≤C ∧ ∀R : ℝ,1≤R→
      μ[({ω | ∃n : ℕ,ε*n+R< |∑j∈range n,(w j ω^2-variance)|}).indicator
        (fun _=>(1:ℝ))|fil 0]≤ᵐ[μ]fun _=>C*R^(1-p) := by
  let C:=(K+|variance|^p)*2^p
  let D:=fun j ω=>w j ω^2-variance
  have hm (j : ℕ) : Measurable[fil (j+1)] (D j):=((hw j).pow_const 2).sub_const variance
  have hwp (j : ℕ) : positiveConditionalMoment (fil 0) μ (fun ω=>ENNReal.ofReal (|w j ω|^(2*p)))≤ᵐ[μ]
      fun _=>ENNReal.ofReal K :=
    positive_moment_bound_tower (fil 0) (fil j) μ (fil.mono (Nat.zero_le j)) (fil.le j) _
      (((continuous_abs.measurable.comp ((hw j).mono (fil.le (j+1)) le_rfl)).pow_const _).ennreal_ofReal)
      _ (hhigh j)
  have hb (j : ℕ) : positiveConditionalMoment (fil 0) μ (fun ω=>ENNReal.ofReal (|D j ω|^p))≤ᵐ[μ]
      fun _=>ENNReal.ofReal C:=centered_square_initial_power (fil 0) μ (fil.le 0) (w j)
        ((hw j).mono (fil.le (j+1)) le_rfl) p K variance hp.le hK (hwp j)
  have hI (j : ℕ) : Integrable (D j) μ:=
    (memLp_of_positive_power_bound (fil 0) μ (fil.le 0) _ ((hm j).mono (fil.le (j+1)) le_rfl)
      p C (by linarith) (hb j)).integrable (by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le)
  have hw2 (j : ℕ) : MemLp (w j) 2 μ:=
    (memLp_of_positive_power_bound (fil j) μ (fil.le j) (w j)
      ((hw j).mono (fil.le (j+1)) le_rfl) (2*p) K (by linarith) (hhigh j)).mono_exponent (by
      simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (show (2:ℝ)≤2*p by linarith))
  have hmean (j : ℕ) : μ[D j|fil j]=ᵐ[μ]fun _=>0 := by
    have hi : Integrable (fun ω=>w j ω^2) μ:=by simpa only [pow_two] using (hw2 j).integrable_mul (hw2 j)
    have hh:=condExp_sub hi (integrable_const variance) (fil j)
    filter_upwards [hh,hvar j] with ω hs hv
    simpa only [D,pow_two,Pi.sub_apply,hv,condExp_const (fil.le j),sub_self] using hs
  obtain ⟨Ct,hCt,ht⟩:=GramCov.LinearMartingale.linear_martingale_tail (μ:=μ) p C ε hp hp2 (by dsimp [C];positivity) hε
  exact ⟨Ct,hCt,ht fil D hm hI hmean hb⟩

end GramCov.StableEstimates
