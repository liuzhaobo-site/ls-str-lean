import Paper.ConditionalTrace
import LegacyPaper002.SpectralSum
import LegacyPaper002.RestartMoment
import Paper.SourceFirCooling
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Real Matrix MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open scoped BigOperators ENNReal ProbabilityTheory
namespace GramCov.FirCooling

theorem initial_horizon_noise_square_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (w : ℕ→Ω→ℝ) (hw : ∀j,Measurable[F (j+1)] (w j)) (κ : ℝ) (hκ : 0<κ)
    (hvar : ∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>κ)
    (T : Ω→ℕ) (hT : Measurable[F 0] T) :
    positiveConditionalMoment (F 0) μ
      (fun ω=>∑j∈Finset.range (T ω),ENNReal.ofReal ((w j ω)^2))≤ᵐ[μ]
      fun ω=>ENNReal.ofReal (κ*(T ω:ℝ)) := by
  classical
  have hwLp:=GramCov.innovation_memLp_of_positive_variance μ F w κ hκ
    (fun j=>(hw j).stronglyMeasurable) (by simpa only [sq] using hvar)
  have hX (j : ℕ) : Measurable (fun ω=>ENNReal.ofReal ((w j ω)^2)):=
    ((hw j).mono (F.le (j+1)) le_rfl).pow_const 2 |>.ennreal_ofReal
  have hcap (j : ℕ) : positiveConditionalMoment (F 0) μ
      (fun ω=>ENNReal.ofReal ((w j ω)^2))≤ᵐ[μ]fun _=>ENNReal.ofReal κ:=by
    have he:=positive_moment_ofReal (F j) μ (F.le j) (fun ω=>(w j ω)^2)
      (((hw j).mono (F.le (j+1)) le_rfl).pow_const 2) (hwLp j).integrable_sq
      (ae_of_all μ (fun ω=>sq_nonneg _))
    apply positive_moment_bound_tower (F 0) (F j) μ (F.mono (Nat.zero_le j)) (F.le j) _ (hX j) _
    filter_upwards [he,hvar j] with ω he hv
    exact (he.trans (congrArg ENNReal.ofReal hv)).le
  let W:=fun j ω=>if j<T ω then (1:ℝ≥0∞) else 0
  let X:=fun j ω=>W j ω*ENNReal.ofReal ((w j ω)^2)
  have hW (j : ℕ) : Measurable[F 0] (W j):=measurable_const.ite (measurableSet_lt measurable_const hT) measurable_const
  have hXm (j : ℕ) : Measurable (X j):=((hW j).mono (F.le 0) le_rfl).mul (hX j)
  have hpull (j : ℕ):=positive_moment_pullout (F 0) μ (F.le 0) _ (W j) (hX j) (hW j)
  have hs:=positive_moment_tsum (F 0) μ (F.le 0) X hXm
  have hsum (ω : Ω) : (∑'j,X j ω)=∑j∈Finset.range (T ω),ENNReal.ofReal ((w j ω)^2):=by
    rw [tsum_eq_sum (s:=Finset.range (T ω))]
    · exact Finset.sum_congr rfl (fun j hj=>by simp only [X,W,Finset.mem_range.mp hj,if_true,one_mul])
    · intro j hj
      simp only [X,W,Finset.mem_range,not_lt] at hj ⊢
      simp only [if_neg (not_lt.mpr hj),zero_mul]
  have hbudget (ω : Ω) : (∑'j,W j ω*ENNReal.ofReal κ)=ENNReal.ofReal (κ*(T ω:ℝ)):=by
    rw [tsum_eq_sum (s:=Finset.range (T ω))]
    · calc
        (∑j∈Finset.range (T ω),W j ω*ENNReal.ofReal κ)=∑j∈Finset.range (T ω),ENNReal.ofReal κ:=by
          exact Finset.sum_congr rfl (fun j hj=>by simp only [W,Finset.mem_range.mp hj,if_true,one_mul])
        _=ENNReal.ofReal (κ*(T ω:ℝ)):=by
          simp [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul,hκ.le,mul_comm]
    · intro j hj
      simp only [W,if_neg (by simpa only [Finset.mem_range] using hj),zero_mul]
  simp_rw [hsum] at hs
  filter_upwards [hs,ae_all_iff.mpr hpull,ae_all_iff.mpr hcap] with ω hs hp hc
  rw [hs]
  calc
    (∑'j,positiveConditionalMoment (F 0) μ (X j) ω)≤∑'j,W j ω*ENNReal.ofReal κ:=by
      apply ENNReal.tsum_le_tsum
      intro j
      rw [hp j]
      exact mul_le_mul_left' (hc j) _
    _=ENNReal.ofReal (κ*(T ω:ℝ)):=hbudget ω
end GramCov.FirCooling
