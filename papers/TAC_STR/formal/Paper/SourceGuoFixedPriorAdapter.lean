import LegacyPaper002.GuoGlobal
import LegacyPaper002.FirGuoApplication
import LegacyPaper002.NoiseReplacement
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Real Matrix MeasureTheory ProbabilityTheory Filter Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.GlobalActual
open Paper002.Moment.GuoGlobal Paper002.Moment.FirStoppedScore
universe u

-- Both interfaces are the same accepted original normalized-prior Guo conclusion.
theorem guo_fixed_prior_of_original (guo : GuoRegularizedLSBounds.{u}) : GuoRegularizedFixedPrior.{u} := by
  intro d Ω mΩ μ hprob F φ w truth s Ks σ₂ hd hs hσ₂ hφ hw hw1 hw2 hws hmean hvar hhigh
  have hwg (n : ℕ) : Measurable (w n):=(hw n).mono (F.le (n+1)) le_rfl
  have hvarp (n : ℕ) : positiveConditionalMoment (F n) μ (fun ω=>ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _=>ENNReal.ofReal ((Real.sqrt σ₂)^2):=by
    have hh:=positive_moment_ofReal (F n) μ (F.le n) (fun ω=>w n ω^2)
      ((hwg n).pow_const 2) (hw2 n) (ae_of_all μ (fun _=>sq_nonneg _))
    filter_upwards [hh,hvar n] with ω hh hv
    rw [hh,hv,Real.sq_sqrt hσ₂.le]
  have hhighp (n : ℕ) : positiveConditionalMoment (F n) μ (fun ω=>ENNReal.ofReal (|w n ω|^s))≤ᵐ[μ]
      fun _=>ENNReal.ofReal (max 0 Ks):=by
    have hh:=positive_moment_ofReal (F n) μ (F.le n) (fun ω=>|w n ω|^s)
      ((continuous_abs.measurable.comp (hwg n)).pow_const s) (hws n) (ae_of_all μ (fun _=>Real.rpow_nonneg (abs_nonneg _) _))
    filter_upwards [hh,hhigh n] with ω hh hhK
    rw [hh]
    exact ENNReal.ofReal_le_ofReal (hhK.trans (le_max_right _ _))
  have hhighall : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀n,
      positiveConditionalMoment (F n) μ (fun x=>ENNReal.ofReal (|w n x|^s)) ω≤ENNReal.ofReal K:=by
    filter_upwards [ae_all_iff.mpr hhighp] with ω hh
    exact ⟨max 0 Ks,le_max_left _ _,hh⟩
  exact guo d Ω μ F φ w truth (Real.sqrt σ₂) s hd
    (by simpa only [Real.sq_sqrt hσ₂.le] using hσ₂) hs hφ hw hmean hvarp hhighall

end GramCov.GlobalActual
