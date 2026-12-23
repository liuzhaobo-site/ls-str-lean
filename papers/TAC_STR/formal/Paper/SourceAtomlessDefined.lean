import Paper.AtomlessConditionalLaw
import Paper.SourceGainAffine
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Real Matrix MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
open scoped ProbabilityTheory
namespace GramCov.Defined

theorem source_atomless_gain_defined {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (p q : ℕ)
    (truth : Vec (p+(q+1))) (s₀ : Ω→Paper002.ClosedState p q) (hsm : Measurable[F 0] s₀)
    (hg0 : ∀ᵐω∂μ,Paper002.closedGain p q (s₀ ω)≠0)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
    (hatom : ∀j,∀ᵐω∂μ,NoAtoms (@sourceConditionalLaw Ω mΩ μ inferInstance (F j) (w j) ω)) :
    ∀ᵐω∂μ,∀n : ℕ,Paper002.closedGain p q
      (Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n)≠0 := by
  have hn (n : ℕ) : ∀ᵐω∂μ,Paper002.closedGain p q
      (Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n)≠0:=by
    induction n with
    | zero=>simpa only [Paper002.closedRun] using hg0
    | succ n ih=>
      let state:=fun ω=>Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
      have hs : Measurable[F n] state:=GramCov.LocalEnergy.source_closed_run_adapted F p q truth s₀ hsm r w hr hw n
      have hrn : Measurable[F n] (r n):=(hr n).mono (F.mono (Nat.zero_le n)) le_rfl
      have hcoeff:=@source_gain_affine_measurable Ω (F n) p q truth state (r n) hs hrn
      have hstep:=@atomless_affine_preserves_nonzero Ω mΩ μ inferInstance (F n) (F.le n)
        (w n) (fun ω=>sourceGainOffset p q truth (state ω) (r n ω))
        (fun ω=>sourceGainSlope p q (state ω) (r n ω))
        (fun ω=>Paper002.closedGain p q (state ω)) ((hw n).mono (F.le (n+1)) le_rfl)
        hcoeff.1 hcoeff.2 (hatom n) ih
        (fun ω hz=>source_gain_zero_slope_unchanged p q truth (state ω) (r n ω) hz)
      simpa only [Paper002.closedRun,source_gain_next_affine] using hstep
  exact ae_all_iff.mpr hn
end GramCov.Defined
