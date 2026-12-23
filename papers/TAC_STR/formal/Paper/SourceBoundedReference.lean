import Paper.SourceCountableLocalization
import Paper.BurstLocalizedNoise
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Paper002
open scoped ProbabilityTheory ENNReal
namespace GramCov.GlobalActual

noncomputable def boundedReference {Ω : Type*} (Y : ℝ) (r : Ω→ℝ) : Ω→ℝ:=fun ω=>max (-Y) (min (r ω) Y)

theorem bounded_reference_measurable {Ω : Type*} [MeasurableSpace Ω] (Y : ℝ) (r : Ω→ℝ) (hr : Measurable r) :
    Measurable (boundedReference Y r):= by
  exact measurable_const.max (hr.min measurable_const)

theorem bounded_reference_bound {Ω : Type*} (Y : ℝ) (hY : 0≤Y) (r : Ω→ℝ) (ω : Ω) :
    |boundedReference Y r ω|≤Y := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by linarith only [hY]) (min_le_right _ _)⟩

theorem bounded_reference_agrees {Ω : Type*} (Y : ℝ) (r : Ω→ℝ) (ω : Ω) (hr : |r ω|≤Y) :
    boundedReference Y r ω=r ω := by
  have hh:=abs_le.mp hr
  simp only [boundedReference,min_eq_left hh.2,max_eq_right hh.1]

theorem actual_bounded_continued_run_agrees {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (r w : ℕ→Ω→ℝ)
    (s : ℝ) (M a b p q : ℕ) (truth : Paper002.Vec (p+(q+1))) (s_init : Paper002.ClosedState p q)
    (ω : Ω) (hω : ω∈jointLocalization μ F r w s (a,b)) (ξ : ℕ→ℝ) (N : ℕ) :
    Paper002.closedRun p q truth s_init (fun j=>boundedReference (a:ℝ) (r j) ω)
      (fun j=>continuedNoise μ F w s M (ENNReal.ofReal (b:ℝ)) j (ω,ξ)) N=
    Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) N := by
  have hr : (fun j=>boundedReference (a:ℝ) (r j) ω)=(fun j=>r j ω):=
    funext (fun j=>bounded_reference_agrees (a:ℝ) (r j) ω (hω.1 j))
  have hw:=Paper002.Moment.BurstWindow.continued_noise_equal_on_localization μ F w s M b ω hω.2 ξ
  rw [hr,hw]

end GramCov.GlobalActual
