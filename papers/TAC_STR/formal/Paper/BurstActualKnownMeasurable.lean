import Paper.BurstWeakKnown
import Paper.SourceRecordAdapted
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
open scoped ProbabilityTheory ENNReal BigOperators
namespace GramCov.RecordMeasure
open GramCov.SourceWeak Paper002.Moment.BurstWindow

-- latex/main.tex:1041-1051. The actual shifted old record and the whole known reference stay F_N-measurable.
theorem source_actual_known_weak_lags_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q k : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω → ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
    (D Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (cD : ℕ → ℝ) (N t : ℕ) :
    Measurable[F N] (fun ω=>fun i : Fin (k+1)=>initialKnownWeakSignal D cD
      (fun u : ℤ=>(polynomialFilter Bc (actualInputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))-
        polynomialFilter Ac (actualOutputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))) ((N:ℤ)+u))
      (natInnovationSignal (fun j=>r (N+j) ω)) ((t:ℤ)-(i:ℤ))) := by
  apply @measurable_pi_lambda Ω (Fin (k+1)) (fun _=>ℝ) (F N)
  intro i
  apply @initial_known_weak_measurable Ω (F N) D cD
  · intro u hu
    exact source_original_weak_signal_adapted F p q truth s₀ hs r w hr hw Ac Bc hAc N _ (by omega)
  · intro u
    unfold natInnovationSignal
    by_cases hu : 0≤u
    · simp only [if_pos hu]
      exact (hr (N+u.toNat)).mono (F.mono (Nat.zero_le N)) le_rfl
    · simp only [if_neg hu]
      exact measurable_const

end GramCov.RecordMeasure
