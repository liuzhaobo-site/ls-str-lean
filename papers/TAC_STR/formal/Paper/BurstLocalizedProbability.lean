import Paper.BurstConditionalCoupling
import Paper.BurstLocalizedNoise
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory ENNReal BigOperators
namespace Paper002.Moment.BurstWindow
open FirStoppedScore GuoGlobal
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- latex/main.tex:1004-1011. The original random envelope is localized, the continued noise is used only as a proof device, and the probability bound is transferred back to original noise.
theorem localized_future_noise_lag_probability (d : ℕ) (hd : 0<d)
    (σ s ε η : ℝ) (m : ℕ) (hσ : 0<σ^2) (hs : 2<s) (hs4 : s≤4) (hε : 0<ε) (hη : 0<η) :
    ∃ R : ℝ,0<R ∧ ∀ (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ),
      (∀ n,Measurable[F (n+1)] (w n)) →
      (∀ n,μ[(fun ω=>w n ω^2)|F n]=ᵐ[μ]fun _=>σ^2) →
      (∀ n,μ[w n|F n]=ᵐ[μ]fun _=>0) →
      ∀ N : ℕ,MeasurableSet (futureNoiseLagGood w N d (σ^2) ε R) ∧
        (fun ω=>1-η-(μ[(momentLocalization μ F w s m)ᶜ.indicator (fun _=>(1:ℝ))|F N]) ω)≤ᵐ[μ]
          μ[(futureNoiseLagGood w N d (σ^2) ε R).indicator (fun _=>(1:ℝ))|F N] := by
  letI : IsProbabilityMeasure (signPathMeasure σ):=sign_path_probability σ
  let ρ:=μ.prod (signPathMeasure σ)
  let K:=max (m:ℝ) (|σ|^s)
  have hK : 0≤K := (Nat.cast_nonneg (α:=ℝ) m).trans (le_max_left _ _)
  obtain ⟨R,hR,hgood⟩:=uniform_future_noise_lag_event (μ:=ρ) d hd (σ^2) s K ε η hσ hs hs4 hK hε hη
  refine ⟨R,hR,?_⟩
  intro F w hw hvar hmean N
  have hwm (n : ℕ) : Measurable (w n):=(hw n).mono (F.le (n+1)) le_rfl
  have hI₂:=GramCov.NoiseSquare.square_integrable_of_positive_conditional_variance F w (σ^2) hσ hvar
  have hI (n : ℕ) : Integrable (w n) μ :=
    ((memLp_two_iff_integrable_sq (hwm n).aestronglyMeasurable).mpr (hI₂ n)).integrable (by norm_num)
  have hrep:=continued_noise_moments μ F w hwm hI hI₂ σ s hmean hvar N (ENNReal.ofReal (m:ℝ))
  let H:=productFiltration F signFiltration
  let Hf:=shiftedFiltration H N
  let wf:=fun j=>continuedNoise μ F w s N (ENNReal.ofReal (m:ℝ)) (N+j)
  have hwf (n : ℕ) : Measurable[Hf (n+1)] (wf n):=by
    simpa only [Hf,H,wf,shiftedFiltration,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      continued_noise_adapted μ F w hw s N (ENNReal.ofReal (m:ℝ)) (N+n)
  have hvf (n : ℕ) : ρ[(fun z=>wf n z^2)|Hf n]=ᵐ[ρ]fun _=>σ^2 := by
    simpa only [Hf,H,wf,shiftedFiltration,Nat.add_comm] using hrep.2.1 (N+n)
  have hmf (n : ℕ) : ρ[wf n|Hf n]=ᵐ[ρ]fun _=>0 := by
    simpa only [Hf,H,wf,shiftedFiltration,Nat.add_comm] using hrep.1 (N+n)
  have hhf (n : ℕ) : positiveConditionalMoment (Hf n) ρ (fun z=>ENNReal.ofReal (|wf n z|^s))≤ᵐ[ρ]
      fun _=>ENNReal.ofReal K := by
    simpa only [Hf,H,wf,shiftedFiltration,Nat.add_comm,K,ENNReal.ofReal_max] using
      hrep.2.2 (N+n) (Nat.le_add_right N n)
  obtain ⟨E,hE,hEP,hEB⟩:=hgood Hf wf hwf hvf hmf hhf
  have hG : MeasurableSet (futureNoiseLagGood w N d (σ^2) ε R):=
    future_noise_lag_good_measurable w hwm N d (σ^2) ε R
  refine ⟨hG,?_⟩
  have hD : MeasurableSet (momentLocalization μ F w s m):=
    (iSup_le (fun j=>F.le j)) _ (moment_localization_measurable μ F w s m)
  apply coupled_conditional_success_lower μ (signPathMeasure σ) F signFiltration N
    (momentLocalization μ F w s m) (futureNoiseLagGood w N d (σ^2) ε R) E hD hG hE η
  · simpa only [Hf,H,shiftedFiltration,productFiltration,Nat.zero_add] using hEP
  · intro z hz hmem
    have hpath:=continued_noise_equal_on_localization μ F w s N m z.1 hz z.2
    have heq (j : ℕ) : wf j z=w (N+j) z.1:=congrFun hpath (N+j)
    have hb:=hEB z hmem
    simpa only [futureNoiseLagGood,Set.mem_setOf_eq,heq,Nat.add_assoc] using hb

end Paper002.Moment.BurstWindow
