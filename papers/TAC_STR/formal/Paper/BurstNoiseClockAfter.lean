import Paper.BurstNoiseClock
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ProbabilityTheory ENNReal BigOperators Topology
namespace GramCov.LocalEnergy
-- latex/main.tex:1034-1038. No cap is assumed on any original pre-restart noise.
theorem source_future_noise_clock_event_after (s γ K : ℝ) (hs : 2<s) (hγ : 1<γ*s/2) (hK : 0≤K)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hw : ∀j,Measurable[F (j+1)] (w j))
    (N : ℕ) (hhigh : ∀j,N≤j → positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]
      fun _=>ENNReal.ofReal K)
    (J : Ω → ℝ) (hJm : Measurable[F N] J) (hJ : ∀ω,1≤J ω) :
    ∃G : Set Ω,MeasurableSet G ∧
      ((fun ω=>1-K*(1+1/(γ*s/2-1))/(J ω)^(γ*s/2-1))≤ᵐ[μ]
        μ[G.indicator (fun _=>(1:ℝ))|F N]) ∧
      ∀ω∈G,∀j,(w (N+j) ω)^2≤(J ω+(j:ℝ))^γ := by
  let H:=Paper002.Moment.BurstWindow.shiftedFiltration F N
  let wf:=fun j=>w (N+j)
  have hwm (j : ℕ) : Measurable[H (j+1)] (wf j):=by
    simpa only [H,wf,Paper002.Moment.BurstWindow.shiftedFiltration,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hw (N+j)
  have hhm (j : ℕ) : positiveConditionalMoment (H j) μ
      (fun ω=>ENNReal.ofReal (|wf j ω|^s))≤ᵐ[μ] fun _=>ENNReal.ofReal K:=by
    simpa only [H,wf,Paper002.Moment.BurstWindow.shiftedFiltration,Nat.add_comm] using hhigh (N+j) (by omega)
  have hJ0 : Measurable[H 0] J:=by
    simpa only [H,Paper002.Moment.BurstWindow.shiftedFiltration,Nat.zero_add] using hJm
  obtain ⟨G,hG,hp,hpath⟩:=source_noise_envelope_good_event μ H 0 s γ K 1 (by norm_num) (by norm_num)
    hs hγ hK zero_lt_one 1 wf hwm hhm J hJ0 hJ
  refine ⟨G,hG,?_,?_⟩
  · simpa only [sub_zero,inv_one,Real.one_rpow,mul_one,one_mul,H,
      Paper002.Moment.BurstWindow.shiftedFiltration,Nat.zero_add] using hp
  · intro ω hω j
    have hh:=hpath ω hω j
    simpa only [zero_noise_envelope,wf,one_mul,sq_abs] using hh

end GramCov.LocalEnergy
