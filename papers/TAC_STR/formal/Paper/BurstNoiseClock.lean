import Paper.LocalJointData
import Paper.BurstNoiseLags
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ProbabilityTheory ENNReal BigOperators Topology
namespace GramCov.LocalEnergy

-- latex/main.tex:1034-1038. An alternative terminal-state route uses a maximum-noise event.
theorem zero_noise_envelope {Ω : Type*} (w : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    noiseEnvelope 0 w (t+1) ω=|w t ω| := by
  unfold noiseEnvelope
  rw [Finset.sum_range_succ]
  have hz : (∑ j ∈ Finset.range t,(0:ℝ)^(t+1-(j+1))*|w j ω|)=0:=by
    apply Finset.sum_eq_zero
    intro j hj
    have hjt:=Finset.mem_range.mp hj
    have he : t+1-(j+1)≠0:=by omega
    simp only [zero_pow he,zero_mul]
  simp only [hz,Nat.sub_self,pow_zero,one_mul,zero_add]

-- The moment constants and exponent are fixed before the filtration, global time, and F_N-measurable clock.
theorem source_future_noise_clock_event (s γ K : ℝ) (hs : 2<s) (hγ : 1<γ*s/2) (hK : 0≤K)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hw : ∀j,Measurable[F (j+1)] (w j))
    (hhigh : ∀j,positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]
      fun _=>ENNReal.ofReal K)
    (N : ℕ) (J : Ω → ℝ) (hJm : Measurable[F N] J) (hJ : ∀ω,1≤J ω) :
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
    simpa only [H,wf,Paper002.Moment.BurstWindow.shiftedFiltration,Nat.add_comm] using hhigh (N+j)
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

theorem future_noise_clock_forcing_bound {Ω : Type*} (γ Y : ℝ) (hγ : 0≤γ) (hY : 0≤Y)
    (w : ℕ → Ω → ℝ) (r : ℕ → ℝ) (N T : ℕ) (J : Ω → ℝ) (ω : Ω)
    (hJ : 1≤J ω) (hnoise : ∀j,(w (N+j) ω)^2≤(J ω+(j:ℝ))^γ)
    (hr : ∀j<T,|r (N+j)|≤Y) :
    ∀j<T,(r (N+j))^2+(w (N+j) ω)^2≤(Real.sqrt (Y^2+(J ω+(T:ℝ))^γ))^2 := by
  intro j hj
  have hjT : (j:ℝ)≤(T:ℝ):=by exact_mod_cast hj.le
  have hnon : 0≤J ω+(j:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hp:=Real.rpow_le_rpow hnon (add_le_add_left hjT _) hγ
  have hrr : (r (N+j))^2≤Y^2:=by
    have hh:=hr j hj
    nlinarith only [hh,hY,abs_nonneg (r (N+j)),sq_abs (r (N+j))]
  have hss : 0≤Y^2+(J ω+(T:ℝ))^γ:=by positivity
  rw [Real.sq_sqrt hss]
  exact add_le_add hrr ((hnoise j).trans hp)

end GramCov.LocalEnergy
