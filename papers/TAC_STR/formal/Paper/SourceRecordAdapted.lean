import Paper.SourceStoppedRemainderData
import Paper.SourceGlobalRecord
import Paper.StableNoise
set_option autoImplicit false
set_option maxHeartbeats 4500000
open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.LocalEnergy GramCov.SourceWeak Paper002.Moment.BurstWindow

/-- The real output is known one step after its matching input; negative history remains initially known. -/
theorem source_original_signals_past_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
    (N : ℕ) :
    (∀t : ℤ,t<(N:ℤ)→Measurable[F N] (fun ω=>actualOutputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) t)) ∧
    (∀t : ℤ,t≤(N:ℤ)→Measurable[F N] (fun ω=>actualInputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) t)) := by
  have hrun (n : ℕ):=source_closed_run_adapted F p q truth s₀ hs r w hr hw n
  constructor
  · intro t ht
    cases t with
    | ofNat n=>
      change (n:ℤ)<(N:ℤ) at ht
      have hφ:=@Paper002.measurable_closed_phi Ω (F n) p q _ _ (hrun n) ((hr n).mono (F.mono (Nat.zero_le n)) le_rfl)
      have hd:=@Paper002.measurable_dot_product Ω (F n) _ _ (fun _=>truth) hφ measurable_const
      exact ((hd.mono (F.mono (Nat.le_succ n)) le_rfl).add (hw n)).mono (F.mono (by omega)) le_rfl
    | negSucc n=>exact ((measurable_pi_apply n).comp hs.snd.fst).mono (F.mono (Nat.zero_le N)) le_rfl
  · intro t ht
    cases t with
    | ofNat n=>
      change (n:ℤ)≤(N:ℤ) at ht
      exact (@Paper002.measurable_closed_input Ω (F n) p q _ _ (hrun n) ((hr n).mono (F.mono (Nat.zero_le n)) le_rfl)).mono (F.mono (by omega)) le_rfl
    | negSucc n=>exact ((measurable_pi_apply n).comp hs.snd.snd).mono (F.mono (Nat.zero_le N)) le_rfl

/-- Ac(0)=0 removes the only current unknown output, so the actual q signal is predictable. -/
theorem source_original_weak_signal_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
    (Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (N : ℕ) (t : ℤ) (ht : t≤(N:ℤ)) :
    Measurable[F N] (fun ω=>(polynomialFilter Bc (actualInputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))-
      polynomialFilter Ac (actualOutputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))) t) := by
  obtain ⟨hY,hU⟩:=source_original_signals_past_adapted F p q truth s₀ hs r w hr hw N
  simp only [Pi.sub_apply,polynomial_filter_coefficients]
  apply Measurable.sub
  · exact Finset.measurable_fun_sum _ (fun j hj=>(hU (t-(j:ℤ)) (by omega)).const_mul _)
  · apply Finset.measurable_fun_sum
    intro j hj
    by_cases hz:j=0
    · subst j
      simp only [hAc,zero_mul]
      exact measurable_const
    · exact (hY (t-(j:ℤ)) (by omega)).const_mul _

/-- The same preserved finite convolution is known at the original restart, without resetting its prehistory. -/
theorem source_original_preserved_response_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
    (Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (a : ℤ) (cP : ℕ→ℝ) (N : ℕ) :
    Measurable[F N] (fun ω=>preservedResponse a
      (polynomialFilter Bc (actualInputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))-
        polynomialFilter Ac (actualOutputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))) cP (N:ℤ)) := by
  unfold preservedResponse
  apply Finset.measurable_fun_sum
  intro j hj
  exact (source_original_weak_signal_adapted F p q truth s₀ hs r w hr hw Ac Bc hAc N j (by have hh:=Finset.mem_Ico.mp hj;omega)).mul_const _

/-- The real zero-initial noise state uses only innovations strictly before N. -/
theorem source_original_noise_state_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (m : ℕ) (A : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (w : ℕ→Ω→ℝ) (hw : ∀j,Measurable[F (j+1)] (w j)) (N : ℕ) :
    Measurable[F N] (fun ω=>linearNoiseRun A c (fun j (_ : Unit)=>w j ω) N ()) := by
  apply @measurable_pi_lambda Ω (Fin m) (fun _=>ℝ) (F N)
  intro i
  simp only [linear_noise_prefix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.measurable_fun_sum _ (fun j hj=>((hw j).mono (F.mono (by have hh:=Finset.mem_range.mp hj;omega)) le_rfl).mul_const _)

/-- The retained decomposition identity forces the same chosen transient to be adapted; no measurability of an arbitrary choice is presumed. -/
theorem source_original_transient_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (Γ : Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ)
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
    (Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (A : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (cP : Fin m→ℕ→ℝ) (ξ : ℕ→Ω→Paper002.Vec m)
    (hrows : ∀n ω (i : Fin m),
      (Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n) (Fin.castAdd (k+1) i)=
      linearNoiseRun A c (fun j (_ : Unit)=>w j ω) n () i+
      preservedResponse (-(k:ℤ))
        (polynomialFilter Bc (actualInputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))-
          polynomialFilter Ac (actualOutputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))) (cP i) (n:ℤ)+ξ n ω i)
    (N : ℕ) : Measurable[F N] (ξ N) := by
  apply @measurable_pi_lambda Ω (Fin m) (fun _=>ℝ) (F N)
  intro i
  have hφ:=(measurable_pi_apply (Fin.castAdd (k+1) i)).comp
    (source_coordinate_regressor_adapted F p q (m+(k+1)) truth Γ s₀ hs r w hr hw N)
  have hz:=(measurable_pi_apply i).comp (source_original_noise_state_adapted F m A c w hw N)
  have hT:=source_original_preserved_response_adapted F p q truth s₀ hs r w hr hw Ac Bc hAc (-(k:ℤ)) (cP i) N
  convert (hφ.sub hz).sub hT using 1
  funext ω
  have hh:=hrows N ω i
  simp only [Function.comp_apply]
  linarith only [hh]

/-- The original prior plus all genuine observed rows yields an F_N-known cross block at the actual restart. -/
theorem source_original_cross_block_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
    (Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (A : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (ξ : ℕ→Ω→Paper002.Vec m) (hξ : ∀n,Measurable[F n] (ξ n))
    (Zprior : Ω→Matrix (Fin m) (Fin (k+1)) ℝ)
    (hZprior : ∀i j,Measurable[F 0] (fun ω=>Zprior ω i j)) (N : ℕ) :
    ∀i j,Measurable[F N] (fun ω=>(Zprior ω+∑n∈Finset.range N,Matrix.vecMulVec
      (linearNoiseRun A c (fun j (_ : Unit)=>w j ω) n ()+ξ n ω)
      (fun i : Fin (k+1)=>(polynomialFilter Bc (actualInputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))-
        polynomialFilter Ac (actualOutputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))) ((n:ℤ)-(i:ℤ)))) i j) := by
  intro i j
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.vecMulVec_apply]
  apply ((hZprior i j).mono (F.mono (Nat.zero_le N)) le_rfl).add
  apply Finset.measurable_fun_sum
  intro n hn
  have hnoise:=(measurable_pi_apply i).comp ((source_original_noise_state_adapted F m A c w hw n).add (hξ n))
  have hq:=source_original_weak_signal_adapted F p q truth s₀ hs r w hr hw Ac Bc hAc N ((n:ℤ)-(j:ℤ)) (by have hh:=Finset.mem_range.mp hn;omega)
  exact (hnoise.mono (F.mono (Finset.mem_range.mp hn).le) le_rfl).mul hq

end GramCov.RecordMeasure
