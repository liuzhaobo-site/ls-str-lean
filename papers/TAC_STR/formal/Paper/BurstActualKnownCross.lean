import Paper.BurstNoiseKnownEvent
import Paper.BurstActualKnownMeasurable
import Paper.BurstNoiseLags
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ProbabilityTheory ENNReal BigOperators Topology
namespace GramCov.RecordMeasure
open GramCov.SourceWeak Paper002.Moment.BurstWindow

-- latex/main.tex:1041-1055. The same actual global record determines ψd; only future noise needs its original martingale assumptions.
theorem source_actual_known_cross_event_after {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω → ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
    (D Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (cD : ℕ → ℝ)
    (A : GramCov.RLS.Mat m) (c : Vec m) (hc : ∀i,Summable (fun j=>|((A^j)*ᵥc) i|))
    (N : ℕ) (v : ℝ) (hv : 0<v)
    (hmean : ∀j,N≤j → μ[w j|F j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,N≤j → μ[(fun ω=>w j ω*w j ω)|F j]=ᵐ[μ]fun _=>v)
    (T : Ω → ℕ) (hT : Measurable[F N] T) (η : ℝ) (hη : 0<η) :
    let qsig:=fun ω=>fun u : ℤ=>(polynomialFilter Bc
      (actualInputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))-
      polynomialFilter Ac (actualOutputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))) ((N:ℤ)+u)
    let ψd:=fun t ω=>fun i : Fin (k+1)=>initialKnownWeakSignal D cD (qsig ω)
      (natInnovationSignal (fun j=>r (N+j) ω)) ((t:ℤ)-(i:ℤ))
    let z0:=GramCov.linearNoiseRun A c (fun j=>w (N+j))
    ∃G : Set Ω,MeasurableSet G ∧ ((fun _=>1-η)≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|F N]) ∧
      ∀ω∈G,(∑j : Fin (k+1),∑i : Fin m,(∑t∈Finset.range (T ω),z0 t ω i*ψd t ω j)^2)≤
        (((k+1:ℕ)*(1+v*∑i : Fin m,(∑'j,|((A^j)*ᵥc) i|)^2))/η)*
          ((k+1:ℕ)+∑t∈Finset.range (T ω),‖WithLp.toLp 2 (ψd t ω)‖^2) := by
  dsimp only
  let H:=shiftedFiltration F N
  let wf:=fun j=>w (N+j)
  have hwm (j : ℕ) : StronglyMeasurable[H (j+1)] (wf j):=by
    simpa only [H,wf,shiftedFiltration,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using (hw (N+j)).stronglyMeasurable
  have hvm (j : ℕ) : μ[(fun ω=>wf j ω*wf j ω)|H j]=ᵐ[μ]fun _=>v:=by
    simpa only [H,wf,shiftedFiltration,Nat.add_comm] using hvar (N+j) (by omega)
  have hmm (j : ℕ) : μ[wf j|H j]=ᵐ[μ]fun _=>0:=by
    simpa only [H,wf,shiftedFiltration,Nat.add_comm] using hmean (N+j) (by omega)
  have hL2:=GramCov.innovation_memLp_of_positive_variance μ H wf v hv hwm hvm
  have hTm : Measurable[H 0] T:=by simpa only [H,shiftedFiltration,Nat.zero_add] using hT
  have hknown (t : ℕ) :=source_actual_known_weak_lags_measurable F p q k truth s₀ hs r w hr hw D Ac Bc hAc cD N t
  have hknown0 (t : ℕ) : Measurable[H 0] (fun ω=>fun i : Fin (k+1)=>initialKnownWeakSignal D cD
      (fun u : ℤ=>(polynomialFilter Bc (actualInputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))-
        polynomialFilter Ac (actualOutputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))) ((N:ℤ)+u))
      (natInnovationSignal (fun j=>r (N+j) ω)) ((t:ℤ)-(i:ℤ))):=by
    simpa only [H,shiftedFiltration,Nat.zero_add] using hknown t
  obtain ⟨G,hG,hp,hbound⟩:=actual_initial_noise_random_matrix_cross_event μ H wf v hv.le hwm hL2 hmm hvm m k A c hc _ hknown0 T hTm η hη
  refine ⟨G,hG,?_,hbound⟩
  simpa only [H,shiftedFiltration,Nat.zero_add] using hp

end GramCov.RecordMeasure
