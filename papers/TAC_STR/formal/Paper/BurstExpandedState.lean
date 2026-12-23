import Paper.BurstKernelState
import Paper.BurstStatePrefix
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov GramCov.RecordMeasure GramCov.SourceWeak

abbrev ExpandedStateIndex (p q m k a : ℕ) (truth : Vec (p+(q+1)))
    (P : Fin m → ℝ[X]) (Bc : ℝ[X]) (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) :=
  (Fin p ⊕ Fin q) ⊕ (ActualRecordStateIndex P Bc k ⊕ (Fin m ⊕ KernelBoundaryIndex p q a truth V))

noncomputable def actualExpandedState (p q m k a : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (P : Fin m → ℝ[X]) (cP : Fin m → ℕ → ℝ)
    (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) :
    ExpandedStateIndex p q m k a truth P Bc V → ℝ :=
  Sum.elim
    (Sum.elim (fun i : Fin p=>(Paper002.closedRun p q truth s₀ r w N).2.1 i)
      (fun i : Fin q=>(Paper002.closedRun p q truth s₀ r w N).2.2 i))
    (Sum.elim
      (actualRecordState P Bc k (-(k:ℤ)) (N:ℤ)
        (polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
          polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) cP)
      (Sum.elim (GramCov.linearNoiseRun F c (fun j (_ : Unit)=>w j) N ())
        (actualKernelBoundaryState p q a truth V s₀ r w N)))

-- latex/main.tex:325-329: one real state contains physical history, the retained T state and weak lags, z, and kernel filter lags.
theorem actual_expanded_state_norm_squared (p q m k a : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (P : Fin m → ℝ[X]) (cP : Fin m → ℕ → ℝ)
    (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) :
    ‖WithLp.toLp 2 (actualExpandedState p q m k a truth Ac Bc P cP F c V s₀ r w N)‖^2=
      GuoBursts.physicalHistorySquare p q (Paper002.closedRun p q truth s₀ r w N)+
      ‖WithLp.toLp 2 (actualRecordState P Bc k (-(k:ℤ)) (N:ℤ)
        (polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
          polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) cP)‖^2+
      ‖WithLp.toLp 2 (GramCov.linearNoiseRun F c (fun j (_ : Unit)=>w j) N ())‖^2+
      ‖WithLp.toLp 2 (actualKernelBoundaryState p q a truth V s₀ r w N)‖^2 := by
  have hy : ‖WithLp.toLp 2 (fun i : Fin p=>(Paper002.closedRun p q truth s₀ r w N).2.1 i)‖^2=
      ∑ i : Fin p,(Paper002.closedRun p q truth s₀ r w N).2.1 i^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ i : Fin p,‖(Paper002.closedRun p q truth s₀ r w N).2.1 i‖^2)=_
    simp only [Real.norm_eq_abs,sq_abs]
  have hu : ‖WithLp.toLp 2 (fun i : Fin q=>(Paper002.closedRun p q truth s₀ r w N).2.2 i)‖^2=
      ∑ i : Fin q,(Paper002.closedRun p q truth s₀ r w N).2.2 i^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ i : Fin q,‖(Paper002.closedRun p q truth s₀ r w N).2.2 i‖^2)=_
    simp only [Real.norm_eq_abs,sq_abs]
  simp only [actualExpandedState,euclidean_sum_norm_sq,hy,hu,GuoBursts.physicalHistorySquare]
  ring

theorem actual_expanded_state_prefix_bound (p q m k a : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k≤q)
    (P : Fin m → ℝ[X]) (cP : Fin m → ℕ → ℝ)
    (hcP : ∀ i,Summable (fun j : ℕ=>|cP i j|))
    (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (hc : ∀ i,Summable (fun j : ℕ=>|((F^j)*ᵥc) i|))
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ),0<N → q≤N →
      ∀ A H : ℝ,0≤A →
      (∀ j<N,coordinateSquare (Paper002.closedTrajectory p q truth s₀ r w j)≤A) →
      (∀ j<N,w j^2≤A) → GuoBursts.physicalHistorySquare p q (Paper002.closedRun p q truth s₀ r w N)≤H →
      ‖WithLp.toLp 2 (actualExpandedState p q m k a truth Ac Bc P cP F c V s₀ r w N)‖^2≤H+C*A := by
  obtain ⟨CT,hCT,hT⟩:=actual_source_record_state_prefix_bound p q m k truth Ac Bc hA hB P cP hcP
  obtain ⟨Cz,hCz,hz⟩:=GramCov.linear_noise_prefix_bound F c hc
  obtain ⟨CK,hCK,hK⟩:=actual_kernel_boundary_state_prefix_bound p q a truth V
  refine ⟨CT+Cz+CK,by positivity,?_⟩
  intro s₀ r w N hN hq A H hA hφ hw hH
  have hdeg (v : Vec (p+(q+1))) : (impulseInputPolynomial p q v).natDegree≤q := by
    rw [input_polynomial_ofFn]
    have hh:=Polynomial.ofFn_natDegree_lt (show 1≤q+1 by omega) (fun j : Fin (q+1)=>v (Fin.natAdd p j))
    omega
  have hT':=hT s₀ r w N hN A hA hφ hw
  have hz':=hz w N A hA hw
  have hK':=hK s₀ r w N ((hdeg truth).trans hq) (fun i=>(hdeg (fun j=>V j i)).trans hq) A hA hφ hw
  rw [actual_expanded_state_norm_squared]
  nlinarith only [hH,hT',hz',hK']

end Paper002.Moment.BurstWindow
