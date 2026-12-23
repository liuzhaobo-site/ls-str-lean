import Paper.BurstKernelFullState
import Paper.SourceInverseCoordinates
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak GramCov.RecordMeasure

abbrev ExpandedExtraIndex (p q m a : ℕ) (truth : Vec (p+(q+1)))
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ):=
  (Fin p⊕Fin q)⊕(Fin m⊕KernelBoundaryIndex p q a truth V)

noncomputable def actualExpandedExtraState (p q m a : ℕ) (truth : Vec (p+(q+1)))
    (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) :
    ExpandedExtraIndex p q m a truth V → ℝ:=
  Sum.elim
    (Sum.elim (fun i : Fin p=>(closedRun p q truth s₀ r w N).2.1 i)
      (fun i : Fin q=>(closedRun p q truth s₀ r w N).2.2 i))
    (Sum.elim (GramCov.linearNoiseRun F c (fun j (_ : Unit)=>w j) N ())
      (actualFullKernelState p q a truth V s₀ r w N))

noncomputable def actualExpandedExtraFinState (p q m a : ℕ) (truth : Vec (p+(q+1)))
    (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) :
    Vec (Fintype.card (ExpandedExtraIndex p q m a truth V)):=
  fun j=>actualExpandedExtraState p q m a truth F c V s₀ r w N
    ((Fintype.equivFin (ExpandedExtraIndex p q m a truth V)).symm j)

-- latex/main.tex:325-329. The actual source record is one block of the original full a_N, with every other real state retained.
theorem actual_full_expanded_state_blocks (p q m k a : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (P : Fin m → ℝ[X]) (cP : Fin m → ℕ → ℝ)
    (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) :
    actualFullExpandedState p q m k a truth Ac Bc P cP F c V s₀ r w N=
      Sum.elim
        (Sum.elim (fun i : Fin p=>(closedRun p q truth s₀ r w N).2.1 i)
          (fun i : Fin q=>(closedRun p q truth s₀ r w N).2.2 i))
        (Sum.elim
          (actualRecordState P Bc k (-(k:ℤ)) (N:ℤ)
            (polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
              polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) cP)
          (Sum.elim (GramCov.linearNoiseRun F c (fun j (_ : Unit)=>w j) N ())
            (actualFullKernelState p q a truth V s₀ r w N))) := by
  ext j
  cases j with
  | inl j=>rfl
  | inr j=>
    cases j with
    | inl j=>rfl
    | inr j=>
      cases j <;> rfl

theorem actual_expanded_extra_fin_norm (p q m a : ℕ) (truth : Vec (p+(q+1)))
    (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) :
    ‖WithLp.toLp 2 (actualExpandedExtraFinState p q m a truth F c V s₀ r w N)‖=
      ‖WithLp.toLp 2 (actualExpandedExtraState p q m a truth F c V s₀ r w N)‖ := by
  exact euclidean_norm_equiv_reindex (Fintype.equivFin (ExpandedExtraIndex p q m a truth V))
    (actualExpandedExtraState p q m a truth F c V s₀ r w N)

theorem actual_full_record_extra_norm (p q m k a : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (P : Fin m → ℝ[X]) (cP : Fin m → ℕ → ℝ)
    (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) :
    ‖WithLp.toLp 2 (Sum.elim (actualExpandedExtraFinState p q m a truth F c V s₀ r w N)
      (actualRecordState P Bc k (-(k:ℤ)) (N:ℤ)
        (polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
          polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) cP))‖^2=
      ‖WithLp.toLp 2 (actualFullExpandedState p q m k a truth Ac Bc P cP F c V s₀ r w N)‖^2 := by
  rw [GramCov.euclidean_sum_norm_sq,actual_expanded_extra_fin_norm,actual_full_expanded_state_blocks]
  simp only [actualExpandedExtraState,GramCov.euclidean_sum_norm_sq]
  ring

theorem fixed_record_kernel_unique {m : ℕ} (P : Fin m → ℝ[X]) (B : ℝ[X]) (hB : B≠0)
    (c₁ c₂ : Fin m → ℕ → ℝ)
    (hc₁ : ∀ i,(B:PowerSeries ℝ)*PowerSeries.mk (c₁ i)=(P i:PowerSeries ℝ))
    (hc₂ : ∀ i,(B:PowerSeries ℝ)*PowerSeries.mk (c₂ i)=(P i:PowerSeries ℝ)) : c₁=c₂ := by
  have hBc : (B:PowerSeries ℝ)≠0:=by
    intro hh
    apply hB
    exact (Polynomial.coe_injective ℝ) (by simpa only [map_zero] using hh)
  ext i n
  have hh:=mul_left_cancel₀ hBc ((hc₁ i).trans (hc₂ i).symm)
  simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) hh
end Paper002.Moment.BurstWindow
