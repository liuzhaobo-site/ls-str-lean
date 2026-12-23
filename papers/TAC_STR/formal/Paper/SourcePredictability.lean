import Paper.LSClosed
import Paper.SourceCoordinateMatrix
import Paper.NoiseUpdate

set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking

theorem source_closed_run_agrees (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (N : ℕ) :
    GramCov.closedRun p q truth s₀ r w N=Paper002.closedRun p q truth s₀ r w N := by
  induction N with
  | zero=>rfl
  | succ N ih=>
    rw [GramCov.closedRun,Paper002.closedRun,ih]
    rfl

theorem source_closed_run_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j))
    (hw : ∀j,Measurable[F (j+1)] (w j)) (N : ℕ) :
    Measurable[F N] (fun ω=>Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N) := by
  simpa only [source_closed_run_agrees] using
    GramCov.closed_run_random_initial_adapted F p q truth s₀ hs r w hr hw N

theorem fixed_state_run_measurable {Ω : Type*} [MeasurableSpace Ω]
    (p q : ℕ) (truth : Vec (p+(q+1))) (θ : Ω→Vec (p+(q+1))) (r w : ℕ→Ω→ℝ)
    (hθ : Measurable θ) (N : ℕ) (hr : ∀j<N,Measurable (r j)) (hw : ∀j<N,Measurable (w j)) :
    Measurable (fun ω=>fixedStateRun p q truth (θ ω) (fun j=>r j ω) (fun j=>w j ω) N) := by
  induction N with
  | zero=>exact (hθ.prodMk measurable_const).prodMk (measurable_const.prodMk measurable_const)
  | succ N ih=>
    have hs:=ih (fun j hj=>hr j (Nat.lt_succ_of_lt hj)) (fun j hj=>hw j (Nat.lt_succ_of_lt hj))
    have hφ:=Paper002.measurable_closed_phi p q _ (r N) hs (hr N (Nat.lt_succ_self N))
    have hu:=Paper002.measurable_closed_input p q _ (r N) hs (hr N (Nat.lt_succ_self N))
    have hy:=(Paper002.measurable_dot_product _ _ (fun _=>truth) hφ measurable_const).add (hw N (Nat.lt_succ_self N))
    exact (hθ.prodMk measurable_const).prodMk
      ((Paper002.measurable_push_history _ _ hy hs.snd.fst).prodMk (Paper002.measurable_push_history _ _ hu hs.snd.snd))

theorem fixed_matrix_mulVec_measurable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (A : Matrix (Fin d) (Fin n) ℝ) (x : Ω→Vec n) (hx : Measurable x) :
    Measurable (fun ω=>A*ᵥx ω) := by
  apply measurable_pi_lambda
  intro i
  exact Finset.measurable_sum Finset.univ (fun j hj=>
    measurable_const.mul ((measurable_pi_apply j).comp hx))

theorem fixed_congruence_measurable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (Γ : Matrix (Fin n) (Fin d) ℝ) (A : Ω→Mat n) (hA : Measurable A) :
    Measurable (fun ω=>Γᵀ*A ω*Γ) := by
  have hc : Continuous (fun B : Mat n=>Γᵀ*B*Γ):=by fun_prop
  exact hc.measurable.comp hA

theorem source_current_frozen_regressor_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j))
    (hw : ∀j,Measurable[F (j+1)] (w j)) (N : ℕ) :
    Measurable[F N] (fun ω=>Paper002.closedPhi p q
      (fixedStateRun p q truth (Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).1.1
        (fun j=>r j ω) (fun j=>w j ω) N) (r N ω)) := by
  have hstate:=source_closed_run_adapted F p q truth s₀ hs r w hr hw N
  have hf:=@fixed_state_run_measurable Ω (F N) p q truth _ r w hstate.fst.fst N
    (fun j hj=>(hr j).mono (F.mono (Nat.zero_le N)) le_rfl)
    (fun j hj=>(hw j).mono (F.mono (Nat.succ_le_of_lt hj)) le_rfl)
  exact @Paper002.measurable_closed_phi Ω (F N) p q _ _ hf
    ((hr N).mono (F.mono (Nat.zero_le N)) le_rfl)

theorem source_coordinate_error_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q m k : ℕ) (truth : Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j))
    (hw : ∀j,Measurable[F (j+1)] (w j)) (N : ℕ) :
    Measurable[F N] (fun ω=>canonicalError p q m k truth
      (Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).1.1 Ac Bc S W hbij) := by
  exact @canonical_error_measurable Ω (F N) p q m k truth _ Ac Bc S W hbij
    (source_closed_run_adapted F p q truth s₀ hs r w hr hw N).fst.fst

theorem source_coordinate_regressor_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q d : ℕ) (truth : Vec (p+(q+1)))
    (Γ : Matrix (Fin (p+(q+1))) (Fin d) ℝ)
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j))
    (hw : ∀j,Measurable[F (j+1)] (w j)) (N : ℕ) :
    Measurable[F N] (fun ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω)
      (fun j=>r j ω) (fun j=>w j ω) N) := by
  apply @fixed_matrix_mulVec_measurable Ω (F N) _ _ Γᵀ
  exact @Paper002.measurable_closed_phi Ω (F N) p q _ _
    (source_closed_run_adapted F p q truth s₀ hs r w hr hw N)
    ((hr N).mono (F.mono (Nat.zero_le N)) le_rfl)

theorem source_tracking_deviation_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q d : ℕ) (truth : Vec (p+(q+1)))
    (Γ : Matrix (Fin (p+(q+1))) (Fin d) ℝ)
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j))
    (hw : ∀j,Measurable[F (j+1)] (w j)) (N : ℕ) :
    Measurable[F N] (fun ω=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth (s₀ ω)
      (fun j=>r j ω) (fun j=>w j ω) N-
        Paper002.closedPhi p q (fixedStateRun p q truth
          (Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).1.1
          (fun j=>r j ω) (fun j=>w j ω) N) (r N ω))) := by
  apply @fixed_matrix_mulVec_measurable Ω (F N) _ _ Γᵀ
  exact (@Paper002.measurable_closed_phi Ω (F N) p q _ _
    (source_closed_run_adapted F p q truth s₀ hs r w hr hw N)
    ((hr N).mono (F.mono (Nat.zero_le N)) le_rfl)).sub
      (source_current_frozen_regressor_adapted F p q truth s₀ hs r w hr hw N)

end GramCov.LocalEnergy
