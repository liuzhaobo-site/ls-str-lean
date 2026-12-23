import TAC.RestartNext
import Paper.AuxiliarySource
namespace TAC
open MeasureTheory Paper002 Paper002.Moment.BurstWindow GramCov.FirCooling
-- main.tex 196–206, 261–272. Only the physical entry test is known at restart.
theorem entry11 (p q : ℕ) (θ : Vec (p+(q+1))) {Ω : Type*} [m : MeasurableSpace Ω]
    (_μ : Measure Ω) (s : ClosedState p q) (hi : s.1.2.PosDef)
    (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j))
    (n : ℕ) (a : ℝ) :
    let run := fun n ω => closedRun p q θ s (fun j => r j ω) (fun j => w j ω) n
    let v := fun ω => closedTrajectory p q θ s (fun j => r j ω) (fun j => w j ω)
    let F := fullReferenceFiltration r w hr hw
    let V := fun ω n => energy (run n ω).1.2 ((run n ω).1.1-θ)
    let M := fun ω => information s.1.2 (v ω)
    let L := fun ω n => smallestEigenvalue (by omega) (M ω n)
      (information_positive_all _ (v ω) hi n).isHermitian
    let D := fun ω n => Real.log (1+‖GramCov.euclideanOperator (M ω n)‖ / L ω n)
    MeasurableSet[F n] {ω | 1 + V ω n + coordinateSquare (v ω n) + D ω n ≤ a*L ω n} := by
  intro run v F V M L D
  have hs : Measurable[F n] (run n) := closed_run_adapted p q θ s r w hr hw n
  have hv : Measurable[F n] (fun ω => v ω n) := closed_phi_adapted p q θ s r w hr hw n
  have hM : Measurable[F n] (fun ω => M ω n) := by
    simp only [M,v,← closed_information]
    exact hs.fst.snd
  have hL : Measurable[F n] (fun ω => L ω n) :=
    smallest_eigenvalue_measurable (mΩ := F n) (by omega) _ hM
      (fun ω => (information_positive_all _ (v ω) hi n).isHermitian)
  letI : MeasurableSpace Ω := F n
  have he : Measurable (fun ω => (run n ω).1.1 - θ) := hs.fst.fst.sub measurable_const
  have hV : Measurable (fun ω => V ω n) :=
    measurable_dot_product _ _ _ he (measurable_matrix_mulVec _ _ _ hs.fst.snd he)
  have hc : Measurable (fun ω => coordinateSquare (v ω n)) :=
    Finset.measurable_fun_sum _ fun i _ => ((measurable_pi_apply i).comp hv).pow_const 2
  have hD : Measurable (fun ω => D ω n) :=
    (measurable_const.add (((GramCov.AuxiliaryScore.euclidean_operator_continuous _).measurable.comp hM).norm.div hL)).log
  exact measurableSet_le (((measurable_const.add hV).add hc).add hD) (measurable_const.mul hL)
end TAC
