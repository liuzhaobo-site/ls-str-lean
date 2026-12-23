import Paper.PerformanceEvents
import Paper.SourcePredictability
import Paper.SourceRestartRates
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter Asymptotics Set Paper002 Paper002.Moment
open scoped ProbabilityTheory Topology BigOperators
namespace GramCov.FirCooling

theorem source_actual_performance_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω→Paper002.ClosedState p q) (hsm : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j)) :
    MeasurableSet {ω | ¬(Paper002.regressorEnergy
        (Paper002.closedTrajectory p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))
          =O[atTop] (fun n=>(n:ℝ)) ∧
      (fun n=>∑j∈Finset.range n,(Paper002.closedResidual p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) j)^2)
        =o[atTop] (fun n=>(n:ℝ)))} := by
  have hφ (n : ℕ) : Measurable (fun ω=>Paper002.closedTrajectory p q truth (s₀ ω)
      (fun j=>r j ω) (fun j=>w j ω) n):=by
    exact (@Paper002.measurable_closed_phi Ω (F n) p q _ _
      (GramCov.LocalEnergy.source_closed_run_adapted F p q truth s₀ hsm r w hr hw n)
      ((hr n).mono (F.mono (Nat.zero_le n)) le_rfl)).mono (F.le n) le_rfl
  have hε (n : ℕ) : Measurable (fun ω=>Paper002.closedResidual p q truth (s₀ ω)
      (fun j=>r j ω) (fun j=>w j ω) n):=by
    exact (Paper002.measurable_dot_product _ _ _ (hφ n) measurable_const).sub
      ((hr n).mono (F.le 0) le_rfl)
  have hR (n : ℕ) : Measurable (fun ω=>∑j∈Finset.range n,(Paper002.closedResidual p q truth (s₀ ω)
      (fun l=>r l ω) (fun l=>w l ω) j)^2):=
    Finset.measurable_fun_sum _ (fun j _=>(hε j).pow_const 2)
  have hS (n : ℕ) : Measurable (fun ω=>Paper002.regressorEnergy
      (Paper002.closedTrajectory p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω)) n):=by
    apply measurable_const.add
    apply Finset.measurable_fun_sum
    intro j hj
    apply Finset.measurable_fun_sum
    intro i hi
    exact (((measurable_pi_apply i).comp (hφ j)).pow_const 2)
  exact ((measurable_bigO_nat _ hS).inter (GramCov.measurable_littleO_nat _ hR (fun _=>by simp))).compl

theorem source_global_rates_from_log_tail (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (N : ℕ)
    (hr : Paper002.regressorEnergy (fun n=>Paper002.closedTrajectory p q truth s₀ r w (N+n))
      =O[atTop] (fun n=>(n:ℝ)))
    (hR : (fun n=>∑j∈Finset.range n,(Paper002.closedResidual p q truth s₀ r w (N+j))^2)
      =O[atTop] (fun n : ℕ=>Real.log n)) :
    Paper002.regressorEnergy (Paper002.closedTrajectory p q truth s₀ r w)
      =O[atTop] (fun n=>(n:ℝ)) ∧
    (fun n=>∑j∈Finset.range n,(Paper002.closedResidual p q truth s₀ r w j)^2)
      =o[atTop] (fun n=>(n:ℝ)) := by
  have hφ : Paper002.closedTrajectory p q truth (Paper002.closedRun p q truth s₀ r w N)
      (fun j=>r (N+j)) (fun j=>w (N+j))=(fun n=>Paper002.closedTrajectory p q truth s₀ r w (N+n)):=by
    funext n
    exact (GramCov.Restart.source_restart_actual_observations p q truth s₀ r w N n).1
  have hε (n : ℕ) := (GramCov.Restart.source_restart_actual_observations p q truth s₀ r w N n).2
  have hlog : (fun n : ℕ=>Real.log n)=o[atTop] (fun n=>(n:ℝ)):=by
    exact Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  exact GramCov.GlobalActual.source_actual_rates_from_restart p q truth s₀ r w N
    (by simpa only [hε] using hR.trans_isLittleO hlog) (by simpa only [hφ] using hr)
end GramCov.FirCooling
