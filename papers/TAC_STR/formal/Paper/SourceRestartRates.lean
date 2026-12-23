import Paper.SourceRestartModel
import Paper.GlobalAssembly
set_option autoImplicit false
namespace GramCov.GlobalActual
open MeasureTheory Filter Asymptotics
open scoped BigOperators Topology

-- main.tex:340 and350-366: a finite original prefix does not alter either global rate.
theorem prefix_littleO_of_tail (f : ℕ→ℝ) (c d : ℝ) (N : ℕ)
    (h : (fun n=>d+∑j∈Finset.range n,f (N+j))=o[atTop] (fun n=>(n:ℝ))) :
    (fun n=>c+∑j∈Finset.range n,f j)=o[atTop] (fun n=>(n:ℝ)) := by
  have hc : (fun _n : ℕ=>c+(∑j∈Finset.range N,f j)-d)=o[atTop] (fun n=>(n:ℝ)):=by
    apply isLittleO_const_left.mpr
    right
    simpa only [Function.comp_def,Real.norm_of_nonneg (Nat.cast_nonneg _)] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have hdom : (fun n : ℕ=>(n:ℝ))=O[atTop] (fun n=>((n+N:ℕ):ℝ)):=by
    apply IsBigO.of_bound 1
    exact Filter.Eventually.of_forall (fun n=>by rw [Real.norm_of_nonneg (Nat.cast_nonneg n),Real.norm_of_nonneg (Nat.cast_nonneg (n+N)),one_mul,Nat.cast_add];exact le_add_of_nonneg_right (Nat.cast_nonneg N))
  rw [←map_add_atTop_eq_nat N]
  apply isLittleO_map.mpr
  convert (hc.add h).trans_isBigO hdom using 1
  ext n
  simp only [Function.comp_def]
  rw [Nat.add_comm n N,Finset.sum_range_add]
  ring

theorem prefix_bigO_of_tail (f : ℕ→ℝ) (c d : ℝ) (N : ℕ)
    (h : (fun n=>d+∑j∈Finset.range n,f (N+j))=O[atTop] (fun n=>(n:ℝ))) :
    (fun n=>c+∑j∈Finset.range n,f j)=O[atTop] (fun n=>(n:ℝ)) := by
  have hc : (fun _n : ℕ=>c+(∑j∈Finset.range N,f j)-d)=o[atTop] (fun n=>(n:ℝ)):=by
    apply isLittleO_const_left.mpr
    right
    simpa only [Function.comp_def,Real.norm_of_nonneg (Nat.cast_nonneg _)] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have hdom : (fun n : ℕ=>(n:ℝ))=O[atTop] (fun n=>((n+N:ℕ):ℝ)):=by
    apply IsBigO.of_bound 1
    exact Filter.Eventually.of_forall (fun n=>by rw [Real.norm_of_nonneg (Nat.cast_nonneg n),Real.norm_of_nonneg (Nat.cast_nonneg (n+N)),one_mul,Nat.cast_add];exact le_add_of_nonneg_right (Nat.cast_nonneg N))
  rw [←map_add_atTop_eq_nat N]
  apply isBigO_map.mpr
  convert (hc.isBigO.add h).trans hdom using 1
  ext n
  simp only [Function.comp_def]
  rw [Nat.add_comm n N,Finset.sum_range_add]
  ring

theorem source_actual_rates_from_restart (p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (s_init : Paper002.ClosedState p q) (r w : ℕ→ℝ) (N : ℕ)
    (hR : (fun n=>∑j∈Finset.range n,(Paper002.closedResidual p q truth
      (Paper002.closedRun p q truth s_init r w N) (fun l=>r (N+l)) (fun l=>w (N+l)) j)^2)
      =o[atTop] (fun n=>(n:ℝ)))
    (hr : Paper002.regressorEnergy (Paper002.closedTrajectory p q truth
      (Paper002.closedRun p q truth s_init r w N) (fun l=>r (N+l)) (fun l=>w (N+l)))
      =O[atTop] (fun n=>(n:ℝ))) :
    Paper002.regressorEnergy (Paper002.closedTrajectory p q truth s_init r w)
      =O[atTop] (fun n=>(n:ℝ)) ∧
    (fun n=>∑j∈Finset.range n,(Paper002.closedResidual p q truth s_init r w j)^2)
      =o[atTop] (fun n=>(n:ℝ)) := by
  have hφ (j : ℕ):=(GramCov.Restart.source_restart_actual_observations p q truth s_init r w N j).1
  have hε (j : ℕ):=(GramCov.Restart.source_restart_actual_observations p q truth s_init r w N j).2
  constructor
  · apply prefix_bigO_of_tail (fun j=>Paper002.coordinateSquare (Paper002.closedTrajectory p q truth s_init r w j)) 1 1 N
    change (fun n=>1+∑j∈Finset.range n,Paper002.coordinateSquare (Paper002.closedTrajectory p q truth (Paper002.closedRun p q truth s_init r w N) (fun l=>r (N+l)) (fun l=>w (N+l)) j))=O[atTop] (fun n=>(n:ℝ)) at hr
    simpa only [hφ] using hr
  · have hh:=prefix_littleO_of_tail (fun j=>(Paper002.closedResidual p q truth s_init r w j)^2) 0 0 N
    simpa only [zero_add,hε] using hh (by simpa only [zero_add,hε] using hR)

end GramCov.GlobalActual
