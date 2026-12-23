import Paper.SourceOriginalFirBudget
set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Matrix MeasureTheory ProbabilityTheory Filter Polynomial Asymptotics Paper002 Paper002.Moment
open scoped Topology
namespace GramCov.FirCooling

-- main.tex:314-315,358-365. The single source ratio already forces the original information scale to infinity.
theorem information_infty_of_combined_ratio {ι : Type*} (l : Filter ι)
    (L V M : ι→ℝ) (hL : ∀i,0<L i) (hV : ∀i,0≤V i)
    (hratio : Tendsto (fun i=>(V i+Real.log (Real.exp 1+(M i)^2))/L i) l (𝓝 0)) :
    Tendsto L l atTop := by
  have hlog (i : ι) : 1≤Real.log (Real.exp 1+(M i)^2):=by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (sq_nonneg _))
  apply tendsto_atTop.2
  intro B
  let D:=max 1 B+1
  have hD : 0<D:=by dsimp [D];linarith [le_max_left (1:ℝ) B]
  filter_upwards [hratio.eventually (eventually_lt_nhds (one_div_pos.mpr hD))] with i hi
  have hh : V i+Real.log (Real.exp 1+(M i)^2)<(1/D)*L i:=(div_lt_iff₀ (hL i)).mp hi
  have hh' : D*(V i+Real.log (Real.exp 1+(M i)^2))<L i:=by
    have :=mul_lt_mul_of_pos_left hh hD
    simpa only [←mul_assoc,mul_one_div_cancel hD.ne',one_mul] using this
  have hBD : B<D:=by dsimp [D];linarith [le_max_right (1:ℝ) B]
  nlinarith [hlog i,hV i]
end GramCov.FirCooling
