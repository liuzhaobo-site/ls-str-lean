import Paper.SourceFirFailureLimit
import Paper.BurstFirOriginal
import Paper.BurstVaryingEnergy
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Real Matrix MeasureTheory ProbabilityTheory Filter Polynomial Asymptotics Paper002 Paper002.Moment
open scoped Topology BigOperators ProbabilityTheory ENNReal
namespace GramCov.FirCooling
open Paper002.Moment.BurstWindow

theorem fir_cooling_failure_of_combined_ratio {ι : Type*} (l : Filter ι) (q : ℕ) (CB κ δ C s : ℝ)
    (hCB : 0≤CB) (hκ : 0≤κ) (hδ : 0<δ) (hs : 2<s)
    (L V M : ι→ℝ) (hL : ∀i,0<L i) (hV : ∀i,0≤V i)
    (hratio : Tendsto (fun i=>(V i+Real.log (Real.exp 1+(M i)^2))/L i) l (𝓝 0)) :
    Tendsto (fun i=>32*(V i+κ*((q+⌈CB*Real.log (Real.exp 1+(M i)^2)⌉₊:ℕ):ℝ))/(δ^2*L i)+
      C*(L i)^(-(s-2)/4)) l (𝓝 0) := by
  have hlog (i : ι) : 1≤Real.log (Real.exp 1+(M i)^2):=by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (sq_nonneg _))
  have hVr : Tendsto (fun i=>V i/L i) l (𝓝 0):=by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun i=>div_nonneg (hV i) (hL i).le)) _ hratio
    exact Filter.Eventually.of_forall (fun i=>div_le_div_of_nonneg_right (by linarith [hlog i]) (hL i).le)
  have hMr : Tendsto (fun i=>Real.log (Real.exp 1+(M i)^2)/L i) l (𝓝 0):=by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun i=>div_nonneg (by linarith [hlog i]) (hL i).le)) _ hratio
    exact Filter.Eventually.of_forall (fun i=>div_le_div_of_nonneg_right (le_add_of_nonneg_left (hV i)) (hL i).le)
  have hLinfty : Tendsto L l atTop:=by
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
  exact fir_cooling_nonexit_failure_zero l q CB κ δ C s hCB hκ hδ hs L V M hL hV hLinfty hVr hMr

theorem smallest_eigenvalue_positive {d : ℕ} (hd : 0<d) (A : GramCov.RLS.Mat d)
    (hA : A.IsHermitian) (hP : A.PosDef) : 0<smallestEigenvalue hd A hA := by
  unfold smallestEigenvalue
  rw [Finset.lt_inf'_iff]
  intro i hi
  exact hP.eigenvalues_pos i

end GramCov.FirCooling
