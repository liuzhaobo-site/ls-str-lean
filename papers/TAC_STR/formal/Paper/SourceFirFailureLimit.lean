import Paper.SourceCoolingLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
set_option autoImplicit false
open Real Filter
open scoped Topology
namespace GramCov.FirCooling

theorem fir_cooling_nonexit_failure_zero {ι : Type*} (l : Filter ι) (q : ℕ) (CB κ δ C s : ℝ)
    (hCB : 0≤CB) (hκ : 0≤κ) (hδ : 0<δ) (hs : 2<s)
    (L V M : ι→ℝ) (hL : ∀i,0<L i) (hV : ∀i,0≤V i) (hLinfty : Tendsto L l atTop)
    (hVr : Tendsto (fun i=>V i/L i) l (nhds 0))
    (hMr : Tendsto (fun i=>Real.log (Real.exp 1+(M i)^2)/L i) l (nhds 0)) :
    Tendsto (fun i=>32*(V i+κ*((q+⌈CB*Real.log (Real.exp 1+(M i)^2)⌉₊:ℕ):ℝ))/(δ^2*L i)+
      C*(L i)^(-(s-2)/4)) l (nhds 0) := by
  have hc:=cooling_energy_ratio_zero l q CB κ hCB hκ L V M hL hV hLinfty hVr hMr
  have hcool : Tendsto (fun i=>(32/δ^2)*((V i+κ*((q+⌈CB*Real.log (Real.exp 1+(M i)^2)⌉₊:ℕ):ℝ))/L i)) l (nhds 0):=by
    simpa only [mul_zero] using hc.const_mul (32/δ^2)
  have hp:= (tendsto_rpow_neg_atTop (by linarith : 0<(s-2)/4)).comp hLinfty
  have hnoise : Tendsto (fun i=>C*(L i)^(-(s-2)/4)) l (nhds 0):=by
    simpa only [mul_zero,neg_div] using hp.const_mul C
  have heq (i : ι) : 32*(V i+κ*((q+⌈CB*Real.log (Real.exp 1+(M i)^2)⌉₊:ℕ):ℝ))/(δ^2*L i)=
      (32/δ^2)*((V i+κ*((q+⌈CB*Real.log (Real.exp 1+(M i)^2)⌉₊:ℕ):ℝ))/L i):=by ring
  simp_rw [heq]
  simpa only [zero_add] using hcool.add hnoise
end GramCov.FirCooling
