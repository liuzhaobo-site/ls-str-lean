import Paper.SourceFirCoolingProbability
set_option autoImplicit false
open Real Filter
open scoped Topology
namespace GramCov.FirCooling

theorem cooling_horizon_linear_log_bound (q : ℕ) (CB M : ℝ) (hCB : 0≤CB) :
    ((q+⌈CB*Real.log (Real.exp 1+M^2)⌉₊:ℕ):ℝ)≤(q:ℝ)+1+CB*Real.log (Real.exp 1+M^2) := by
  have hlog : 0≤Real.log (Real.exp 1+M^2):=Real.log_nonneg (by
    have hh:=Real.one_le_exp (by norm_num : (0:ℝ)≤1)
    nlinarith only [hh,sq_nonneg M])
  have hh:=(Nat.ceil_lt_add_one (mul_nonneg hCB hlog)).le
  push_cast
  linarith

theorem cooling_energy_ratio_zero {ι : Type*} (l : Filter ι) (q : ℕ) (CB κ : ℝ)
    (hCB : 0≤CB) (hκ : 0≤κ) (L V M : ι→ℝ) (hL : ∀i,0<L i) (hV : ∀i,0≤V i)
    (hLinfty : Tendsto L l atTop)
    (hVr : Tendsto (fun i=>V i/L i) l (nhds 0))
    (hMr : Tendsto (fun i=>Real.log (Real.exp 1+(M i)^2)/L i) l (nhds 0)) :
    Tendsto (fun i=>(V i+κ*((q+⌈CB*Real.log (Real.exp 1+(M i)^2)⌉₊:ℕ):ℝ))/L i) l (nhds 0) := by
  have hInv : Tendsto (fun i=>(L i)⁻¹) l (nhds 0):=tendsto_inv_atTop_zero.comp hLinfty
  have hConst : Tendsto (fun i=>κ*((q:ℝ)+1)/L i) l (nhds 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using hInv.const_mul (κ*((q:ℝ)+1))
  have hLog : Tendsto (fun i=>κ*CB*(Real.log (Real.exp 1+(M i)^2)/L i)) l (nhds 0):=by
    simpa only [mul_zero] using hMr.const_mul (κ*CB)
  have hUpper : Tendsto (fun i=>V i/L i+κ*((q:ℝ)+1)/L i+κ*CB*(Real.log (Real.exp 1+(M i)^2)/L i)) l (nhds 0):=by
    simpa only [zero_add] using (hVr.add hConst).add hLog
  apply squeeze_zero' (Filter.Eventually.of_forall (fun i=>div_nonneg (add_nonneg (hV i) (mul_nonneg hκ (Nat.cast_nonneg _))) (hL i).le)) _ hUpper
  apply Filter.Eventually.of_forall
  intro i
  have hh:=mul_le_mul_of_nonneg_left (cooling_horizon_linear_log_bound q CB (M i) hCB) hκ
  have hh':=(div_le_div_of_nonneg_right (add_le_add_left hh (V i)) (hL i).le)
  exact hh'.trans_eq (by ring)
end GramCov.FirCooling
