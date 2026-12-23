import Paper.SlowBudget

set_option autoImplicit false
set_option maxHeartbeats 2000000
open Real Filter
open scoped Topology
namespace GramCov.LocalEnergy

theorem original_entry_single_budget_zero {ι : Type*} (l : Filter ι) (L H V M : ι→ℝ) (Rslow : ℝ→ℝ)
    (hL : Tendsto L l atTop) (hR : Tendsto (fun x=>Rslow x/x) atTop (𝓝 0))
    (hRn : ∀x,0≤Rslow x)
    (hentry : Tendsto (fun i=>(V i+M i+1+Real.log (1+H i/L i))/L i) l (𝓝 0))
    (hV : ∀ᶠi in l,0≤V i) (hM : ∀ᶠi in l,0≤M i) (hHL : ∀ᶠi in l,L i≤H i) :
    Tendsto (fun i=>(1+V i+M i+Rslow (L i)+Real.log (H i/L i))/L i) l (𝓝 0) := by
  have hr:=hR.comp hL
  have hup:=hentry.add hr
  simp only [zero_add,Function.comp_apply] at hup
  apply squeeze_zero' _ _ hup
  · filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ)),hV,hM,hHL] with i hLp hVp hMp hLH
    have hlog : 0≤Real.log (H i/L i):=Real.log_nonneg ((le_div_iff₀ hLp).mpr (by linarith))
    exact div_nonneg (by linarith only [hVp,hMp,hRn (L i),hlog]) hLp.le
  · filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ)),hHL] with i hLp hLH
    have hHp : 0<H i:=hLp.trans_le hLH
    have hlog : Real.log (H i/L i)≤Real.log (1+H i/L i):=
      Real.log_le_log (div_pos hHp hLp) (by linarith)
    have hd:=div_le_div_of_nonneg_right hlog hLp.le
    have he : (1+V i+M i+Rslow (L i)+Real.log (H i/L i))/L i=
        (V i+M i+1)/L i+Rslow (L i)/L i+Real.log (H i/L i)/L i:=by ring
    rw [he]
    convert add_le_add_left hd ((V i+M i+1)/L i+Rslow (L i)/L i) using 1 <;> ring

end GramCov.LocalEnergy
