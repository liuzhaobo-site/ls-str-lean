import Paper.SourceUniformRecordCapture
set_option autoImplicit false
open Real Filter
open scoped Topology
namespace GramCov.Nonexit

theorem original_entry_ratio_supplies_comparison (Rslow : ℝ→ℝ)
    (hR : Tendsto (fun L=>Rslow L/L) atTop (nhds 0)) (ζ : ℝ) (hζ : 0<ζ) :
    ∃Lstar : ℝ,1≤Lstar ∧ ∀L H V A M : ℝ,Lstar≤L→L≤H→M≤A→
      (V+A+1+Real.log (1+H/L))/L≤ζ/2→
      (1+V+M+Rslow L+Real.log (H/L))/L≤ζ := by
  have he:∀ᶠL : ℝ in atTop,Rslow L/L<ζ/2:=
    (tendsto_order.mp hR).2 (ζ/2) (by linarith)
  obtain ⟨L0,hL0⟩:=eventually_atTop.mp he
  refine ⟨max 1 L0,le_max_left _ _,?_⟩
  intro L H V A M hLL hHL hMA hSmall
  have hL:0<L:=zero_lt_one.trans_le ((le_max_left _ _).trans hLL)
  have hRatio : 0<H/L:=div_pos (hL.trans_le hHL) hL
  have hLog:Real.log (H/L)≤Real.log (1+H/L):=Real.log_le_log hRatio (by linarith)
  have hNumer : 1+V+M+Rslow L+Real.log (H/L)≤V+A+1+Real.log (1+H/L)+Rslow L:=by linarith only [hLog,hMA]
  have hBound:=div_le_div_of_nonneg_right hNumer hL.le
  have hSlow:=hL0 L ((le_max_right _ _).trans hLL)
  calc
    (1+V+M+Rslow L+Real.log (H/L))/L≤(V+A+1+Real.log (1+H/L)+Rslow L)/L:=hBound
    _=(V+A+1+Real.log (1+H/L))/L+Rslow L/L:=by ring
    _≤ζ:=by linarith only [hSmall,hSlow]

end GramCov.Nonexit
