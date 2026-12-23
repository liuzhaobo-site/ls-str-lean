import Paper.SourceComparisonEvent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
set_option autoImplicit false
open Real Filter
open scoped Topology
namespace GramCov.Nonexit

/-- The original entry ratio, including log(H/L), makes the genuine A4 score failure as small as prescribed, uniformly in the initial condition number. -/
theorem original_entry_score_tail_threshold (s Q K η : ℝ) (hs : 2<s)
    (hQ : 0≤Q) (hK : 0≤K) (hη : 0<η) :
    ∃Lstar : ℝ,1≤Lstar ∧ ∀L H : ℝ,Lstar≤L→L≤H→Real.log (H/L)/L≤1→
      Q*K^(s/2)*(L^(1-s/2)+(1+Real.log (1+H/L))*L^(-(s/2)))≤η := by
  have hexp:0<s/2-1:=by linarith
  have ht:= (tendsto_rpow_neg_atTop hexp).const_mul (Q*K^(s/2)*(3+Real.log 2))
  have he : ∀ᶠL : ℝ in atTop,Q*K^(s/2)*(3+Real.log 2)*L^(-(s/2-1))<η:=by
    exact (tendsto_order.mp ht).2 η (by simpa using hη)
  obtain ⟨A,hA⟩:=eventually_atTop.mp he
  refine ⟨max 1 A,le_max_left _ _,?_⟩
  intro L H hLstar hHL hlog
  have hL:1≤L:=(le_max_left _ _).trans hLstar
  have hLp:0<L:=zero_lt_one.trans_le hL
  have hratio:1≤H/L:=(one_le_div hLp).mpr hHL
  have hratioP:0<H/L:=zero_lt_one.trans_le hratio
  have hlogHL:Real.log (H/L)≤L:=(div_le_one hLp).mp hlog
  have hlogplus:Real.log (1+H/L)≤Real.log 2+Real.log (H/L):=by
    calc
      _≤Real.log (2*(H/L)):=Real.log_le_log (by positivity) (by linarith)
      _=_:=Real.log_mul (by norm_num) hratioP.ne'
  have hlog2:0≤Real.log (2:ℝ):=Real.log_nonneg (by norm_num)
  have hb:1+Real.log (1+H/L)≤(2+Real.log 2)*L:=by nlinarith only [hlogplus,hlogHL,hlog2,hL]
  have hp: L^(-(s/2))*L=L^(1-s/2):=by
    rw [←Real.rpow_add_one hLp.ne']
    congr 1
    ring
  have hinside:L^(1-s/2)+(1+Real.log (1+H/L))*L^(-(s/2))≤(3+Real.log 2)*L^(1-s/2):=by
    have hh:=mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hLp.le (-(s/2)))
    calc
      _≤L^(1-s/2)+((2+Real.log 2)*L)*L^(-(s/2)):=add_le_add_left hh _
      _=(3+Real.log 2)*L^(1-s/2):=by
        calc
          _=L^(1-s/2)+(2+Real.log 2)*(L^(-(s/2))*L):=by ring
          _=_:=by rw [hp];ring
  have hmul:=mul_le_mul_of_nonneg_left hinside (mul_nonneg hQ (Real.rpow_nonneg hK (s/2)))
  have hsmall:=hA L ((le_max_right _ _).trans hLstar)
  have hexpeq : -(s/2-1)=1-s/2:=by ring
  rw [hexpeq] at hsmall
  exact hmul.trans (by nlinarith only [hsmall])

end GramCov.Nonexit
