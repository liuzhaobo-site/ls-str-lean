import Paper.SourceJointInformation

set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace GramCov.RecordMeasure
open Real Matrix Paper002
open scoped BigOperators

/-- Original prior information absorbs the already derived finite Gram and covariance remainders with a fixed positive comparison coefficient. -/
theorem information_prior_absorption (a C cs cw : ℝ) (ha : 0<a) (hC : 0<C)
    (hcs : 0<cs) (hcw : 0<cw) :
    ∃c1 : ℝ,0<c1 ∧ c1≤1/2 ∧ ∀(m0 obs G m q N ell sx wx n L E Er Eq : ℝ),
      0≤G→0≤N→0≤ell→0≤sx→0≤wx→0≤n→0≤L→
      L*n≤m0→a*(m+q)-E*n≤obs→G≤C*m+Er*n→
      cs*N*sx+cw*ell*wx-Eq*n≤q→E+a*Eq+a*Er/C≤L/2→
      c1*(m0+N*sx+G+ell*wx)≤m0+obs := by
  let c1:=min (1/2) (min (a/C) (min (a*cs) (a*cw)))
  have hc1 : 0<c1:=lt_min (by norm_num) (lt_min (div_pos ha hC) (lt_min (mul_pos ha hcs) (mul_pos ha hcw)))
  have hc10 : c1≤1/2:=min_le_left _ _
  have hc1r : c1≤a/C:=(min_le_right _ _).trans (min_le_left _ _)
  have hc1s : c1≤a*cs:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc1w : c1≤a*cw:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c1,hc1,hc10,?_⟩
  intro m0 obs G m q N ell sx wx n L E Er Eq hG hN hell hsx hwx hn hL hprior hobs href hq hsmall
  have hm0 : 0≤m0:=(mul_nonneg hL hn).trans hprior
  have hr:=mul_le_mul_of_nonneg_left href (div_nonneg ha.le hC.le)
  have hqq:=mul_le_mul_of_nonneg_left hq ha.le
  have hr' : (a/C)*G≤a*m+(a*Er/C)*n:=by
    apply hr.trans_eq
    field_simp
  have ht : (a/C)*G+a*cs*N*sx+a*cw*ell*wx≤obs+(E+a*Eq+a*Er/C)*n:=by
    nlinarith only [hr',hqq,hobs]
  have hR:=mul_le_mul_of_nonneg_right hsmall hn
  have hGr:=mul_le_mul_of_nonneg_right hc1r hG
  have hSs:=mul_le_mul_of_nonneg_right hc1s (mul_nonneg hN hsx)
  have hWw:=mul_le_mul_of_nonneg_right hc1w (mul_nonneg hell hwx)
  have hPr:=mul_le_mul_of_nonneg_right hc10 hm0
  nlinarith only [ht,hR,hprior,hGr,hSs,hWw,hPr]

end GramCov.RecordMeasure
