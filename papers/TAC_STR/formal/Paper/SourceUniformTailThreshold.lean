import Paper.SourceUniformComparisonRemainder
set_option autoImplicit false
namespace GramCov.RecordMeasure

theorem comparison_tail_uniform_threshold (C ε η : ℝ) (hC : 0≤C) (hε : 0<ε) (hη : 0<η) :
    ∃Lstar : ℝ,1≤Lstar ∧ ∀L D : ℝ,Lstar≤L→D≤L→C*(D+1)/(ε*L^2)≤η := by
  refine ⟨max 1 (2*C/(ε*η)),le_max_left _ _,?_⟩
  intro L D hLL hDL
  have hL : 1≤L:=(le_max_left _ _).trans hLL
  have hLp : 0<L:=zero_lt_one.trans_le hL
  have hBound : 2*C≤η*(ε*L):=by
    have hh:=((div_le_iff₀ (mul_pos hε hη)).mp ((le_max_right _ _).trans hLL))
    nlinarith only [hh]
  calc
    C*(D+1)/(ε*L^2)≤C*(2*L)/(ε*L^2):=div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hDL,hL]) hC) (by positivity)
    _=2*C/(ε*L):=by field_simp
    _≤η:=(div_le_iff₀ (mul_pos hε hLp)).mpr hBound

end GramCov.RecordMeasure
