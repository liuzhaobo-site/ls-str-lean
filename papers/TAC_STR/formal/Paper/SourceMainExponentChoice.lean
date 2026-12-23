import Paper.BurstTerminalScales
set_option autoImplicit false
open Real
namespace GramCov.GlobalActual

-- main.tex355: all proof exponents are chosen internally under the original nu>2.
theorem source_main_exponent_choice (ν : ℝ) (hν : 2<ν) :
    ∃s γ γ₁ : ℝ,2<s ∧ s<ν ∧ s<3 ∧ 2/ν<γ ∧ γ<1 ∧
      1<γ*s/2 ∧ (1+γ)/2<γ₁ ∧ γ₁<1 := by
  let s:=(2+min ν 3)/2
  have hs : 2<s:=by dsimp [s];have :=lt_min hν (by norm_num : (2:ℝ)<3);linarith
  have hsmin : s<min ν 3:=by dsimp [s];have :=lt_min hν (by norm_num : (2:ℝ)<3);linarith
  have hsν : s<ν:=hsmin.trans_le (min_le_left _ _)
  have hs3 : s<3:=hsmin.trans_le (min_le_right _ _)
  have hs0 : 0<s:=by linarith
  have hν0 : 0<ν:=by linarith
  have h2s : 2/s<1:=(div_lt_one hs0).mpr hs
  have hνs : 2/ν<2/s:= (div_lt_div_iff₀ hν0 hs0).mpr (by nlinarith)
  let γ:=(2/s+1)/2
  have hγ2s : 2/s<γ:=by dsimp [γ];linarith
  have hγ1 : γ<1:=by dsimp [γ];linarith
  have hγs : 1<γ*s/2:=by
    have hh:=(div_lt_iff₀ hs0).mp hγ2s
    linarith
  let γ₁:=((1+γ)/2+1)/2
  have hγ₁ : (1+γ)/2<γ₁:=by dsimp [γ₁];linarith
  have hγ₁1 : γ₁<1:=by dsimp [γ₁];linarith
  exact ⟨s,γ,γ₁,hs,hsν,hs3,hνs.trans hγ2s,hγ1,hγs,hγ₁,hγ₁1⟩

end GramCov.GlobalActual
