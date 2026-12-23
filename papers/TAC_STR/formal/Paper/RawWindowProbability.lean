import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
set_option autoImplicit false
namespace GramCov.RawWindowCheck
open scoped BigOperators
noncomputable def noiseValue (i : Fin 3) : ℝ := if i=0 then 0 else if i=1 then Real.sqrt (25/3) else -Real.sqrt (25/3)
noncomputable def noiseMass (i : Fin 3) : ℝ := if i=0 then 22/25 else 3/50
-- This finite probability table only refutes a proposed stronger19/24 raw-window bound; the source3/4 bound remains valid.
theorem finite_noise_table :
    (∀i,0≤noiseMass i) ∧ (∑i : Fin 3,noiseMass i)=1 ∧
    (∑i : Fin 3,noiseMass i*noiseValue i)=0 ∧
    (∑i : Fin 3,noiseMass i*(noiseValue i)^2)=1 ∧
    (∑i : Fin 3,∑j : Fin 3,if (noiseValue i)^2+(noiseValue j)^2≤8 then noiseMass i*noiseMass j else 0)=484/625 ∧
    (484/625:ℝ)<19/24 ∧ (3/4:ℝ)<484/625 := by
  have hs : (Real.sqrt (25/3:ℝ))^2=25/3 := Real.sq_sqrt (by norm_num)
  have hsdiv : (Real.sqrt (25:ℝ)/Real.sqrt (3:ℝ))^2=25/3 := by
    rw [←Real.sqrt_div (by norm_num : (0:ℝ)≤25) (3:ℝ)]
    exact hs
  refine ⟨?_,?_,?_,?_,?_,by norm_num,by norm_num⟩
  · intro i
    fin_cases i <;> norm_num [noiseMass]
  · norm_num [Fin.sum_univ_succ,noiseMass]
  · simp [Fin.sum_univ_succ,noiseMass,noiseValue]
  · norm_num [Fin.sum_univ_succ,noiseMass,noiseValue,hs,-Real.sqrt_div]
    norm_num [hsdiv]
  · norm_num [Fin.sum_univ_succ,noiseMass,noiseValue,hs,-Real.sqrt_div]
    norm_num [hsdiv]
end GramCov.RawWindowCheck
