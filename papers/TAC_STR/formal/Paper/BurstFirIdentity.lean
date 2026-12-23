import Paper.BurstFirLimit
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

theorem source_fir_coordinate_identity (q : ℕ) :
    GramCov.LocalEnergy.sourceCoordinateMatrix 0 q 0 q 0 1
      (0 : (Fin 0→ℝ) →ₗ[ℝ] ((Fin 0→ℝ)×(Fin (q+1)→ℝ))) (1:GramCov.RLS.Mat 0)=
        (1:Mat (0+(q+1))) := by
  ext a j
  induction a using Fin.addCases with
  | left a=>exact Fin.elim0 a
  | right a=>
    induction j using Fin.addCases with
    | left j=>exact Fin.elim0 j
    | right j=>
      rw [GramCov.LocalEnergy.source_coordinate_weak_columns]
      simp only [GramCov.LocalEnergy.weakAppendMatrix,finSumFinEquiv_symm_apply_natAdd,
        GramCov.SourceWeak.weakDirectionMatrix,Sum.elim_inr,one_mul,Polynomial.coeff_X_pow,Matrix.one_apply]
      congr 1
      apply propext
      simp only [Fin.ext_iff,Fin.coe_natAdd,Nat.zero_add]

end Paper002.Moment.BurstWindow
