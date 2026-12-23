import Paper.B2Geometry
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Module.LinearMap.End

set_option autoImplicit false
namespace GramCov.SourceWeak
open Polynomial Matrix Module
open scoped BigOperators MatrixOrder

/-- Actual covariance whitening from a positive definite covariance, with no chosen white matrix input. -/
theorem exists_covariance_whitening (m : ℕ) (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosDef) :
    ∃ W : Matrix (Fin m) (Fin m) ℝ, IsUnit W ∧ W*Q*Wᵀ=1 := by
  let S := CFC.sqrt Q
  have hS : S.PosDef := hQ.posDef_sqrt
  have hSi : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hsquare : S*S=Q := CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  have ht : (S⁻¹)ᵀ=S⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.inv.isHermitian.eq
  refine ⟨S⁻¹,hS.inv.isUnit,?_⟩
  rw [ht,← hsquare]
  calc S⁻¹*(S*S)*S⁻¹=(S⁻¹*S)*S*S⁻¹ := by simp only [Matrix.mul_assoc]
       _=1 := by rw [Matrix.nonsing_inv_mul S hSi,Matrix.one_mul,Matrix.mul_nonsing_inv S hSi]

/-- First source decomposition identity in an actual polynomial shift module. -/
theorem factor_feedback_identity {E : Type*} [AddCommGroup E] [Module ℝ[X] E]
    (D Ac Bc : ℝ[X]) (Y U w : E)
    (hplant : (1+D*Ac) • Y=(D*Bc) • U+w) :
    D • (Bc • U-Ac • Y)=Y-w := by
  have hY : Y=(D*Bc) • U+w-(D*Ac) • Y :=
    eq_sub_iff_add_eq.mpr (by simpa only [add_smul,one_smul] using hplant)
  simp only [smul_sub,smul_smul]
  calc (D*Bc) • U-(D*Ac) • Y=((D*Bc) • U+w-(D*Ac) • Y)-w := by abel
       _=Y-w := by rw [← hY]

/-- The genuine strong projection separates into inverse-Bc noise lags and the q filter. -/
theorem strong_filter_identity {E : Type*} [AddCommGroup E] [Module ℝ[X] E]
    (D Ac Bc dA dB N : ℝ[X]) (Y U w : E)
    (hplant : (1+D*Ac) • Y=(D*Bc) • U+w)
    (hnum : Bc*dA-Ac*dB=N) :
    Bc • (-(dA • Y)+dB • U)=
      (dB-D*N) • (Bc • U-Ac • Y)-N • w := by
  let q := Bc • U-Ac • Y
  have hDq : D • q=Y-w := factor_feedback_identity D Ac Bc Y U w hplant
  have hY : Y=D • q+w := (eq_sub_iff_add_eq.mp hDq).symm
  have hh := sub_eq_iff_eq_add.mp hnum
  have hA : Bc*dA=Ac*dB+N := by simpa only [add_comm] using hh
  calc Bc • (-(dA • Y)+dB • U)= -((Bc*dA) • Y)+(Bc*dB) • U := by
         simp only [smul_add,smul_neg,smul_smul]
       _=dB • q-N • Y := by
         dsimp only [q]
         rw [hA,add_smul]
         simp only [smul_sub,smul_smul]
         rw [mul_comm dB Bc,mul_comm dB Ac]
         abel
       _=(dB-D*N) • q-N • w := by
         rw [hY,smul_add,smul_smul,sub_smul,mul_comm N D]
         abel

abbrev Signal := ℤ → ℝ
noncomputable def backwardShift : Module.End ℝ Signal where
  toFun x n := x (n-1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def polynomialFilter : ℝ[X] →ₐ[ℝ] Module.End ℝ Signal :=
  Polynomial.aeval backwardShift

theorem polynomial_filter_X (x : Signal) (n : ℤ) :
    polynomialFilter X x n=x (n-1) := by
  simp [polynomialFilter,backwardShift]

theorem polynomial_filter_composition (P Q : ℝ[X]) (x : Signal) :
    polynomialFilter (P*Q) x=polynomialFilter P (polynomialFilter Q x) := by
  rw [map_mul]
  rfl


noncomputable def signalPolynomialModule : Module ℝ[X] Signal :=
  Module.compHom Signal polynomialFilter.toRingHom

theorem polynomial_filter_feedback_identity (D Ac Bc : ℝ[X]) (Y U w : Signal)
    (hplant : polynomialFilter (1+D*Ac) Y=polynomialFilter (D*Bc) U+w) :
    polynomialFilter D (polynomialFilter Bc U-polynomialFilter Ac Y)=Y-w := by
  letI := signalPolynomialModule
  exact factor_feedback_identity D Ac Bc Y U w hplant

theorem polynomial_filter_strong_identity (D Ac Bc dA dB N : ℝ[X]) (Y U w : Signal)
    (hplant : polynomialFilter (1+D*Ac) Y=polynomialFilter (D*Bc) U+w)
    (hnum : Bc*dA-Ac*dB=N) :
    polynomialFilter Bc (-(polynomialFilter dA Y)+polynomialFilter dB U)=
      polynomialFilter (dB-D*N) (polynomialFilter Bc U-polynomialFilter Ac Y)-polynomialFilter N w := by
  letI := signalPolynomialModule
  exact strong_filter_identity D Ac Bc dA dB N Y U w hplant hnum

theorem backward_shift_power (j : ℕ) (x : Signal) (n : ℤ) :
    (backwardShift^j) x n=x (n-(j:ℤ)) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ']
    change (backwardShift^j) x (n-1)=x (n-((j+1:ℕ):ℤ))
    rw [ih]
    congr 1
    push_cast
    ring

theorem polynomial_filter_ofFn (r : ℕ) (a : Fin r → ℝ) (x : Signal) (n : ℤ) :
    polynomialFilter (Polynomial.ofFn r a) x n=∑ i : Fin r,a i*x (n-(i.val:ℤ)) := by
  rw [Polynomial.ofFn_eq_sum_monomial]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial,polynomialFilter,map_sum,map_mul,
    Polynomial.aeval_C,Polynomial.aeval_X_pow,LinearMap.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  change a i*((backwardShift^i.val) x n)=_
  rw [backward_shift_power]


noncomputable def signalRegressor (p q : ℕ) (Y U : Signal) (n : ℤ) : Fin p ⊕ Fin q → ℝ :=
  Sum.elim (fun i => Y (n-(i.val:ℤ)-1)) (fun j => U (n-(j.val:ℤ)))

theorem physical_regressor_filter_pairing (p q : ℕ) (Y U : Signal)
    (x : (Fin p → ℝ) × (Fin q → ℝ)) (n : ℤ) :
    signedParameterEquiv p q x ⬝ᵥ signalRegressor p q Y U n=
      (-(polynomialFilter (outputIncrement p x.1) Y)+polynomialFilter (Polynomial.ofFn q x.2) U) n := by
  change signedParameterEquiv p q x ⬝ᵥ signalRegressor p q Y U n=
    -(polynomialFilter (outputIncrement p x.1) Y n)+polynomialFilter (Polynomial.ofFn q x.2) U n
  rw [outputIncrement,polynomial_filter_composition,polynomial_filter_X,
    polynomial_filter_ofFn,polynomial_filter_ofFn]
  rw [dotProduct,Fintype.sum_sum_type]
  change (∑ i : Fin p,(-x.1 i)*Y (n-(i.val:ℤ)-1))+
    (∑ j : Fin q,x.2 j*U (n-(j.val:ℤ)))=
    -(∑ i : Fin p,x.1 i*Y ((n-1)-(i.val:ℤ)))+
    (∑ j : Fin q,x.2 j*U (n-(j.val:ℤ)))
  apply congrArg (fun z : ℝ => z+(∑ j : Fin q,x.2 j*U (n-(j.val:ℤ))))
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have ht : (n-1)-(i.val:ℤ)=n-(i.val:ℤ)-1 := by ring
  rw [ht]
  ring

noncomputable def plantHistoryResidual (D Ac Bc : ℝ[X]) (Y U w : Signal) : Signal :=
  polynomialFilter (1+D*Ac) Y-polynomialFilter (D*Bc) U-w

/-- No plant equation is imposed at negative times; its true residual is retained. -/
theorem polynomial_feedback_with_history_residual (D Ac Bc : ℝ[X]) (Y U w : Signal) :
    polynomialFilter D (polynomialFilter Bc U-polynomialFilter Ac Y)=
      Y-w-plantHistoryResidual D Ac Bc Y U w := by
  have hp : polynomialFilter (1+D*Ac) Y=
      polynomialFilter (D*Bc) U+(w+plantHistoryResidual D Ac Bc Y U w) := by
    dsimp only [plantHistoryResidual]
    abel
  have hh := polynomial_filter_feedback_identity D Ac Bc Y U
    (w+plantHistoryResidual D Ac Bc Y U w) hp
  rw [hh]
  abel

/-- Exact strong filter decomposition before inverting Bc, retaining the initial-history forcing. -/
theorem polynomial_strong_with_history_residual (D Ac Bc dA dB N : ℝ[X]) (Y U w : Signal)
    (hnum : Bc*dA-Ac*dB=N) :
    polynomialFilter Bc (-(polynomialFilter dA Y)+polynomialFilter dB U)=
      polynomialFilter (dB-D*N) (polynomialFilter Bc U-polynomialFilter Ac Y)-
        polynomialFilter N w-polynomialFilter N (plantHistoryResidual D Ac Bc Y U w) := by
  have hp : polynomialFilter (1+D*Ac) Y=
      polynomialFilter (D*Bc) U+(w+plantHistoryResidual D Ac Bc Y U w) := by
    dsimp only [plantHistoryResidual]
    abel
  have hh := polynomial_filter_strong_identity D Ac Bc dA dB N Y U
    (w+plantHistoryResidual D Ac Bc Y U w) hp hnum
  rw [hh,map_add]
  abel

/-- On nonnegative model times the retained history forcing is zero, exactly when the original plant holds. -/
theorem history_residual_zero_at (D Ac Bc : ℝ[X]) (Y U w : Signal) (n : ℤ)
    (hplant : polynomialFilter (1+D*Ac) Y n=polynomialFilter (D*Bc) U n+w n) :
    plantHistoryResidual D Ac Bc Y U w n=0 := by
  dsimp [plantHistoryResidual]
  rw [hplant]
  ring


theorem polynomial_filter_X_power (j : ℕ) (x : Signal) (n : ℤ) :
    polynomialFilter (X^j) x n=x (n-(j:ℤ)) := by
  rw [polynomialFilter,Polynomial.aeval_X_pow]
  exact backward_shift_power j x n

/-- The actual source weak coordinates are q_n,...,q_(n-k), not just an abstract weak block. -/
theorem actual_weak_regressor_lags (p q k : ℕ) (Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q)
    (Y U : Signal) (n : ℤ) (i : Fin (k+1)) :
    ((weakDirectionMatrix p q k Ac Bc)ᵀ*ᵥsignalRegressor p q Y U n) i=
      (polynomialFilter Bc U-polynomialFilter Ac Y) (n-(i.val:ℤ)) := by
  let g : Fin (k+1) → ℝ := fun j => if j=i then 1 else 0
  let x := weakCoefficientMap p q k Ac Bc g
  have hs : signedParameterEquiv p q x=fun a => weakDirectionMatrix p q k Ac Bc a i := by
    funext a
    cases a <;> simp [x,g,signedParameterEquiv,weakCoefficientMap,weakDirectionMatrix,ofFn_coordinate_basis]
  have hr := physical_regressor_filter_pairing p q Y U x n
  have he := weak_coefficient_realizes p q k Ac Bc hAc hA hB g
  have hg : Polynomial.ofFn (k+1) g=X^i.val := ofFn_coordinate_basis (k+1) i
  rw [hg] at he
  change (fun a => weakDirectionMatrix p q k Ac Bc a i) ⬝ᵥ signalRegressor p q Y U n=_
  rw [← hs,hr,he.1,he.2]
  have hshift (P : ℝ[X]) (v : Signal) :
      polynomialFilter (P*X^i.val) v n=polynomialFilter P v (n-(i.val:ℤ)) := by
    rw [mul_comm P (X^i.val),polynomial_filter_composition,polynomial_filter_X_power]
  change -(polynomialFilter (Ac*X^i.val) Y n)+polynomialFilter (Bc*X^i.val) U n=_
  rw [hshift,hshift]
  change -(polynomialFilter Ac Y (n-(i.val:ℤ)))+polynomialFilter Bc U (n-(i.val:ℤ))=
    polynomialFilter Bc U (n-(i.val:ℤ))-polynomialFilter Ac Y (n-(i.val:ℤ))
  ring

/-- Canonical source strong directions give the explicit q filter and noise lag numerator,
    while retaining the negative-time initial-history residual. -/
theorem canonical_strong_filter_with_history (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (Y U w : Signal) (β : Fin m → ℝ) :
    polynomialFilter Bc (fun n => signedParameterEquiv p q (S β) ⬝ᵥsignalRegressor p q Y U n)=
      polynomialFilter (Polynomial.ofFn q (S β).2-D*(X*Polynomial.ofFn m β))
        (polynomialFilter Bc U-polynomialFilter Ac Y)-
      polynomialFilter (X*Polynomial.ofFn m β) w-
      polynomialFilter (X*Polynomial.ofFn m β) (plantHistoryResidual D Ac Bc Y U w) := by
  have hs : (fun n => signedParameterEquiv p q (S β) ⬝ᵥsignalRegressor p q Y U n)=
      -(polynomialFilter (outputIncrement p (S β).1) Y)+polynomialFilter (Polynomial.ofFn q (S β).2) U := by
    funext n
    exact physical_regressor_filter_pairing p q Y U (S β) n
  rw [hs]
  exact polynomial_strong_with_history_residual D Ac Bc (outputIncrement p (S β).1)
    (Polynomial.ofFn q (S β).2) (X*Polynomial.ofFn m β) Y U w
    (canonical_strong_numerator p q m k Ac Bc hAc hA hB hsize S hS β)

end GramCov.SourceWeak
