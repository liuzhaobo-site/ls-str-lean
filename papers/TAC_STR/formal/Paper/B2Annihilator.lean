import Paper.B2StableInverse
import Paper.B2Neighborhood
import Paper.EuclideanOperator
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

set_option autoImplicit false
namespace GramCov.SourceWeak
open Polynomial Matrix MeasureTheory
open scoped BigOperators

/-- The actual two-equation elimination, before taking lags or deleting history terms. -/
theorem frozen_annihilator_elimination {E : Type*} [AddCommGroup E] [Module ℝ[X] E]
    (A B Ah Bh : ℝ[X]) (Y U W R r : E)
    (hplant : A • Y=B • U+W)
    (hce : Bh • U-(Ah-1) • Y=R+r) :
    (A*Bh-B*(Ah-1)) • Y=B • (R+r)+Bh • W ∧
      (A*Bh-B*(Ah-1)) • U=A • (R+r)+(Ah-1) • W := by
  constructor
  · calc
      (A*Bh-B*(Ah-1)) • Y=Bh • (A • Y)-B • ((Ah-1) • Y) := by
        rw [sub_smul,smul_smul,smul_smul,mul_comm Bh A]
      _=B • (Bh • U-(Ah-1) • Y)+Bh • W := by
        rw [hplant,smul_add,smul_sub]
        simp only [smul_smul]
        rw [mul_comm Bh B]
        abel
      _=B • (R+r)+Bh • W := by rw [hce]
  · calc
      (A*Bh-B*(Ah-1)) • U=A • (Bh • U)-(Ah-1) • (B • U) := by
        rw [sub_smul,smul_smul,smul_smul,mul_comm (Ah-1) B]
      _=A • (Bh • U)-(Ah-1) • (A • Y-W) := by rw [eq_sub_of_add_eq hplant.symm]
      _=A • (Bh • U-(Ah-1) • Y)+(Ah-1) • W := by
        rw [smul_sub,smul_sub]
        simp only [smul_smul]
        rw [mul_comm (Ah-1) A]
        abel
      _=A • (R+r)+(Ah-1) • W := by rw [hce]

noncomputable def originalPlantResidual (A B : ℝ[X]) (Y U W : Signal) : Signal :=
  polynomialFilter A Y-polynomialFilter B U-W

noncomputable def frozenCEResidual (Ah Bh : ℝ[X]) (Y U R : Signal) : Signal :=
  polynomialFilter Bh U-polynomialFilter (Ah-1) Y-R

/-- Actual polynomial shift signals satisfy the elimination with their full, unaltered past residual. -/
theorem actual_frozen_elimination_with_history (A B Ah Bh : ℝ[X]) (Y U W R : Signal) :
    polynomialFilter (A*Bh-B*(Ah-1)) Y=
      polynomialFilter B (R+frozenCEResidual Ah Bh Y U R)+
        polynomialFilter Bh (W+originalPlantResidual A B Y U W) ∧
    polynomialFilter (A*Bh-B*(Ah-1)) U=
      polynomialFilter A (R+frozenCEResidual Ah Bh Y U R)+
        polynomialFilter (Ah-1) (W+originalPlantResidual A B Y U W) := by
  letI := signalPolynomialModule
  apply frozen_annihilator_elimination
  · change polynomialFilter A Y=polynomialFilter B U+(W+originalPlantResidual A B Y U W)
    dsimp only [originalPlantResidual]
    abel
  · change polynomialFilter Bh U-polynomialFilter (Ah-1) Y=R+frozenCEResidual Ah Bh Y U R
    dsimp only [frozenCEResidual]
    abel

/-- A true plant equation on model times makes its retained residual past-supported. -/
theorem original_plant_residual_past (A B : ℝ[X]) (Y U W : Signal)
    (hplant : ∀ n : ℕ,polynomialFilter A Y (n:ℤ)=polynomialFilter B U (n:ℤ)+W (n:ℤ)) :
    ∀ n : ℕ,originalPlantResidual A B Y U W (n:ℤ)=0 := by
  intro n
  change polynomialFilter A Y (n:ℤ)-polynomialFilter B U (n:ℤ)-W (n:ℤ)=0
  rw [hplant n]
  ring

/-- Finite filtering removes a past-supported residual after its actual order, without a negative-time model assumption. -/
theorem past_supported_filter_zero (P : ℝ[X]) (r : Signal)
    (hr : ∀ n : ℕ,r (n:ℤ)=0) (n : ℕ) (hn : P.natDegree≤n) :
    polynomialFilter P r (n:ℤ)=0 := by
  rw [polynomial_filter_coefficients]
  apply Finset.sum_eq_zero
  intro k hk
  have hkn : k≤n := by have := Finset.mem_range.mp hk;omega
  have hidx : (n:ℤ)-(k:ℤ)=((n-k:ℕ):ℤ) := (Int.ofNat_sub hkn).symm
  rw [hidx,hr,mul_zero]

/-- At sufficiently late actual times, both annihilator equations have exactly the original noise terms. -/
theorem actual_frozen_elimination_after_history (A B Ah Bh : ℝ[X]) (Y U W R : Signal)
    (hplant : ∀ n : ℕ,polynomialFilter A Y (n:ℤ)=polynomialFilter B U (n:ℤ)+W (n:ℤ))
    (n : ℕ) (hBh : Bh.natDegree≤n) (hAh : (Ah-1).natDegree≤n) :
    polynomialFilter (A*Bh-B*(Ah-1)) Y (n:ℤ)=
      polynomialFilter B (R+frozenCEResidual Ah Bh Y U R) (n:ℤ)+polynomialFilter Bh W (n:ℤ) ∧
    polynomialFilter (A*Bh-B*(Ah-1)) U (n:ℤ)=
      polynomialFilter A (R+frozenCEResidual Ah Bh Y U R) (n:ℤ)+polynomialFilter (Ah-1) W (n:ℤ) := by
  have hr := original_plant_residual_past A B Y U W hplant
  obtain ⟨hy,hu⟩ := actual_frozen_elimination_with_history A B Ah Bh Y U W R
  constructor
  · have hh := congrFun hy (n:ℤ)
    simp only [map_add,Pi.add_apply] at hh
    rw [past_supported_filter_zero Bh _ hr n hBh,add_zero] at hh
    simpa only [map_add,Pi.add_apply] using hh
  · have hh := congrFun hu (n:ℤ)
    simp only [map_add,Pi.add_apply] at hh
    rw [past_supported_filter_zero (Ah-1) _ hr n hAh,add_zero] at hh
    simpa only [map_add,Pi.add_apply] using hh

/-- The frozen CE discrepancy is the actual difference of physical parameters paired with the original regressor. -/
theorem frozen_ce_physical_difference (p q : ℕ) (A B : ℝ[X])
    (xf xj : (Fin p → ℝ) × (Fin q → ℝ)) (Y U R : Signal) (j : ℤ)
    (hce : polynomialFilter (B+Polynomial.ofFn q xj.2) U j-
      polynomialFilter (A+outputIncrement p xj.1-1) Y j=R j) :
    frozenCEResidual (A+outputIncrement p xf.1) (B+Polynomial.ofFn q xf.2) Y U R j=
      signedParameterEquiv p q (xf-xj) ⬝ᵥsignalRegressor p q Y U j := by
  have hpair (x : (Fin p → ℝ) × (Fin q → ℝ)) := physical_regressor_filter_pairing p q Y U x j
  have hsplit (x : (Fin p → ℝ) × (Fin q → ℝ)) :
      polynomialFilter (B+Polynomial.ofFn q x.2) U j-polynomialFilter (A+outputIncrement p x.1-1) Y j=
      polynomialFilter B U j-polynomialFilter (A-1) Y j+
        (-(polynomialFilter (outputIncrement p x.1) Y j)+polynomialFilter (Polynomial.ofFn q x.2) U j) := by
    have hx : A+outputIncrement p x.1-1=(A-1)+outputIncrement p x.1 := by ring
    rw [hx,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,Pi.add_apply,Pi.add_apply]
    ring
  rw [hsplit xj] at hce
  change polynomialFilter (B+Polynomial.ofFn q xf.2) U j-polynomialFilter (A+outputIncrement p xf.1-1) Y j-R j=_
  have hsig : signedParameterEquiv p q (xf-xj)=signedParameterEquiv p q xf-signedParameterEquiv p q xj := map_sub _ _ _
  rw [hsplit xf,hsig,sub_dotProduct,hpair xf,hpair xj]
  change _=(-(polynomialFilter (outputIncrement p xf.1) Y j)+polynomialFilter (Polynomial.ofFn q xf.2) U j)-
    (-(polynomialFilter (outputIncrement p xj.1) Y j)+polynomialFilter (Polynomial.ofFn q xj.2) U j)
  linarith

/-- Any genuine linear coordinate map, including the constructed Gamma, gives exactly the transformed CE discrepancy. -/
theorem frozen_ce_coordinate_difference {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ℕ) (A B : ℝ[X])
    (T : (ι → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (f e : ι → ℝ) (Y U R : Signal) (j : ℤ)
    (hce : polynomialFilter (B+Polynomial.ofFn q (T e).2) U j-
      polynomialFilter (A+outputIncrement p (T e).1-1) Y j=R j) :
    frozenCEResidual (A+outputIncrement p (T f).1) (B+Polynomial.ofFn q (T f).2) Y U R j=
      (f-e) ⬝ᵥ(((signedParameterEquiv p q).toLinearMap.comp T).toMatrix'ᵀ*ᵥsignalRegressor p q Y U j) := by
  rw [frozen_ce_physical_difference p q A B (T f) (T e) Y U R j hce,← map_sub]
  let L := (signedParameterEquiv p q).toLinearMap.comp T
  change L (f-e) ⬝ᵥsignalRegressor p q Y U j=_
  rw [← LinearMap.toMatrix'_mulVec L (f-e)]
  change (L.toMatrix'*ᵥ(f-e)) ⬝ᵥsignalRegressor p q Y U j=
    (f-e) ⬝ᵥ(L.toMatrix'ᵀ*ᵥsignalRegressor p q Y U j)
  rw [dotProduct_comm (L.toMatrix'*ᵥ(f-e)) (signalRegressor p q Y U j),
    Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,dotProduct_comm]

/-- The actual frozen CE discrepancy uses only the increments inside its original bounded window. -/
theorem frozen_ce_coordinate_window {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ℕ) (A B : ℝ[X])
    (T : (ι → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (e : ℕ → ι → ℝ) (Y U R : Signal) (a j : ℕ) (haj : a≤j)
    (hce : polynomialFilter (B+Polynomial.ofFn q (T (e j)).2) U (j:ℤ)-
      polynomialFilter (A+outputIncrement p (T (e j)).1-1) Y (j:ℤ)=R (j:ℤ)) :
    frozenCEResidual (A+outputIncrement p (T (e a)).1) (B+Polynomial.ofFn q (T (e a)).2) Y U R (j:ℤ)=
      -∑ t ∈ Finset.Ico a j,(e (t+1)-e t) ⬝ᵥ
        (((signedParameterEquiv p q).toLinearMap.comp T).toMatrix'ᵀ*ᵥsignalRegressor p q Y U (j:ℤ)) := by
  rw [frozen_ce_coordinate_difference p q A B T (e a) (e j) Y U R (j:ℤ) hce]
  have hs : (∑ t ∈ Finset.Ico a j,(e (t+1)-e t))=e j-e a := by
    clear hce
    induction j,haj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [Finset.sum_Ico_succ_top hj,ih]
      abel
  rw [← sum_dotProduct,hs,sub_dotProduct,sub_dotProduct]
  ring

noncomputable def rawReferencePolynomial (p q : ℕ) (A B : ℝ[X]) :
    Fin p ⊕ Fin q → ℝ[X] := Sum.elim
  (fun i => X^(i.val+1)*B) (fun j => X^j.val*A)

/-- Genuine output/input lags commute with every finite annihilator filter. -/
theorem filter_actual_regressor_coordinate (p q : ℕ) (P : ℝ[X]) (Y U : Signal)
    (a : Fin p ⊕ Fin q) :
    polynomialFilter P (fun n => signalRegressor p q Y U n a)=
      Sum.elim (fun i : Fin p => polynomialFilter (X^(i.val+1)*P) Y)
        (fun j : Fin q => polynomialFilter (X^j.val*P) U) a := by
  cases a with
  | inl i =>
    have hs : (fun n => signalRegressor p q Y U n (Sum.inl i))=polynomialFilter (X^(i.val+1)) Y := by
      funext n
      rw [polynomial_filter_X_power]
      change Y (n-(i.val:ℤ)-1)=Y (n-((i.val+1:ℕ):ℤ))
      congr 1
      push_cast
      ring
    rw [hs,← polynomial_filter_composition,mul_comm P (X^(i.val+1))]
    rfl
  | inr j =>
    have hs : (fun n => signalRegressor p q Y U n (Sum.inr j))=polynomialFilter (X^j.val) U := by
      funext n
      rw [polynomial_filter_X_power]
      rfl
    rw [hs,← polynomial_filter_composition,mul_comm P (X^j.val)]
    rfl

/-- The actual raw regressor annihilator has precisely the original polynomial reference and noise rows. -/
theorem actual_raw_annihilator_with_history (p q : ℕ) (A B Ah Bh : ℝ[X]) (Y U W R : Signal)
    (a : Fin p ⊕ Fin q) :
    polynomialFilter (A*Bh-B*(Ah-1)) (fun n => signalRegressor p q Y U n a)=
      polynomialFilter (rawReferencePolynomial p q A B a) (R+frozenCEResidual Ah Bh Y U R)+
        polynomialFilter (rawNoisePolynomial p q Ah Bh a) (W+originalPlantResidual A B Y U W) := by
  obtain ⟨hy,hu⟩ := actual_frozen_elimination_with_history A B Ah Bh Y U W R
  rw [filter_actual_regressor_coordinate]
  cases a with
  | inl i =>
    change polynomialFilter (X^(i.val+1)*(A*Bh-B*(Ah-1))) Y=_
    rw [polynomial_filter_composition,hy,map_add]
    simp only [rawReferencePolynomial,rawNoisePolynomial,Sum.elim_inl]
    rw [polynomial_filter_composition,polynomial_filter_composition]
  | inr j =>
    change polynomialFilter (X^j.val*(A*Bh-B*(Ah-1))) U=_
    rw [polynomial_filter_composition,hu,map_add]
    simp only [rawReferencePolynomial,rawNoisePolynomial,Sum.elim_inr]
    rw [polynomial_filter_composition,polynomial_filter_composition]

/-- Under only the true nonnegative-time model, late raw rows have one common frozen CE remainder. -/
theorem actual_raw_annihilator_after_history (p q : ℕ) (A B Ah Bh : ℝ[X]) (Y U W R : Signal)
    (hplant : ∀ n : ℕ,polynomialFilter A Y (n:ℤ)=polynomialFilter B U (n:ℤ)+W (n:ℤ))
    (hAh : (Ah-1).natDegree≤p) (hBh : Bh.natDegree<q)
    (n : ℕ) (hn : p+q-1≤n) (a : Fin p ⊕ Fin q) :
    polynomialFilter (A*Bh-B*(Ah-1)) (fun t => signalRegressor p q Y U t a) (n:ℤ)=
      polynomialFilter (rawReferencePolynomial p q A B a) R (n:ℤ)+
        polynomialFilter (rawNoisePolynomial p q Ah Bh a) W (n:ℤ)+
        polynomialFilter (rawReferencePolynomial p q A B a) (frozenCEResidual Ah Bh Y U R) (n:ℤ) := by
  have hh := congrFun (actual_raw_annihilator_with_history p q A B Ah Bh Y U W R a) (n:ℤ)
  simp only [map_add,Pi.add_apply] at hh
  rw [past_supported_filter_zero _ _ (original_plant_residual_past A B Y U W hplant) n
    ((raw_noise_degree_bound p q Ah Bh hAh hBh a).trans hn),add_zero] at hh
  linarith

/-- A strictly delayed finite noise filter is exactly its length-b lag vector, with no padded coordinate. -/
theorem strictly_delayed_filter_lags (b : ℕ) (P : ℝ[X]) (W : Signal) (n : ℤ)
    (hzero : P.coeff 0=0) (hdeg : P.natDegree≤b) :
    polynomialFilter P W n=∑ j : Fin b,P.coeff (j.val+1)*W (n-((j.val+1:ℕ):ℤ)) := by
  have hp := polynomial_from_nonconstant_coefficients b P hzero hdeg
  conv_lhs => rw [← hp]
  rw [polynomial_filter_composition,polynomial_filter_X]
  change polynomialFilter (Polynomial.ofFn b (fun j : Fin b => P.coeff (j.val+1))) W (n-1)=_
  rw [polynomial_filter_ofFn]
  apply Finset.sum_congr rfl
  intro j hj
  congr 2
  push_cast
  ring

/-- The real chronological innovation block is exactly the reversal of the coefficient-lag vector. -/
theorem chronological_innovation_action {ι : Type*} {b : ℕ}
    (C : Matrix ι (Fin b) ℝ) (W : Signal) (n : ℤ) (i : ι) :
    (chronologicalMatrix C*ᵥ(fun j : Fin b => W (n-(b:ℤ)+(j.val:ℤ)))) i=
      ∑ j : Fin b,C i j*W (n-((j.val+1:ℕ):ℤ)) := by
  change (∑ j : Fin b,C i j.rev*W (n-(b:ℤ)+(j.val:ℤ)))=_
  have hs := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin b))
    (fun j => C i j*W (n-((j.val+1:ℕ):ℤ)))
  simpa only [Fin.revPerm_apply,show ∀ j : Fin b,n-((j.rev.val+1:ℕ):ℤ)=n-(b:ℤ)+(j.val:ℤ) by
    intro j
    have hj := j.isLt
    simp only [Fin.val_rev]
    omega] using hs

/-- Actual finite noise rows act on exactly w_(t-b+1),...,w_t in the source chronology W(j)=w_(j+1). -/
theorem actual_raw_noise_innovation (p q : ℕ) (Ah Bh : ℝ[X]) (W : Signal) (n : ℤ)
    (hzero : Ah.coeff 0=1) (hAh : (Ah-1).natDegree≤p) (hBh : Bh.natDegree<q)
    (a : Fin p ⊕ Fin q) :
    polynomialFilter (rawNoisePolynomial p q Ah Bh a) W n=
      (chronologicalMatrix (rawNoiseMatrix (p+q-1) p q Ah Bh)*ᵥ
        (fun j : Fin (p+q-1) => W (n-((p+q-1:ℕ):ℤ)+(j.val:ℤ)))) a := by
  rw [strictly_delayed_filter_lags (p+q-1) _ W n (raw_noise_constant_zero p q Ah Bh hzero a)
    (raw_noise_degree_bound p q Ah Bh hAh hBh a),chronological_innovation_action]
  rfl

/-- Every actual polynomial filter commutes with the finite constant coordinate pairing. -/
theorem finite_linear_filter {ι : Type*} [Fintype ι] (P : ℝ[X]) (a : ι → ℝ) (v : ι → Signal) :
    polynomialFilter P (fun n => a ⬝ᵥ(fun i => v i n))=
      fun n => a ⬝ᵥ(fun i => polynomialFilter P (v i) n) := by
  have hf : (fun n => a ⬝ᵥ(fun i => v i n))=∑ i,a i • v i := by
    funext n
    simp only [dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [hf,map_sum]
  funext n
  simp only [dotProduct,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]

/-- The actual transformed regressor has the source finite C(f), chronological W, and a concrete common-discrepancy remainder. -/
theorem actual_coordinate_annihilator {ι : Type*} [Fintype ι]
    (p q : ℕ) (Γ : Matrix (Fin p ⊕ Fin q) ι ℝ)
    (A B Ah Bh : ℝ[X]) (Y U W R : Signal)
    (hplant : ∀ n : ℕ,polynomialFilter A Y (n:ℤ)=polynomialFilter B U (n:ℤ)+W (n:ℤ))
    (hzero : Ah.coeff 0=1) (hAh : (Ah-1).natDegree≤p) (hBh : Bh.natDegree<q)
    (n : ℕ) (hn : p+q-1≤n) (i : ι) :
    polynomialFilter (A*Bh-B*(Ah-1)) (fun t => (Γᵀ*ᵥsignalRegressor p q Y U t) i) (n:ℤ)=
      (Γᵀ*ᵥ(fun a => polynomialFilter (rawReferencePolynomial p q A B a) R (n:ℤ))) i+
      ((Γᵀ*chronologicalMatrix (rawNoiseMatrix (p+q-1) p q Ah Bh))*ᵥ
        (fun j : Fin (p+q-1) => W ((n:ℤ)-((p+q-1:ℕ):ℤ)+(j.val:ℤ)))) i+
      (Γᵀ*ᵥ(fun a => polynomialFilter (rawReferencePolynomial p q A B a)
        (frozenCEResidual Ah Bh Y U R) (n:ℤ))) i := by
  have hvec : (fun a => polynomialFilter (A*Bh-B*(Ah-1)) (fun t => signalRegressor p q Y U t a) (n:ℤ))=
      (fun a => polynomialFilter (rawReferencePolynomial p q A B a) R (n:ℤ))+
      chronologicalMatrix (rawNoiseMatrix (p+q-1) p q Ah Bh)*ᵥ
        (fun j : Fin (p+q-1) => W ((n:ℤ)-((p+q-1:ℕ):ℤ)+(j.val:ℤ)))+
      (fun a => polynomialFilter (rawReferencePolynomial p q A B a)
        (frozenCEResidual Ah Bh Y U R) (n:ℤ)) := by
    funext a
    simp only [Pi.add_apply]
    rw [actual_raw_annihilator_after_history p q A B Ah Bh Y U W R hplant hAh hBh n hn a,
      actual_raw_noise_innovation p q Ah Bh W (n:ℤ) hzero hAh hBh a]
  have hh := congrArg (fun v => (Γᵀ*ᵥv) i) hvec
  simp only [Matrix.mulVec_add,Pi.add_apply,Matrix.mulVec_mulVec] at hh
  change polynomialFilter (A*Bh-B*(Ah-1)) (fun t => (fun a => Γ a i) ⬝ᵥ(fun a => signalRegressor p q Y U t a)) (n:ℤ)=_
  rw [finite_linear_filter]
  exact hh

/-- The full frozen CE signal is affine in its actual physical parameter increment, even before any stopping. -/
theorem frozen_ce_signal_affine (p q : ℕ) (A B : ℝ[X])
    (x : (Fin p → ℝ) × (Fin q → ℝ)) (Y U R : Signal) :
    frozenCEResidual (A+outputIncrement p x.1) (B+Polynomial.ofFn q x.2) Y U R=
      frozenCEResidual A B Y U R+
        (fun j => signedParameterEquiv p q x ⬝ᵥsignalRegressor p q Y U j) := by
  have hx : A+outputIncrement p x.1-1=(A-1)+outputIncrement p x.1 := by ring
  funext j
  simp only [Pi.add_apply]
  rw [physical_regressor_filter_pairing]
  change polynomialFilter (B+Polynomial.ofFn q x.2) U j-polynomialFilter (A+outputIncrement p x.1-1) Y j-R j=
    (polynomialFilter B U j-polynomialFilter (A-1) Y j-R j)+
      (-(polynomialFilter (outputIncrement p x.1) Y j)+polynomialFilter (Polynomial.ofFn q x.2) U j)
  rw [hx,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,Pi.add_apply,Pi.add_apply]
  ring

/-- The actual prediction error and the filtered regressor share one frozen CE signal, prior to the remainder estimate. -/
theorem actual_frozen_prediction_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ℕ) (A B H : ℝ[X])
    (T : (ι → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (f : ι → ℝ) (Y U R : Signal) (n : ℤ) :
    polynomialFilter H (frozenCEResidual A B Y U R) n+
      f ⬝ᵥ(fun i => polynomialFilter H
        (fun t => (((signedParameterEquiv p q).toLinearMap.comp T).toMatrix'ᵀ*ᵥsignalRegressor p q Y U t) i) n)=
      polynomialFilter H (frozenCEResidual (A+outputIncrement p (T f).1)
        (B+Polynomial.ofFn q (T f).2) Y U R) n := by
  have hpair : (fun t => signedParameterEquiv p q (T f) ⬝ᵥsignalRegressor p q Y U t)=
      (fun t => f ⬝ᵥ(((signedParameterEquiv p q).toLinearMap.comp T).toMatrix'ᵀ*ᵥsignalRegressor p q Y U t)) := by
    funext t
    let L := (signedParameterEquiv p q).toLinearMap.comp T
    change L f ⬝ᵥsignalRegressor p q Y U t=f ⬝ᵥ(L.toMatrix'ᵀ*ᵥsignalRegressor p q Y U t)
    rw [← LinearMap.toMatrix'_mulVec L f]
    rw [dotProduct_comm (L.toMatrix'*ᵥf) (signalRegressor p q Y U t),
      Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,dotProduct_comm]
  rw [frozen_ce_signal_affine,hpair,map_add,Pi.add_apply,finite_linear_filter]

/-- Actual fitted ARX polynomials retain the original coefficient ranges for every error vector. -/
theorem fitted_polynomial_support (p q : ℕ) (A B : ℝ[X])
    (hA0 : A.coeff 0=1) (hA : (A-1).natDegree≤p) (hB : B.natDegree<q)
    (x : (Fin p → ℝ) × (Fin q → ℝ)) :
    (A+outputIncrement p x.1).coeff 0=1 ∧
      (A+outputIncrement p x.1-1).natDegree≤p ∧
      (B+Polynomial.ofFn q x.2).natDegree<q := by
  have hq : 1≤q := by omega
  refine ⟨?_,?_,?_⟩
  · rw [Polynomial.coeff_add,hA0,output_increment_zero_constant,add_zero]
  · have hh : A+outputIncrement p x.1-1=(A-1)+outputIncrement p x.1 := by ring
    rw [hh]
    exact Polynomial.natDegree_add_le_of_degree_le hA (output_increment_degree p x.1)
  · exact (Polynomial.natDegree_add_le B (Polynomial.ofFn q x.2)).trans_lt
      (max_lt hB (Polynomial.ofFn_natDegree_lt hq x.2))

/-- The original fitted polynomials give both actual annihilator equations, with explicit remainders from a single frozen CE discrepancy. -/
theorem actual_annihilator_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ℕ) (A B : ℝ[X]) (hA0 : A.coeff 0=1)
    (hA : (A-1).natDegree≤p) (hB : B.natDegree<q)
    (T : (ι → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (f : ι → ℝ) (Y U W R : Signal)
    (hplant : ∀ n : ℕ,polynomialFilter A Y (n:ℤ)=polynomialFilter B U (n:ℤ)+W (n:ℤ))
    (n : ℕ) (hn : p+q-1≤n) :
    let Γ := ((signedParameterEquiv p q).toLinearMap.comp T).toMatrix'
    let Ah := A+outputIncrement p (T f).1
    let Bh := B+Polynomial.ofFn q (T f).2
    let H := A*Bh-B*(Ah-1)
    let r := frozenCEResidual Ah Bh Y U R
    let m := Γᵀ*ᵥ(fun a => polynomialFilter (rawReferencePolynomial p q A B a) R (n:ℤ))
    let C := Γᵀ*chronologicalMatrix (rawNoiseMatrix (p+q-1) p q Ah Bh)
    let Wblock := fun j : Fin (p+q-1) => W ((n:ℤ)-((p+q-1:ℕ):ℤ)+(j.val:ℤ))
    let ζφ := Γᵀ*ᵥ(fun a => polynomialFilter (rawReferencePolynomial p q A B a) r (n:ℤ))
    let ζε := polynomialFilter H r (n:ℤ)-f ⬝ᵥζφ
    (fun i => polynomialFilter H (fun t => (Γᵀ*ᵥsignalRegressor p q Y U t) i) (n:ℤ))=
      m+C*ᵥWblock+ζφ ∧
    polynomialFilter H (frozenCEResidual A B Y U R) (n:ℤ)=
      -(f ⬝ᵥ(m+C*ᵥWblock))+ζε := by
  dsimp only
  have hs := fitted_polynomial_support p q A B hA0 hA hB (T f)
  let Γ := ((signedParameterEquiv p q).toLinearMap.comp T).toMatrix'
  let Ah := A+outputIncrement p (T f).1
  let Bh := B+Polynomial.ofFn q (T f).2
  let H := A*Bh-B*(Ah-1)
  let r := frozenCEResidual Ah Bh Y U R
  let m := Γᵀ*ᵥ(fun a => polynomialFilter (rawReferencePolynomial p q A B a) R (n:ℤ))
  let C := Γᵀ*chronologicalMatrix (rawNoiseMatrix (p+q-1) p q Ah Bh)
  let Wblock := fun j : Fin (p+q-1) => W ((n:ℤ)-((p+q-1:ℕ):ℤ)+(j.val:ℤ))
  let ζφ := Γᵀ*ᵥ(fun a => polynomialFilter (rawReferencePolynomial p q A B a) r (n:ℤ))
  have hφ : (fun i => polynomialFilter H (fun t => (Γᵀ*ᵥsignalRegressor p q Y U t) i) (n:ℤ))=
      m+C*ᵥWblock+ζφ := by
    funext i
    exact actual_coordinate_annihilator p q Γ A B Ah Bh Y U W R hplant hs.1 hs.2.1 hs.2.2 n hn i
  refine ⟨hφ,?_⟩
  have hε := actual_frozen_prediction_filter p q A B H T f Y U R (n:ℤ)
  change polynomialFilter H (frozenCEResidual A B Y U R) (n:ℤ)+
    f ⬝ᵥ(fun i => polynomialFilter H (fun t => (Γᵀ*ᵥsignalRegressor p q Y U t) i) (n:ℤ))=
      polynomialFilter H r (n:ℤ) at hε
  rw [hφ,dotProduct_add,dotProduct_add] at hε
  change polynomialFilter H (frozenCEResidual A B Y U R) (n:ℤ)=
    -(f ⬝ᵥ(m+C*ᵥWblock))+(polynomialFilter H r (n:ℤ)-f ⬝ᵥζφ)
  rw [dotProduct_add]
  linarith

noncomputable def projectedFrozenIncrementMap {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E] (b p q : ℕ) (Γ : Matrix (Fin p ⊕ Fin q) ι ℝ)
    (T : E →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) :
    E →ₗ[ℝ] Matrix ι (Fin b) ℝ where
  toFun e := Γᵀ*chronologicalMatrix (rawIncrementCoefficientMap b p q (T e))
  map_add' e f := by
    rw [map_add,map_add]
    have hc (C D : Matrix (Fin p ⊕ Fin q) (Fin b) ℝ) :
        chronologicalMatrix (C+D)=chronologicalMatrix C+chronologicalMatrix D := rfl
    rw [hc,Matrix.mul_add]
  map_smul' c e := by
    rw [map_smul,map_smul]
    change Γᵀ*(c • chronologicalMatrix (rawIncrementCoefficientMap b p q (T e)))=_
    rw [Matrix.mul_smul]
    rfl

noncomputable def projectedFrozenIncrementOperator {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b p q : ℕ) (Γ : Matrix (Fin p ⊕ Fin q) ι ℝ)
    (T : E →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) :
    E →L[ℝ] (EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ ι) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.toEuclideanLin.toLinearMap.comp (projectedFrozenIncrementMap b p q Γ T)))

/-- The actual complete projected noise matrix is an affine operator of the full local error. -/
theorem actual_frozen_noise_operator_affine {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b p q : ℕ) (Γ : Matrix (Fin p ⊕ Fin q) ι ℝ) (A B : ℝ[X])
    (T : E →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (e : E) :
    euclideanOperator (Γᵀ*chronologicalMatrix (rawNoiseMatrix b p q
      (A+outputIncrement p (T e).1) (B+Polynomial.ofFn q (T e).2)))=
      euclideanOperator (Γᵀ*chronologicalMatrix (rawNoiseMatrix b p q A B))+
        projectedFrozenIncrementOperator b p q Γ T e := by
  rw [raw_noise_affine_increment]
  have hc (C D : Matrix (Fin p ⊕ Fin q) (Fin b) ℝ) :
      chronologicalMatrix (C+D)=chronologicalMatrix C+chronologicalMatrix D := rfl
  rw [hc,Matrix.mul_add,euclidean_operator_add]
  rfl

/-- A fixed original local ball supplies a genuine uniform bound for the complete actual C(f). -/
theorem actual_frozen_noise_uniform_bound {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b p q : ℕ) (Γ : Matrix (Fin p ⊕ Fin q) ι ℝ) (A B : ℝ[X])
    (T : E →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (δ : ℝ) (hδ : 0≤δ) :
    ∃ M : ℝ,0<M ∧ ∀ e : E,‖e‖≤δ →
      ‖euclideanOperator (Γᵀ*chronologicalMatrix (rawNoiseMatrix b p q
        (A+outputIncrement p (T e).1) (B+Polynomial.ofFn q (T e).2)))‖≤M := by
  let A₀ := euclideanOperator (Γᵀ*chronologicalMatrix (rawNoiseMatrix b p q A B))
  let L := projectedFrozenIncrementOperator b p q Γ T
  refine ⟨‖A₀‖+‖L‖*δ+1,by positivity,?_⟩
  intro e he
  rw [actual_frozen_noise_operator_affine]
  have hh : ‖L e‖≤‖L‖*δ := (L.le_opNorm e).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg L))
  have ht := norm_add_le A₀ (L e)
  linarith

/-- Delayed predictable errors give genuinely predictable entries of the original C(f), without assuming matrix predictability separately. -/
theorem actual_frozen_noise_predictable {Ω ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (mΩ : MeasurableSpace Ω) (b p q : ℕ) (Γ : Matrix (Fin p ⊕ Fin q) ι ℝ) (A B : ℝ[X])
    (T : E →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (e : Ω → E)
    (he : StronglyMeasurable[mΩ] e) (i : ι) (j : Fin b) :
    StronglyMeasurable[mΩ] (fun ω =>
      (Γᵀ*chronologicalMatrix (rawNoiseMatrix b p q
        (A+outputIncrement p (T (e ω)).1) (B+Polynomial.ofFn q (T (e ω)).2))) i j) := by
  let C := fun x : E => Γᵀ*chronologicalMatrix (rawNoiseMatrix b p q
    (A+outputIncrement p (T x).1) (B+Polynomial.ofFn q (T x).2))
  have hc : Continuous (fun x : E => euclideanOperator (C x)) := by
    simp only [C,actual_frozen_noise_operator_affine]
    exact continuous_const.add (projectedFrozenIncrementOperator b p q Γ T).continuous
  have hp : Continuous (fun x : E => C x i j) := by
    have hh := (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp
      (hc.clm_apply (continuous_const : Continuous (fun _ : E => WithLp.toLp 2 (Pi.single j (1:ℝ)))))
    convert hh using 1
    funext x
    change C x i j=(euclideanOperator (C x) (WithLp.toLp 2 (Pi.single j (1:ℝ)))) i
    rw [euclidean_operator_apply]
    change C x i j=(C x*ᵥPi.single j (1:ℝ)) i
    simp only [Matrix.mulVec_single_one,Matrix.col_apply]
  exact hp.comp_stronglyMeasurable he

noncomputable def boundedErrorExtension {E : Type*} [NormedAddCommGroup E] (δ : ℝ) (e : E) : E :=
  if ‖e‖≤δ then e else 0

/-- A measurable bounded extension agrees with the genuine recursion throughout its original local ball. -/
theorem bounded_error_extension_agrees {E : Type*} [NormedAddCommGroup E]
    (δ : ℝ) (e : E) (he : ‖e‖≤δ) : boundedErrorExtension δ e=e := by
  rw [boundedErrorExtension,if_pos he]

/-- The predictable extension is uniformly bounded even after stopping or leaving the local ball. -/
theorem bounded_error_extension_bound {E : Type*} [NormedAddCommGroup E]
    (δ : ℝ) (hδ : 0≤δ) (e : E) : ‖boundedErrorExtension δ e‖≤δ := by
  rw [boundedErrorExtension]
  split_ifs with he
  · exact he
  · simpa only [norm_zero] using hδ

/-- Extension before innovation comparison preserves genuine delayed predictability. -/
theorem bounded_error_extension_predictable {Ω E : Type*} [NormedAddCommGroup E]
    (mΩ : MeasurableSpace Ω) (δ : ℝ) (e : Ω → E) (he : StronglyMeasurable[mΩ] e) :
    StronglyMeasurable[mΩ] (fun ω => boundedErrorExtension δ (e ω)) := by
  apply StronglyMeasurable.ite (measurableSet_le he.norm.measurable measurable_const) he stronglyMeasurable_const

/-- A fixed finite filter of the complete initially known reference remains initially known. -/
theorem reference_filter_initially_known {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (R : ℤ → Ω → ℝ) (hR : ∀ j : ℤ,StronglyMeasurable[mΩ] (R j)) (P : ℝ[X]) (n : ℤ) :
    StronglyMeasurable[mΩ] (fun ω => polynomialFilter P (fun j => R j ω) n) := by
  simp only [polynomial_filter_coefficients]
  apply Finset.stronglyMeasurable_fun_sum
  intro k hk
  exact (hR _).const_mul (P.coeff k)

/-- The actual m_t in the annihilator is initially measurable even for a random reference. -/
theorem coordinate_reference_initially_known {Ω ι : Type*} [Fintype ι]
    (mΩ : MeasurableSpace Ω) (p q : ℕ) (Γ : Matrix (Fin p ⊕ Fin q) ι ℝ) (A B : ℝ[X])
    (R : ℤ → Ω → ℝ) (hR : ∀ j : ℤ,StronglyMeasurable[mΩ] (R j)) (n : ℤ) (i : ι) :
    StronglyMeasurable[mΩ] (fun ω =>
      (Γᵀ*ᵥ(fun a => polynomialFilter (rawReferencePolynomial p q A B a) (fun j => R j ω) n)) i) := by
  change StronglyMeasurable[mΩ] (fun ω => ∑ a,Γ a i*
    polynomialFilter (rawReferencePolynomial p q A B a) (fun j => R j ω) n)
  apply Finset.stronglyMeasurable_fun_sum
  intro a ha
  exact (reference_filter_initially_known mΩ R hR _ n).const_mul (Γ a i)

/-- A bounded original reference has a concrete uniform bound after any actual finite numerator filter. -/
theorem reference_filter_uniform_bound (P : ℝ[X]) (R : Signal) (M : ℝ)
    (hR : ∀ j : ℤ,|R j|≤M) (n : ℤ) :
    |polynomialFilter P R n|≤(∑ k ∈ Finset.range (P.natDegree+1),|P.coeff k|)*M := by
  rw [polynomial_filter_coefficients,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hR _) (abs_nonneg _)

/-- The source initially known vector m_t has a fixed Euclidean bound on every localized reference-bound event. -/
theorem coordinate_reference_uniform_bound {ι : Type*} [Fintype ι]
    (p q : ℕ) (Γ : Matrix (Fin p ⊕ Fin q) ι ℝ) (A B : ℝ[X]) (M : ℝ) (hM : 0≤M) :
    ∃ D : ℝ,0<D ∧ ∀ (R : Signal), (∀ j : ℤ,|R j|≤M) → ∀ n : ℤ,
      ‖WithLp.toLp 2 (Γᵀ*ᵥ(fun a => polynomialFilter (rawReferencePolynomial p q A B a) R n))‖≤D := by
  let K : Fin p ⊕ Fin q → ℝ := fun a =>
    (∑ k ∈ Finset.range ((rawReferencePolynomial p q A B a).natDegree+1),
      |(rawReferencePolynomial p q A B a).coeff k|)*M
  let L : ι → ℝ := fun i => ∑ a,|Γ a i| *K a
  have hK (a : Fin p ⊕ Fin q) : 0≤K a :=
    mul_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hM
  have hL (i : ι) : 0≤L i :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (abs_nonneg _) (hK a))
  refine ⟨Real.sqrt (∑ i,L i^2)+1,by positivity,?_⟩
  intro R hR n
  let v := Γᵀ*ᵥ(fun a => polynomialFilter (rawReferencePolynomial p q A B a) R n)
  have hv (i : ι) : |v i|≤L i := by
    change |∑ a,Γ a i*polynomialFilter (rawReferencePolynomial p q A B a) R n|≤_
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro a ha
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (reference_filter_uniform_bound _ R M hR n) (abs_nonneg _)
  have hs : ‖WithLp.toLp 2 v‖^2≤∑ i,L i^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ i,‖v i‖^2)≤_
    apply Finset.sum_le_sum
    intro i hi
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
  have hsqrt := Real.sq_sqrt (show 0≤∑ i,L i^2 from Finset.sum_nonneg (fun i _ => sq_nonneg (L i)))
  change ‖WithLp.toLp 2 v‖≤_
  nlinarith [norm_nonneg (WithLp.toLp 2 v),Real.sqrt_nonneg (∑ i,L i^2)]

end GramCov.SourceWeak
