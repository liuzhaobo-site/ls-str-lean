import Paper.B2Innovation
import Paper.JointRemainder
import Paper.FrozenError

set_option autoImplicit false
namespace GramCov.SourceWeak
open Polynomial Matrix MeasureTheory RLS
open scoped BigOperators

/-- Original fitted polynomials give the real finite annihilator order b=d-1. -/
theorem actual_annihilator_degree (p q : ℕ) (A B : ℝ[X])
    (hA : (A-1).natDegree≤p) (hB : B.natDegree<q)
    (x : (Fin p → ℝ) × (Fin q → ℝ)) :
    (A*(B+Polynomial.ofFn q x.2)-B*(A+outputIncrement p x.1-1)).natDegree≤p+q-1 := by
  have hA' : A.natDegree≤p := by
    have hh : A=(A-1)+1 := by ring
    conv_lhs => rw [hh]
    exact Polynomial.natDegree_add_le_of_degree_le hA (by simp)
  have hq : 1≤q := by omega
  have hfitA : (A+outputIncrement p x.1-1).natDegree≤p := by
    have hh : A+outputIncrement p x.1-1=(A-1)+outputIncrement p x.1 := by ring
    rw [hh]
    exact Polynomial.natDegree_add_le_of_degree_le hA (output_increment_degree p x.1)
  have hfitB : (B+Polynomial.ofFn q x.2).natDegree<q :=
    (Polynomial.natDegree_add_le B (Polynomial.ofFn q x.2)).trans_lt
      (max_lt hB (Polynomial.ofFn_natDegree_lt hq x.2))
  have h1 := Polynomial.natDegree_mul_le (p:=A) (q:=B+Polynomial.ofFn q x.2)
  have h2 := Polynomial.natDegree_mul_le (p:=B) (q:=A+outputIncrement p x.1-1)
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) (by omega))

/-- A true finite-order shift filter equals its entire fixed lag window, including its constant term. -/
theorem polynomial_filter_finite_order (b : ℕ) (P : ℝ[X]) (r : Signal) (n : ℤ)
    (hP : P.natDegree≤b) :
    polynomialFilter P r n=∑ j : Fin (b+1),P.coeff j.val*r (n-(j.val:ℤ)) := by
  have hp := Polynomial.as_sum_range_C_mul_X_pow' P (by omega : P.natDegree<b+1)
  conv_lhs => rw [hp]
  simp only [polynomialFilter,map_sum,map_mul,Polynomial.aeval_C,Polynomial.aeval_X_pow,
    LinearMap.sum_apply,Finset.sum_apply]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  change P.coeff j.val*((backwardShift^j.val) r n)=_
  rw [backward_shift_power]

/-- Each actual raw reference row has precisely the same maximal lag horizon as the noise annihilator. -/
theorem raw_reference_degree_bound (p q : ℕ) (A B : ℝ[X])
    (hA : (A-1).natDegree≤p) (hB : B.natDegree<q) (a : Fin p ⊕ Fin q) :
    (rawReferencePolynomial p q A B a).natDegree≤p+q-1 := by
  have hA' : A.natDegree≤p := by
    have hh : A=(A-1)+1 := by ring
    conv_lhs => rw [hh]
    exact Polynomial.natDegree_add_le_of_degree_le hA (by simp)
  cases a with
  | inl i =>
    have hmul := Polynomial.natDegree_mul_le (p:=X^(i.val+1)) (q:=B)
    simp only [Polynomial.natDegree_X_pow] at hmul
    have hi := i.isLt
    exact hmul.trans (by omega)
  | inr j =>
    have hmul := Polynomial.natDegree_mul_le (p:=X^j.val) (q:=A)
    simp only [Polynomial.natDegree_X_pow] at hmul
    have hj := j.isLt
    exact hmul.trans (by omega)

noncomputable def annihilatorIncrementCoefficients {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b p q : ℕ) (A B : ℝ[X]) (T : E →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) :
    E →ₗ[ℝ] (Fin (b+1) → ℝ) where
  toFun e j := (A*Polynomial.ofFn q (T e).2-B*outputIncrement p (T e).1).coeff j.val
  map_add' e f := by
    ext j
    simp [outputIncrement,mul_add]
    ring
  map_smul' c e := by
    ext j
    simp [outputIncrement]
    ring

noncomputable def annihilatorIncrementOperator {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b p q : ℕ) (A B : ℝ[X]) (T : E →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) :
    E →L[ℝ] EuclideanSpace ℝ (Fin (b+1)) :=
  LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℝ (Fin (b+1) → ℝ)).symm.toLinearMap.comp
    (annihilatorIncrementCoefficients b p q A B T))

/-- The actual H_f coefficients are affine in the full error: no coefficient-bound premise is needed. -/
theorem actual_annihilator_coefficients_affine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b p q : ℕ) (A B : ℝ[X]) (T : E →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (e : E) :
    WithLp.toLp 2 (fun j : Fin (b+1) =>
      (A*(B+Polynomial.ofFn q (T e).2)-B*(A+outputIncrement p (T e).1-1)).coeff j.val)=
      WithLp.toLp 2 (fun j : Fin (b+1) => B.coeff j.val)+annihilatorIncrementOperator b p q A B T e := by
  have hh : A*(B+Polynomial.ofFn q (T e).2)-B*(A+outputIncrement p (T e).1-1)=
      B+(A*Polynomial.ofFn q (T e).2-B*outputIncrement p (T e).1) := by ring
  rw [hh]
  apply WithLp.ofLp_injective
  funext j
  change (B+(A*Polynomial.ofFn q (T e).2-B*outputIncrement p (T e).1)).coeff j.val=
    B.coeff j.val+(A*Polynomial.ofFn q (T e).2-B*outputIncrement p (T e).1).coeff j.val
  rw [Polynomial.coeff_add]

/-- The true fixed ball supplies a uniform bound for the complete finite annihilator coefficient vector. -/
theorem actual_annihilator_coefficients_uniform {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b p q : ℕ) (A B : ℝ[X]) (T : E →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (δ : ℝ) (hδ : 0≤δ) :
    ∃ M : ℝ,0<M ∧ ∀ e : E,‖e‖≤δ →
      ‖WithLp.toLp 2 (fun j : Fin (b+1) =>
        (A*(B+Polynomial.ofFn q (T e).2)-B*(A+outputIncrement p (T e).1-1)).coeff j.val)‖≤M := by
  let v := WithLp.toLp 2 (fun j : Fin (b+1) => B.coeff j.val)
  let L := annihilatorIncrementOperator b p q A B T
  refine ⟨‖v‖+‖L‖*δ+1,by positivity,?_⟩
  intro e he
  rw [actual_annihilator_coefficients_affine]
  have hh : ‖L e‖≤‖L‖*δ := (L.le_opNorm e).trans (mul_le_mul_of_nonneg_left he (norm_nonneg L))
  have ht := norm_add_le v (L e)
  linarith

noncomputable def rawReferenceCoefficientMatrix (b p q : ℕ) (A B : ℝ[X]) :
    Matrix (Fin p ⊕ Fin q) (Fin (b+1)) ℝ := fun a j => (rawReferencePolynomial p q A B a).coeff j.val

/-- The actual source zeta_phi is one fixed matrix acting on the same finite frozen discrepancy window. -/
theorem actual_reference_remainder_window {ι : Type*} [Fintype ι]
    (p q : ℕ) (Γ : Matrix (Fin p ⊕ Fin q) ι ℝ) (A B : ℝ[X])
    (hA : (A-1).natDegree≤p) (hB : B.natDegree<q) (r : Signal) (n : ℤ) :
    Γᵀ*ᵥ(fun a => polynomialFilter (rawReferencePolynomial p q A B a) r n)=
      (Γᵀ*rawReferenceCoefficientMatrix (p+q-1) p q A B)*ᵥ
        (fun j : Fin (p+q-1+1) => r (n-(j.val:ℤ))) := by
  have hh : (fun a => polynomialFilter (rawReferencePolynomial p q A B a) r n)=
      rawReferenceCoefficientMatrix (p+q-1) p q A B*ᵥ
        (fun j : Fin (p+q-1+1) => r (n-(j.val:ℤ))) := by
    funext a
    exact polynomial_filter_finite_order (p+q-1) _ r n (raw_reference_degree_bound p q A B hA hB a)
  rw [hh,Matrix.mulVec_mulVec]

/-- Genuine finite Euclidean energy, used to keep every coefficient in remainder estimates. -/
theorem finite_euclidean_energy {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (∑ i,x i^2)=‖WithLp.toLp 2 x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ i,x i^2)=∑ i,‖x i‖^2
  simp only [Real.norm_eq_abs,sq_abs]

/-- The two actual augmented remainders are bounded by a single finite frozen window, rather than two assumed small errors. -/
theorem joint_remainder_energy_from_window (d b : ℕ) (R : Matrix (Fin d) (Fin b) ℝ)
    (f : Fin d → ℝ) (h u : Fin b → ℝ) (δ M : ℝ) (hδ : 0≤δ) (hM : 0≤M)
    (hf : ‖WithLp.toLp 2 f‖≤δ) (hh : ‖WithLp.toLp 2 h‖≤M) :
    (∑ i,(R*ᵥu) i^2)+(h ⬝ᵥu-f ⬝ᵥ(R*ᵥu))^2≤
      (‖euclideanOperator R‖^2+2*M^2+2*δ^2*‖euclideanOperator R‖^2)*(∑ j,u j^2) := by
  let E : ℝ := ∑ j,u j^2
  have hE : 0≤E := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hR : (∑ i,(R*ᵥu) i^2)≤‖euclideanOperator R‖^2*E := by
    rw [finite_euclidean_energy,← euclidean_operator_apply]
    have hb := (euclideanOperator R).le_opNorm (WithLp.toLp 2 u)
    have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
    simpa only [mul_pow,← finite_euclidean_energy] using hs
  have hh' : (h ⬝ᵥu)^2≤M^2*E := by
    have hcs := dot_square_le_energy h u
    rw [finite_euclidean_energy h] at hcs
    have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
    exact hcs.trans (mul_le_mul_of_nonneg_right hs hE)
  have hf' : (f ⬝ᵥ(R*ᵥu))^2≤δ^2*(∑ i,(R*ᵥu) i^2) := by
    have hcs := dot_square_le_energy f (R*ᵥu)
    rw [finite_euclidean_energy f] at hcs
    have hs := pow_le_pow_left₀ (norm_nonneg _) hf 2
    exact hcs.trans (mul_le_mul_of_nonneg_right hs (Finset.sum_nonneg (fun i _ => sq_nonneg _)))
  have hfR := hf'.trans (mul_le_mul_of_nonneg_left hR (sq_nonneg δ))
  have herr : (h ⬝ᵥu-f ⬝ᵥ(R*ᵥu))^2≤2*(h ⬝ᵥu)^2+2*(f ⬝ᵥ(R*ᵥu))^2 := by
    nlinarith [sq_nonneg (h ⬝ᵥu+f ⬝ᵥ(R*ᵥu))]
  nlinarith

/-- The actual source annihilator remainders have a uniform finite-window bound from the original plant coefficients and the original local ball. -/
theorem actual_annihilator_remainder_window_bound (p q d : ℕ) (A B : ℝ[X])
    (hA : (A-1).natDegree≤p) (hB : B.natDegree<q)
    (T : (Fin d → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (δ : ℝ) (hδ : 0≤δ) :
    ∃ K : ℝ,0<K ∧ ∀ f : Fin d → ℝ,‖WithLp.toLp 2 f‖≤δ → ∀ (r : Signal) (n : ℤ),
      let Γ := ((signedParameterEquiv p q).toLinearMap.comp T).toMatrix'
      let H := A*(B+Polynomial.ofFn q (T f).2)-B*(A+outputIncrement p (T f).1-1)
      let ζφ := Γᵀ*ᵥ(fun a => polynomialFilter (rawReferencePolynomial p q A B a) r n)
      (∑ i,ζφ i^2)+(polynomialFilter H r n-f ⬝ᵥζφ)^2≤
        K*(∑ j : Fin (p+q-1+1),r (n-(j.val:ℤ))^2) := by
  let b := p+q-1
  let Γ := ((signedParameterEquiv p q).toLinearMap.comp T).toMatrix'
  let R := Γᵀ*rawReferenceCoefficientMatrix b p q A B
  let TE : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)) :=
    T.comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap
  obtain ⟨M,hM,hbound⟩ := actual_annihilator_coefficients_uniform b p q A B TE δ hδ
  let K := ‖euclideanOperator R‖^2+2*M^2+2*δ^2*‖euclideanOperator R‖^2
  have hK : 0<K := by dsimp [K];nlinarith [sq_nonneg ‖euclideanOperator R‖,sq_nonneg δ]
  refine ⟨K,hK,?_⟩
  intro f hf r n
  dsimp only
  rw [actual_reference_remainder_window p q Γ A B hA hB r n]
  rw [polynomial_filter_finite_order b _ r n (actual_annihilator_degree p q A B hA hB (T f))]
  exact joint_remainder_energy_from_window d (b+1) R f
    (fun j : Fin (b+1) => (A*(B+Polynomial.ofFn q (T f).2)-B*(A+outputIncrement p (T f).1-1)).coeff j.val)
    (fun j => r (n-(j.val:ℤ))) δ M hδ hM.le hf (hbound (WithLp.toLp 2 f) hf)

/-- The actual two source remainders reduce to genuine parameter increments and original regressor energies inside the bounded freezing window. -/
theorem actual_annihilator_remainder_increment_bound (p q d : ℕ) (A B : ℝ[X])
    (hA : (A-1).natDegree≤p) (hB : B.natDegree<q)
    (T : (Fin d → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (δ : ℝ) (hδ : 0≤δ) :
    ∃ K : ℝ,0<K ∧ ∀ (a : ℕ) (e : ℕ → Fin d → ℝ) (Y U R : Signal),
      ‖WithLp.toLp 2 (e a)‖≤δ →
      (∀ k : ℕ,a≤k → k≤a+(p+q-1) →
        polynomialFilter (B+Polynomial.ofFn q (T (e k)).2) U (k:ℤ)-
          polynomialFilter (A+outputIncrement p (T (e k)).1-1) Y (k:ℤ)=R (k:ℤ)) →
      let b := p+q-1
      let Γ := ((signedParameterEquiv p q).toLinearMap.comp T).toMatrix'
      let H := A*(B+Polynomial.ofFn q (T (e a)).2)-B*(A+outputIncrement p (T (e a)).1-1)
      let r := frozenCEResidual (A+outputIncrement p (T (e a)).1) (B+Polynomial.ofFn q (T (e a)).2) Y U R
      let ζφ := Γᵀ*ᵥ(fun h => polynomialFilter (rawReferencePolynomial p q A B h) r ((a+b:ℕ):ℤ))
      (∑ i,ζφ i^2)+(polynomialFilter H r ((a+b:ℕ):ℤ)-e a ⬝ᵥζφ)^2≤
        K*(b:ℝ)*(∑ j : Fin (b+1),
          (∑ k ∈ Finset.Ico a (a+b-j.val),∑ i : Fin d,(e (k+1) i-e k i)^2)*
          (∑ i : Fin d,((Γᵀ*ᵥsignalRegressor p q Y U ((a+b-j.val:ℕ):ℤ)) i)^2)) := by
  obtain ⟨K,hK,hbound⟩ := actual_annihilator_remainder_window_bound p q d A B hA hB T δ hδ
  refine ⟨K,hK,?_⟩
  intro a e Y U R hea hCE
  let b := p+q-1
  let Γ := ((signedParameterEquiv p q).toLinearMap.comp T).toMatrix'
  let r := frozenCEResidual (A+outputIncrement p (T (e a)).1) (B+Polynomial.ofFn q (T (e a)).2) Y U R
  have hlag (j : Fin (b+1)) : r (((a+b:ℕ):ℤ)-(j.val:ℤ))^2≤
      (b:ℝ)*((∑ k ∈ Finset.Ico a (a+b-j.val),∑ i : Fin d,(e (k+1) i-e k i)^2)*
        (∑ i : Fin d,((Γᵀ*ᵥsignalRegressor p q Y U ((a+b-j.val:ℕ):ℤ)) i)^2)) := by
    let k := a+b-j.val
    have hj : j.val≤b := by have := j.isLt;omega
    have hja : j.val≤a+b := by omega
    have hak : a≤k := by dsimp [k];omega
    have hkt : k≤a+b := Nat.sub_le _ _
    rw [← Int.ofNat_sub hja]
    change (frozenCEResidual (A+outputIncrement p (T (e a)).1)
      (B+Polynomial.ofFn q (T (e a)).2) Y U R (k:ℤ))^2≤_
    rw [frozen_ce_coordinate_difference p q A B T (e a) (e k) Y U R (k:ℤ) (hCE k hak hkt)]
    have hh := GramCov.frozen_window_energy_bound e (Γᵀ*ᵥsignalRegressor p q Y U (k:ℤ)) a k hak
    have hcount : ((k-a:ℕ):ℝ)≤(b:ℝ) := by exact_mod_cast (show k-a≤b by dsimp [k];omega)
    have hprod : 0≤((∑ t ∈ Finset.Ico a k,∑ i : Fin d,(e (t+1) i-e t i)^2)*
      (∑ i : Fin d,((Γᵀ*ᵥsignalRegressor p q Y U (k:ℤ)) i)^2)) :=
      mul_nonneg (Finset.sum_nonneg (fun t _ => Finset.sum_nonneg (fun i _ => sq_nonneg _)))
        (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    exact hh.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcount hprod)
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hlag j)
  rw [← Finset.mul_sum] at hsum
  have hh := (hbound (e a) hea r ((a+b:ℕ):ℤ)).trans (mul_le_mul_of_nonneg_left hsum hK.le)
  simpa only [mul_assoc] using hh

/-- Strong and weak coordinates are kept separately in the true regressor pairing. -/
theorem strong_weak_increment_pairing (m w : ℕ) (u v : Fin (m+w) → ℝ) :
    (u ⬝ᵥv)^2≤2*((∑ i : Fin m,u (i.castAdd w)^2)*(∑ i : Fin m,v (i.castAdd w)^2)+
      (∑ j : Fin w,u (j.natAdd m)^2)*(∑ j : Fin w,v (j.natAdd m)^2)) := by
  have hd : u ⬝ᵥv=(∑ i : Fin m,u (i.castAdd w)*v (i.castAdd w))+
      (∑ j : Fin w,u (j.natAdd m)*v (j.natAdd m)) := by
    rw [dotProduct,Fin.sum_univ_add]
  rw [hd]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin m => u (i.castAdd w))
    (fun i => v (i.castAdd w))
  have hw := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin w => u (i.natAdd m))
    (fun i => v (i.natAdd m))
  nlinarith [sq_nonneg ((∑ i : Fin m,u (i.castAdd w)*v (i.castAdd w))-
    (∑ j : Fin w,u (j.natAdd m)*v (j.natAdd m)))]

/-- Actual strong/weak frozen response envelopes give the true weighted regressor-increment bound. -/
theorem weighted_increment_regressor_bound (m w : ℕ) (u v : Fin (m+w) → ℝ)
    (C B V H : ℝ) (hC : 0≤C)
    (hstrong : (∑ i : Fin m,v (i.castAdd w)^2)≤C*(1+V+H))
    (hweak : (∑ j : Fin w,v (j.natAdd m)^2)≤C*(1+B*V+H)) :
    let S := ∑ i : Fin m,u (i.castAdd w)^2
    let W := ∑ j : Fin w,u (j.natAdd m)^2
    (u ⬝ᵥv)^2≤2*C*((S+W)+(S+B*W)*V+(S+W)*H) := by
  dsimp only
  have hs0 : 0≤∑ i : Fin m,u (i.castAdd w)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hw0 : 0≤∑ j : Fin w,u (j.natAdd m)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    _ ≤ _ := strong_weak_increment_pairing m w u v
    _ ≤ 2*((∑ i : Fin m,u (i.castAdd w)^2)*(C*(1+V+H))+
        (∑ j : Fin w,u (j.natAdd m)^2)*(C*(1+B*V+H))) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hstrong hs0)
        (mul_le_mul_of_nonneg_left hweak hw0)) (by norm_num)
    _ = _ := by ring

/-- The actual change in strong coefficients over a bounded freezing window is controlled by true strong increments only. -/
theorem strong_coefficient_window_energy (m : ℕ) (β : ℕ → Fin m → ℝ)
    (a j : ℕ) (haj : a≤j) :
    (∑ i : Fin m,β j i^2)≤2*(∑ i : Fin m,β a i^2)+
      2*(m:ℝ)*((j-a:ℕ):ℝ)*(∑ t ∈ Finset.Ico a j,∑ i : Fin m,(β (t+1) i-β t i)^2) := by
  let D := ((j-a:ℕ):ℝ)*(∑ t ∈ Finset.Ico a j,∑ i : Fin m,(β (t+1) i-β t i)^2)
  have hi (i : Fin m) : β j i^2≤2*β a i^2+2*D := by
    have hh := GramCov.frozen_window_energy_bound β (Pi.single i (1:ℝ)) a j haj
    simp only [dotProduct_single,mul_one] at hh
    have hnorm : (∑ r : Fin m,((Pi.single i (1:ℝ):Fin m → ℝ) r)^2)=(1:ℝ) := by
      simp [Pi.single_apply]
    rw [hnorm,mul_one] at hh
    change (β a i-β j i)^2≤D at hh
    nlinarith [sq_nonneg (β j i-2*β a i)]
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hs
  dsimp only [D] at hs
  nlinarith

/-- Replacing beta_j by the actual beta_a isolates the extra product controlled by the supremum of update size. -/
theorem weighted_coefficient_window_bound (S W Ba Bj I : ℝ) (m b : ℕ)
    (hS : 0≤S) (hW : 0≤W) (hBj : Bj≤2*Ba+2*(m:ℝ)*(b:ℝ)*I) :
    S+Bj*W≤2*(S+Ba*W)+2*(m:ℝ)*(b:ℝ)*W*I := by
  have hh := mul_le_mul_of_nonneg_right hBj hW
  nlinarith

/-- The extra strong-change/weak-update product is controlled by the actual update supremum and the weighted increment budget. -/
theorem finite_weighted_window_noise_bound (s : Finset ℕ) (m b : ℕ)
    (S W B V : ℕ → ℝ) (Bnow Vnow K D : ℝ)
    (hsize : s.card≤b) (hS : ∀ k ∈ s,0≤S k) (hW : ∀ k ∈ s,0≤W k)
    (hB : ∀ k ∈ s,0≤B k) (hV : ∀ k ∈ s,0≤V k)
    (hVnow : 0≤Vnow) (hK : 0≤K) (hD : 0≤D)
    (hWmax : ∀ k ∈ s,W k≤D)
    (hbeta : ∀ k ∈ s,Bnow≤2*B k+2*(m:ℝ)*(b:ℝ)*(∑ r ∈ s,S r))
    (hshift : ∀ k ∈ s,Vnow≤K*V k) :
    (∑ k ∈ s,(S k+Bnow*W k)*Vnow)≤
      (2+2*(m:ℝ)*(b:ℝ)^2*D)*K*(∑ k ∈ s,(S k+B k*W k)*V k) := by
  let J : ℕ → ℝ := fun k => S k+B k*W k
  let I : ℝ := ∑ k ∈ s,S k
  let A : ℝ := ∑ k ∈ s,J k*V k
  let q : ℝ := 2*(m:ℝ)*(b:ℝ)
  have hq : 0≤q := by dsimp [q];positivity
  have hJ (k : ℕ) (hk : k∈s) : 0≤J k := add_nonneg (hS k hk) (mul_nonneg (hB k hk) (hW k hk))
  have hA : 0≤A := Finset.sum_nonneg (fun k hk => mul_nonneg (hJ k hk) (hV k hk))
  have hmain : (∑ k ∈ s,J k*Vnow)≤K*A := by
    calc
      _ ≤ ∑ k ∈ s,J k*(K*V k) := Finset.sum_le_sum (fun k hk =>
        mul_le_mul_of_nonneg_left (hshift k hk) (hJ k hk))
      _ = _ := by dsimp only [A];rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro k hk;ring
  have hI : I*Vnow≤K*A := by
    apply le_trans ?_ hmain
    dsimp only [I]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (hB k hk) (hW k hk))) hVnow
  have hWsum : (∑ k ∈ s,W k)≤(b:ℝ)*D := by
    calc
      _ ≤ ∑ _k ∈ s,D := Finset.sum_le_sum hWmax
      _ = (s.card:ℝ)*D := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) hD
  have hWsum0 : 0≤∑ k ∈ s,W k := Finset.sum_nonneg hW
  have hpoint : (∑ k ∈ s,(S k+Bnow*W k)*Vnow)≤
      2*(∑ k ∈ s,J k*Vnow)+(q*(I*Vnow))*(∑ k ∈ s,W k) := by
    calc
      _ ≤ ∑ k ∈ s,(2*J k+q*W k*I)*Vnow := by
        apply Finset.sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_right _ hVnow
        exact weighted_coefficient_window_bound (S k) (W k) (B k) Bnow I m b (hS k hk) (hW k hk) (hbeta k hk)
      _ = ∑ k ∈ s,(2*(J k*Vnow)+(q*(I*Vnow))*W k) := by
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hsecond : (q*(I*Vnow))*(∑ k ∈ s,W k)≤(q*(K*A))*((b:ℝ)*D) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hI hq) hWsum hWsum0
      (mul_nonneg hq (mul_nonneg hK hA))
  apply hpoint.trans
  calc
    _ ≤ 2*(K*A)+(q*(K*A))*((b:ℝ)*D) := add_le_add
      (mul_le_mul_of_nonneg_left hmain (by norm_num)) hsecond
    _ = _ := by dsimp [q,A,J];ring

/-- On the high probability small-update event, the entire extra product has a fixed window constant. -/
theorem finite_weighted_window_noise_small_updates (s : Finset ℕ) (m b : ℕ)
    (S W B V : ℕ → ℝ) (Bnow Vnow K D : ℝ)
    (hsize : s.card≤b) (hS : ∀ k ∈ s,0≤S k) (hW : ∀ k ∈ s,0≤W k)
    (hB : ∀ k ∈ s,0≤B k) (hV : ∀ k ∈ s,0≤V k)
    (hVnow : 0≤Vnow) (hK : 0≤K) (hD : 0≤D) (hD1 : D≤1)
    (hWmax : ∀ k ∈ s,W k≤D)
    (hbeta : ∀ k ∈ s,Bnow≤2*B k+2*(m:ℝ)*(b:ℝ)*(∑ r ∈ s,S r))
    (hshift : ∀ k ∈ s,Vnow≤K*V k) :
    (∑ k ∈ s,(S k+Bnow*W k)*Vnow)≤
      (2+2*(m:ℝ)*(b:ℝ)^2)*K*(∑ k ∈ s,(S k+B k*W k)*V k) := by
  have hh := finite_weighted_window_noise_bound s m b S W B V Bnow Vnow K D
    hsize hS hW hB hV hVnow hK hD hWmax hbeta hshift
  have hsum : 0≤∑ k ∈ s,(S k+B k*W k)*V k :=
    Finset.sum_nonneg (fun k hk => mul_nonneg (add_nonneg (hS k hk)
      (mul_nonneg (hB k hk) (hW k hk))) (hV k hk))
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ hsum
  apply mul_le_mul_of_nonneg_right _ hK
  have hm : 0≤2*(m:ℝ)*(b:ℝ)^2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hD1 hm]

/-- The strong-coordinate energy at the end of a true short window is controlled by every preceding coefficient and the same actual increment window. -/
theorem strong_coefficient_subwindow_bound (m b a j : ℕ) (β : ℕ → Fin m → ℝ)
    (haj : a≤j) (hja : j≤a+b) (k : ℕ) (hk : k∈Finset.Ico a j) :
    (∑ i : Fin m,β j i^2)≤2*(∑ i : Fin m,β k i^2)+
      2*(m:ℝ)*(b:ℝ)*(∑ r ∈ Finset.Ico a j,∑ i : Fin m,(β (r+1) i-β r i)^2) := by
  have hk' := Finset.mem_Ico.mp hk
  have hh := strong_coefficient_window_energy m β k j hk'.2.le
  have hs : (∑ r ∈ Finset.Ico k j,∑ i : Fin m,(β (r+1) i-β r i)^2)≤
      ∑ r ∈ Finset.Ico a j,∑ i : Fin m,(β (r+1) i-β r i)^2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.Ico_subset_Ico hk'.1 le_rfl
    · intro i hi hin;exact Finset.sum_nonneg (fun u _ => sq_nonneg _)
  have hc : ((j-k:ℕ):ℝ)≤(b:ℝ) := by exact_mod_cast (show j-k≤b by omega)
  have hs0 : 0≤∑ r ∈ Finset.Ico k j,∑ i : Fin m,(β (r+1) i-β r i)^2 :=
    Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have hm : 0≤2*(m:ℝ) := by positivity
  apply hh.trans
  simpa only [mul_assoc] using add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul hc hs hs0 (Nat.cast_nonneg b)) hm) (2*(∑ i : Fin m,β k i^2))

/-- The manuscript envelope, with w i denoting the source innovation w_(i+1). -/
noncomputable def sourceNoiseEnvelope (ρ : ℝ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n,ρ^(n-(i+1))*|w i|

theorem source_noise_envelope_nonneg (ρ : ℝ) (hρ : 0≤ρ) (w : ℕ → ℝ) (n : ℕ) :
    0≤sourceNoiseEnvelope ρ w n := by
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (pow_nonneg hρ _) (abs_nonneg _))

/-- Every past contribution remains in the true later envelope with its exact exponential weight. -/
theorem source_noise_envelope_future (ρ : ℝ) (hρ : 0≤ρ) (w : ℕ → ℝ)
    (j n : ℕ) (hjn : j≤n) :
    ρ^(n-j)*sourceNoiseEnvelope ρ w j≤sourceNoiseEnvelope ρ w n := by
  dsimp only [sourceNoiseEnvelope]
  rw [Finset.mul_sum]
  calc
    _ = ∑ i ∈ Finset.range j,ρ^(n-(i+1))*|w i| := by
      apply Finset.sum_congr rfl
      intro i hi
      have hij := Finset.mem_range.mp hi
      rw [←mul_assoc,←pow_add,show n-j+(j-(i+1))=n-(i+1) by omega]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjn)
      intro i hi hin
      exact mul_nonneg (pow_nonneg hρ _) (abs_nonneg _)

/-- A fixed forward shift controls every true envelope inside the bounded freezing window. -/
theorem source_noise_envelope_window_square (ρ : ℝ) (hρ : 0<ρ) (hρ1 : ρ≤1)
    (w : ℕ → ℝ) (b k j : ℕ) (hkj : k≤j) (hjk : j≤k+b) :
    (sourceNoiseEnvelope ρ w j)^2≤(ρ^b)⁻¹^2*(sourceNoiseEnvelope ρ w (k+b))^2 := by
  have hfuture := source_noise_envelope_future ρ hρ.le w j (k+b) hjk
  have hpow : ρ^b≤ρ^(k+b-j) := pow_le_pow_of_le_one hρ.le hρ1 (by omega)
  have hv := source_noise_envelope_nonneg ρ hρ.le w j
  have hprod := (mul_le_mul_of_nonneg_right hpow hv).trans hfuture
  have hpos : 0<ρ^b := pow_pos hρ b
  have hh : sourceNoiseEnvelope ρ w j≤(ρ^b)⁻¹*sourceNoiseEnvelope ρ w (k+b) := by
    rw [mul_comm (ρ^b)⁻¹]
    apply (le_mul_inv_iff₀ hpos).mpr
    simpa only [mul_comm] using hprod
  have hh0 : 0≤(ρ^b)⁻¹*sourceNoiseEnvelope ρ w (k+b) :=
    mul_nonneg (inv_nonneg.mpr hpos.le) (source_noise_envelope_nonneg ρ hρ.le w (k+b))
  simpa only [mul_pow] using pow_le_pow_left₀ hv hh 2

set_option maxHeartbeats 1000000 in
/-- The true frozen discrepancy is controlled by the original weighted update budget, the unweighted updates, and the actual response error. No strong-coefficient value or shifted envelope estimate is assumed. -/
theorem frozen_pairing_actual_weighted_window (m w b a j : ℕ)
    (e : ℕ → Fin (m+w) → ℝ) (φ : Fin (m+w) → ℝ)
    (ρ C H D : ℝ) (noise : ℕ → ℝ)
    (haj : a≤j) (hja : j≤a+b) (hρ : 0<ρ) (hρ1 : ρ≤1)
    (hC : 0≤C) (hH : 0≤H) (hD : 0≤D) (hD1 : D≤1)
    (hmax : ∀ k ∈ Finset.Ico a j,(∑ i : Fin (m+w),(e (k+1) i-e k i)^2)≤D)
    (hstrong : (∑ i : Fin m,φ (i.castAdd w)^2)≤C*(1+(sourceNoiseEnvelope ρ noise j)^2+H))
    (hweak : (∑ i : Fin w,φ (i.natAdd m)^2)≤
      C*(1+(∑ i : Fin m,e j (i.castAdd w)^2)*(sourceNoiseEnvelope ρ noise j)^2+H)) :
    let S := fun k => ∑ i : Fin m,(e (k+1) (i.castAdd w)-e k (i.castAdd w))^2
    let W := fun k => ∑ i : Fin w,(e (k+1) (i.natAdd m)-e k (i.natAdd m))^2
    let B := fun k => ∑ i : Fin m,e k (i.castAdd w)^2
    ((e a-e j) ⬝ᵥφ)^2≤2*C*(b:ℝ)*
      ((∑ k ∈ Finset.Ico a j,(S k+W k))+
       (2+2*(m:ℝ)*(b:ℝ)^2)*(ρ^b)⁻¹^2*
         (∑ k ∈ Finset.Ico a j,(S k+B k*W k)*(sourceNoiseEnvelope ρ noise (k+b))^2)+
       (b:ℝ)*D*H) := by
  let S := fun k => ∑ i : Fin m,(e (k+1) (i.castAdd w)-e k (i.castAdd w))^2
  let W := fun k => ∑ i : Fin w,(e (k+1) (i.natAdd m)-e k (i.natAdd m))^2
  let B := fun k => ∑ i : Fin m,e k (i.castAdd w)^2
  let V := fun k => (sourceNoiseEnvelope ρ noise (k+b))^2
  let Vnow := (sourceNoiseEnvelope ρ noise j)^2
  let s := Finset.Ico a j
  let K := (ρ^b)⁻¹^2
  have hS : ∀ k ∈ s,0≤S k := fun k _ => Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hW : ∀ k ∈ s,0≤W k := fun k _ => Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hB : ∀ k ∈ s,0≤B k := fun k _ => Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hV : ∀ k ∈ s,0≤V k := fun k _ => sq_nonneg _
  have hsize : s.card≤b := by dsimp only [s];rw [Nat.card_Ico];omega
  have hUmax (k : ℕ) (hk : k∈s) : S k+W k≤D := by
    have hh := hmax k hk
    rw [Fin.sum_univ_add] at hh
    exact hh
  have hWmax : ∀ k ∈ s,W k≤D := fun k hk => (le_add_of_nonneg_left (hS k hk)).trans (hUmax k hk)
  have hbeta : ∀ k ∈ s,B j≤2*B k+2*(m:ℝ)*(b:ℝ)*(∑ r ∈ s,S r) := by
    intro k hk
    exact strong_coefficient_subwindow_bound m b a j (fun n i => e n (i.castAdd w)) haj hja k hk
  have hshift : ∀ k ∈ s,Vnow≤K*V k := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    exact source_noise_envelope_window_square ρ hρ hρ1 noise b k j hk'.2.le (by omega)
  have hweighted := finite_weighted_window_noise_small_updates s m b S W B V (B j) Vnow K D
    hsize hS hW hB hV (sq_nonneg _) (sq_nonneg _) hD hD1 hWmax hbeta hshift
  have hUsum : (∑ k ∈ s,(S k+W k))≤(b:ℝ)*D := by
    calc
      _ ≤ ∑ _k ∈ s,D := Finset.sum_le_sum hUmax
      _ = (s.card:ℝ)*D := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) hD
  have hsumH : (∑ k ∈ s,(S k+W k)*H)=H*(∑ k ∈ s,(S k+W k)) := by
    rw [←Finset.sum_mul,mul_comm]
  have hpair : (∑ k ∈ s,((e (k+1)-e k) ⬝ᵥφ)^2)≤
      2*C*((∑ k ∈ s,(S k+W k))+(∑ k ∈ s,(S k+B j*W k)*Vnow)+H*(∑ k ∈ s,(S k+W k))) := by
    calc
      _ ≤ ∑ k ∈ s,2*C*((S k+W k)+(S k+B j*W k)*Vnow+(S k+W k)*H) := by
        apply Finset.sum_le_sum
        intro k hk
        exact weighted_increment_regressor_bound m w (e (k+1)-e k) φ C (B j) Vnow H
          hC hstrong hweak
      _ = _ := by rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,hsumH]
  have hpairfinal : (∑ k ∈ s,((e (k+1)-e k) ⬝ᵥφ)^2)≤
      2*C*((∑ k ∈ s,(S k+W k))+(2+2*(m:ℝ)*(b:ℝ)^2)*K*(∑ k ∈ s,(S k+B k*W k)*V k)+(b:ℝ)*D*H) := by
    apply hpair.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hC)
    exact add_le_add (add_le_add_left hweighted _) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_left hUsum hH)
  rw [GramCov.frozen_window_residual e φ a j haj,neg_sq]
  have hfirst := Finset.sum_mul_sq_le_sq_mul_sq s (fun k => (e (k+1)-e k) ⬝ᵥφ) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hfirst
  have hcard : (s.card:ℝ)≤(b:ℝ) := by exact_mod_cast hsize
  have hsum0 : 0≤∑ k ∈ s,((e (k+1)-e k) ⬝ᵥφ)^2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  calc
    _ ≤ (s.card:ℝ)*(∑ k ∈ s,((e (k+1)-e k) ⬝ᵥφ)^2) := by simpa only [mul_comm] using hfirst
    _ ≤ (b:ℝ)*(∑ k ∈ s,((e (k+1)-e k) ⬝ᵥφ)^2) := mul_le_mul_of_nonneg_right hcard hsum0
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hpairfinal (Nat.cast_nonneg b : (0:ℝ)≤(b:ℝ))
      simpa only [S,W,B,V,s,K,mul_assoc,mul_comm,mul_left_comm] using hh

noncomputable def actualCoordinateRegressor (p q d : ℕ)
    (T : (Fin d → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (Y U : Signal) (n : ℕ) : Fin d → ℝ :=
  (((signedParameterEquiv p q).toLinearMap.comp T).toMatrix')ᵀ*ᵥsignalRegressor p q Y U (n:ℤ)

set_option maxHeartbeats 1200000 in
/-- Both true annihilator remainders, from the original CE equations, are bounded by the same actual weighted update window and response error. -/
theorem actual_annihilator_joint_weighted_window (p q m w : ℕ) (A B : ℝ[X])
    (hA : (A-1).natDegree≤p) (hB : B.natDegree<q)
    (T : (Fin (m+w) → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (δ ρ C : ℝ) (hδ : 0≤δ) (hρ : 0<ρ) (hρ1 : ρ≤1) (hC : 0≤C) :
    ∃ K : ℝ,0<K ∧ ∀ (a : ℕ) (e : ℕ → Fin (m+w) → ℝ) (Y U R : Signal)
      (noise H : ℕ → ℝ) (D : ℝ),
      let b := p+q-1
      let φ := actualCoordinateRegressor p q (m+w) T Y U
      let S := fun k => ∑ i : Fin m,(e (k+1) (i.castAdd w)-e k (i.castAdd w))^2
      let W := fun k => ∑ i : Fin w,(e (k+1) (i.natAdd m)-e k (i.natAdd m))^2
      let Bβ := fun k => ∑ i : Fin m,e k (i.castAdd w)^2
      ‖WithLp.toLp 2 (e a)‖≤δ → 0≤D → D≤1 →
      (∀ k ∈ Finset.Ico a (a+b),(∑ i : Fin (m+w),(e (k+1) i-e k i)^2)≤D) →
      (∀ k,a≤k → k≤a+b → 0≤H k) →
      (∀ k,a≤k → k≤a+b →
        polynomialFilter (B+Polynomial.ofFn q (T (e k)).2) U (k:ℤ)-
          polynomialFilter (A+outputIncrement p (T (e k)).1-1) Y (k:ℤ)=R (k:ℤ)) →
      (∀ k,a≤k → k≤a+b → (∑ i : Fin m,φ k (i.castAdd w)^2)≤C*(1+(sourceNoiseEnvelope ρ noise k)^2+H k)) →
      (∀ k,a≤k → k≤a+b → (∑ i : Fin w,φ k (i.natAdd m)^2)≤
        C*(1+Bβ k*(sourceNoiseEnvelope ρ noise k)^2+H k)) →
      let Γ := ((signedParameterEquiv p q).toLinearMap.comp T).toMatrix'
      let P := A*(B+Polynomial.ofFn q (T (e a)).2)-B*(A+outputIncrement p (T (e a)).1-1)
      let r := frozenCEResidual (A+outputIncrement p (T (e a)).1) (B+Polynomial.ofFn q (T (e a)).2) Y U R
      let ζφ := Γᵀ*ᵥ(fun h => polynomialFilter (rawReferencePolynomial p q A B h) r ((a+b:ℕ):ℤ))
      (∑ i,ζφ i^2)+(polynomialFilter P r ((a+b:ℕ):ℤ)-e a ⬝ᵥζφ)^2≤
        K*(2*C*(b:ℝ))*
          (((b+1:ℕ):ℝ)*(∑ k ∈ Finset.Ico a (a+b),(S k+W k))+
           ((b+1:ℕ):ℝ)*(2+2*(m:ℝ)*(b:ℝ)^2)*(ρ^b)⁻¹^2*
             (∑ k ∈ Finset.Ico a (a+b),(S k+Bβ k*W k)*(sourceNoiseEnvelope ρ noise (k+b))^2)+
           (b:ℝ)*D*(∑ j : Fin (b+1),H (a+b-j.val))) := by
  obtain ⟨K,hK,hbound⟩ := actual_annihilator_remainder_window_bound p q (m+w) A B hA hB T δ hδ
  refine ⟨K,hK,?_⟩
  intro a e Y U R noise H D
  dsimp only
  intro hea hD hD1 hmax hH hCE hstrong hweak
  let b := p+q-1
  let φ := actualCoordinateRegressor p q (m+w) T Y U
  let S := fun k => ∑ i : Fin m,(e (k+1) (i.castAdd w)-e k (i.castAdd w))^2
  let W := fun k => ∑ i : Fin w,(e (k+1) (i.natAdd m)-e k (i.natAdd m))^2
  let Bβ := fun k => ∑ i : Fin m,e k (i.castAdd w)^2
  let s := Finset.Ico a (a+b)
  let J := ∑ k ∈ s,(S k+Bβ k*W k)*(sourceNoiseEnvelope ρ noise (k+b))^2
  let Q := ∑ k ∈ s,(S k+W k)
  let M := (2+2*(m:ℝ)*(b:ℝ)^2)*(ρ^b)⁻¹^2
  let r := frozenCEResidual (A+outputIncrement p (T (e a)).1) (B+Polynomial.ofFn q (T (e a)).2) Y U R
  have hM : 0≤M := by dsimp [M];positivity
  have hscale : 0≤2*C*(b:ℝ) := by positivity
  have hlag (i : Fin (b+1)) : r (((a+b:ℕ):ℤ)-(i.val:ℤ))^2≤
      (2*C*(b:ℝ))*(Q+M*J+(b:ℝ)*D*H (a+b-i.val)) := by
    let j := a+b-i.val
    have hi : i.val≤b := by have := i.isLt;omega
    have hia : i.val≤a+b := by omega
    have haj : a≤j := by dsimp [j];omega
    have hja : j≤a+b := Nat.sub_le _ _
    have hmax' : ∀ k ∈ Finset.Ico a j,(∑ u : Fin (m+w),(e (k+1) u-e k u)^2)≤D := by
      intro k hk
      exact hmax k ((Finset.Ico_subset_Ico le_rfl hja) hk)
    have hh := frozen_pairing_actual_weighted_window m w b a j e (φ j) ρ C (H j) D noise
      haj hja hρ hρ1 hC (hH j haj hja) hD hD1 hmax' (hstrong j haj hja) (hweak j haj hja)
    have hQ : (∑ k ∈ Finset.Ico a j,(S k+W k))≤Q := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl hja)
      intro k hk hkn
      exact add_nonneg (Finset.sum_nonneg (fun u _ => sq_nonneg _)) (Finset.sum_nonneg (fun u _ => sq_nonneg _))
    have hJ : (∑ k ∈ Finset.Ico a j,(S k+Bβ k*W k)*(sourceNoiseEnvelope ρ noise (k+b))^2)≤J := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl hja)
      intro k hk hkn
      exact mul_nonneg (add_nonneg (Finset.sum_nonneg (fun u _ => sq_nonneg _))
        (mul_nonneg (Finset.sum_nonneg (fun u _ => sq_nonneg _)) (Finset.sum_nonneg (fun u _ => sq_nonneg _)))) (sq_nonneg _)
    have hright : Q+M*J+(b:ℝ)*D*H j≥
        (∑ k ∈ Finset.Ico a j,(S k+W k))+M*
          (∑ k ∈ Finset.Ico a j,(S k+Bβ k*W k)*(sourceNoiseEnvelope ρ noise (k+b))^2)+(b:ℝ)*D*H j :=
      add_le_add_right (add_le_add hQ (mul_le_mul_of_nonneg_left hJ hM)) _
    rw [←Int.ofNat_sub hia]
    change (frozenCEResidual (A+outputIncrement p (T (e a)).1)
      (B+Polynomial.ofFn q (T (e a)).2) Y U R (j:ℤ))^2≤_
    rw [frozen_ce_coordinate_difference p q A B T (e a) (e j) Y U R (j:ℤ) (hCE j haj hja)]
    exact hh.trans (mul_le_mul_of_nonneg_left hright hscale)
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hlag i)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,
    ←Finset.mul_sum] at hsum
  have htotal := (hbound (e a) hea r ((a+b:ℕ):ℤ)).trans (mul_le_mul_of_nonneg_left hsum hK.le)
  simpa only [S,W,Bβ,J,Q,M,s,mul_assoc] using htotal

/-- Every actual update is used by at most b freezing windows, with the strict update endpoint N-1 retained. -/
theorem freezing_update_windows_sum (b N : ℕ) (F : ℕ → ℝ) (hF : ∀ k,0≤F k) :
    (∑ a ∈ Finset.range (N-b),∑ k ∈ Finset.Ico a (a+b),F k)≤
      (b:ℝ)*(∑ k ∈ Finset.range (N-1),F k) := by
  have hw (a : ℕ) : (∑ k ∈ Finset.Ico a (a+b),F k)=∑ i ∈ Finset.range b,F (a+i) := by
    rw [Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  simp_rw [hw]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i ∈ Finset.range b,∑ k ∈ Finset.range (N-1),F k := by
      apply Finset.sum_le_sum
      intro i hi
      have hinj : Set.InjOn (fun a : ℕ => a+i) (Finset.range (N-b)) := by
        intro a ha c hc he
        dsimp at he
        omega
      rw [←Finset.sum_image (f:=F) (g:=fun a : ℕ => a+i) hinj]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hk
        have ha' := Finset.mem_range.mp ha
        have hi' := Finset.mem_range.mp hi
        apply Finset.mem_range.mpr
        omega
      · intro k hk hkn;exact hF k
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

/-- Every actual response-error value is used by at most b+1 finite remainder windows. -/
theorem freezing_response_windows_sum (b N : ℕ) (H : ℕ → ℝ) (hH : ∀ k,0≤H k) :
    (∑ a ∈ Finset.range (N-b),∑ i : Fin (b+1),H (a+b-i.val))≤
      ((b+1:ℕ):ℝ)*(∑ k ∈ Finset.range N,H k) := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i : Fin (b+1),∑ k ∈ Finset.range N,H k := by
      apply Finset.sum_le_sum
      intro i hi
      have hib : i.val≤b := by have := i.isLt;omega
      have hinj : Set.InjOn (fun a : ℕ => a+b-i.val) (Finset.range (N-b)) := by
        intro a ha c hc he
        dsimp at he
        omega
      rw [←Finset.sum_image (f:=H) (g:=fun a : ℕ => a+b-i.val) hinj]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hk
        have ha' := Finset.mem_range.mp ha
        apply Finset.mem_range.mpr
        omega
      · intro k hk hkn;exact hH k
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Summing the actual pointwise joint-remainder estimate preserves both source update budgets and the common response-error term. -/
theorem joint_remainder_windows_sum (b N : ℕ) (E U J H : ℕ → ℝ) (K C M D : ℝ)
    (hK : 0≤K) (hC : 0≤C) (hM : 0≤M) (hD : 0≤D)
    (hU : ∀ k,0≤U k) (hJ : ∀ k,0≤J k) (hH : ∀ k,0≤H k)
    (hlocal : ∀ a ∈ Finset.range (N-b),
      E a≤K*(2*C*(b:ℝ))*(((b+1:ℕ):ℝ)*(∑ k ∈ Finset.Ico a (a+b),U k)+
        ((b+1:ℕ):ℝ)*M*(∑ k ∈ Finset.Ico a (a+b),J k)+
        (b:ℝ)*D*(∑ i : Fin (b+1),H (a+b-i.val)))) :
    (∑ a ∈ Finset.range (N-b),E a)≤K*(2*C*(b:ℝ))*
      (((b+1:ℕ):ℝ)*(b:ℝ)*(∑ k ∈ Finset.range (N-1),U k)+
       ((b+1:ℕ):ℝ)*M*(b:ℝ)*(∑ k ∈ Finset.range (N-1),J k)+
       (b:ℝ)*D*((b+1:ℕ):ℝ)*(∑ k ∈ Finset.range N,H k)) := by
  have hs := Finset.sum_le_sum hlocal
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at hs
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0≤K*(2*C*(b:ℝ)))
  have hu := mul_le_mul_of_nonneg_left (freezing_update_windows_sum b N U hU) (Nat.cast_nonneg (b+1) : (0:ℝ)≤((b+1:ℕ):ℝ))
  have hj := mul_le_mul_of_nonneg_left (freezing_update_windows_sum b N J hJ) (show 0≤((b+1:ℕ):ℝ)*M by positivity)
  have hh := mul_le_mul_of_nonneg_left (freezing_response_windows_sum b N H hH) (show 0≤(b:ℝ)*D by positivity)
  simpa only [mul_assoc] using add_le_add (add_le_add hu hj) hh

noncomputable def actualJointRemainderEnergy (p q d : ℕ) (A B : ℝ[X])
    (T : (Fin d → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (e : ℕ → Fin d → ℝ) (Y U R : Signal) (a : ℕ) : ℝ :=
  let b := p+q-1
  let Γ := ((signedParameterEquiv p q).toLinearMap.comp T).toMatrix'
  let P := A*(B+Polynomial.ofFn q (T (e a)).2)-B*(A+outputIncrement p (T (e a)).1-1)
  let r := frozenCEResidual (A+outputIncrement p (T (e a)).1) (B+Polynomial.ofFn q (T (e a)).2) Y U R
  let ζφ := Γᵀ*ᵥ(fun h => polynomialFilter (rawReferencePolynomial p q A B h) r ((a+b:ℕ):ℤ))
  (∑ i,ζφ i^2)+(polynomialFilter P r ((a+b:ℕ):ℤ)-e a ⬝ᵥζφ)^2

set_option maxHeartbeats 1200000 in
/-- The source's two genuine remainder energies, uniformly on an arbitrary finite stopped prefix, reduce to the actual weighted and unweighted updates and the actual eta energy. -/
theorem actual_annihilator_joint_weighted_prefix (p q m w : ℕ) (A B : ℝ[X])
    (hA : (A-1).natDegree≤p) (hB : B.natDegree<q)
    (T : (Fin (m+w) → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (δ ρ C : ℝ) (hδ : 0≤δ) (hρ : 0<ρ) (hρ1 : ρ≤1) (hC : 0≤C) :
    ∃ K : ℝ,0<K ∧ ∀ (N : ℕ) (e η : ℕ → Fin (m+w) → ℝ) (Y U R : Signal)
      (noise : ℕ → ℝ) (D : ℝ),
      let b := p+q-1
      let φ := actualCoordinateRegressor p q (m+w) T Y U
      let S := fun k => ∑ i : Fin m,(e (k+1) (i.castAdd w)-e k (i.castAdd w))^2
      let W := fun k => ∑ i : Fin w,(e (k+1) (i.natAdd m)-e k (i.natAdd m))^2
      let Bβ := fun k => ∑ i : Fin m,e k (i.castAdd w)^2
      (∀ a<N-b,‖WithLp.toLp 2 (e a)‖≤δ) → 0≤D → D≤1 →
      (∀ k<N-1,(∑ i : Fin (m+w),(e (k+1) i-e k i)^2)≤D) →
      (∀ k<N,polynomialFilter (B+Polynomial.ofFn q (T (e k)).2) U (k:ℤ)-
          polynomialFilter (A+outputIncrement p (T (e k)).1-1) Y (k:ℤ)=R (k:ℤ)) →
      (∀ k<N,(∑ i : Fin m,φ k (i.castAdd w)^2)≤
        C*(1+(sourceNoiseEnvelope ρ noise k)^2+(∑ i : Fin (m+w),η k i^2))) →
      (∀ k<N,(∑ i : Fin w,φ k (i.natAdd m)^2)≤
        C*(1+Bβ k*(sourceNoiseEnvelope ρ noise k)^2+(∑ i : Fin (m+w),η k i^2))) →
      (∑ a ∈ Finset.range (N-b),actualJointRemainderEnergy p q (m+w) A B T e Y U R a)≤
        K*(2*C*(b:ℝ))*
          (((b+1:ℕ):ℝ)*(b:ℝ)*(∑ k ∈ Finset.range (N-1),(S k+W k))+
           ((b+1:ℕ):ℝ)*(2+2*(m:ℝ)*(b:ℝ)^2)*(ρ^b)⁻¹^2*(b:ℝ)*
             (∑ k ∈ Finset.range (N-1),(S k+Bβ k*W k)*(sourceNoiseEnvelope ρ noise (k+b))^2)+
           (b:ℝ)*D*((b+1:ℕ):ℝ)*(∑ k ∈ Finset.range N,∑ i : Fin (m+w),η k i^2)) := by
  obtain ⟨K,hK,hwindow⟩ := actual_annihilator_joint_weighted_window p q m w A B hA hB T δ ρ C hδ hρ hρ1 hC
  refine ⟨K,hK,?_⟩
  intro N e η Y U R noise D
  dsimp only
  intro hball hD hD1 hmax hCE hstrong hweak
  let b := p+q-1
  let S := fun k => ∑ i : Fin m,(e (k+1) (i.castAdd w)-e k (i.castAdd w))^2
  let W := fun k => ∑ i : Fin w,(e (k+1) (i.natAdd m)-e k (i.natAdd m))^2
  let Bβ := fun k => ∑ i : Fin m,e k (i.castAdd w)^2
  let Ubudget := fun k => S k+W k
  let Jbudget := fun k => (S k+Bβ k*W k)*(sourceNoiseEnvelope ρ noise (k+b))^2
  let H := fun k => ∑ i : Fin (m+w),η k i^2
  let M := (2+2*(m:ℝ)*(b:ℝ)^2)*(ρ^b)⁻¹^2
  have hU : ∀ k,0≤Ubudget k := fun k => add_nonneg
    (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have hJ : ∀ k,0≤Jbudget k := fun k => mul_nonneg (add_nonneg
    (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (mul_nonneg
      (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (Finset.sum_nonneg (fun i _ => sq_nonneg _)))) (sq_nonneg _)
  have hH : ∀ k,0≤H k := fun k => Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hl : ∀ a ∈ Finset.range (N-b),actualJointRemainderEnergy p q (m+w) A B T e Y U R a≤
      K*(2*C*(b:ℝ))*(((b+1:ℕ):ℝ)*(∑ k ∈ Finset.Ico a (a+b),Ubudget k)+
        ((b+1:ℕ):ℝ)*M*(∑ k ∈ Finset.Ico a (a+b),Jbudget k)+
        (b:ℝ)*D*(∑ i : Fin (b+1),H (a+b-i.val))) := by
    intro a ha
    have ha' := Finset.mem_range.mp ha
    have hab : a+b<N := by omega
    have hh := hwindow a e Y U R noise H D (hball a ha') hD hD1
      (fun k hk => hmax k (by have := (Finset.mem_Ico.mp hk).2;omega))
      (fun k hk hkb => hH k)
      (fun k hk hkb => hCE k (by omega))
      (fun k hk hkb => hstrong k (by omega))
      (fun k hk hkb => hweak k (by omega))
    simpa only [actualJointRemainderEnergy,b,S,W,Bβ,Ubudget,Jbudget,M,mul_assoc] using hh
  have hh := joint_remainder_windows_sum b N
    (actualJointRemainderEnergy p q (m+w) A B T e Y U R) Ubudget Jbudget H K C M D
    hK.le hC (by dsimp [M];positivity) hD hU hJ hH hl
  simpa only [S,W,Bβ,Ubudget,Jbudget,H,M,mul_assoc] using hh

end GramCov.SourceWeak
