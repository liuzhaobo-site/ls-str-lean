import Paper.B2Polynomial
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false
namespace GramCov.SourceWeak
open Polynomial Matrix Module
open scoped BigOperators

/-- Exact polynomial kernel before imposing coefficient support. -/
theorem coprime_numerator_kernel (Ac Bc dA dB : ℝ[X])
    (hcop : IsCoprime Ac Bc) (hBc : Bc ≠ 0) :
    Bc*dA-Ac*dB=0 ↔ ∃ G : ℝ[X], dA=Ac*G ∧ dB=Bc*G := by
  constructor
  · intro he
    have heq : Bc*dA=Ac*dB := sub_eq_zero.mp he
    have hd : Bc ∣ Ac*dB := ⟨dA,heq.symm⟩
    obtain ⟨G,hG⟩ := hcop.symm.dvd_of_dvd_mul_left hd
    refine ⟨G,?_,hG⟩
    apply mul_left_cancel₀ hBc
    calc Bc*dA=Ac*dB := heq
         _=Bc*(Ac*G) := by rw [hG]; ring
  · rintro ⟨G,rfl,rfl⟩
    ring

/-- The actual source order condition controls the kernel multiplier, including Ac=0. -/
theorem kernel_multiplier_degree (p q k : ℕ) (Ac Bc G : ℝ[X])
    (hBc : Bc≠0) (hdegA : (Ac*G).natDegree≤p)
    (hdegB : (Bc*G).natDegree<q)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q) :
    G.natDegree≤k := by
  by_cases hG : G=0
  · simp [hG]
  rcases htight with ⟨hAc,heq⟩ | heq
  · rw [Polynomial.natDegree_mul hAc hG] at hdegA
    omega
  · rw [Polynomial.natDegree_mul hBc hG] at hdegB
    omega

/-- Exact finite kernel; no invisibility direction is discarded at the prescribed orders. -/
theorem finite_numerator_kernel (p q k : ℕ) (Ac Bc dA dB : ℝ[X])
    (hcop : IsCoprime Ac Bc) (hBc : Bc≠0)
    (hdegA : dA.natDegree≤p) (hdegB : dB.natDegree<q)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q) :
    Bc*dA-Ac*dB=0 ↔ ∃ g : Fin (k+1) → ℝ,
      dA=Ac*Polynomial.ofFn (k+1) g ∧ dB=Bc*Polynomial.ofFn (k+1) g := by
  rw [coprime_numerator_kernel Ac Bc dA dB hcop hBc]
  constructor
  · rintro ⟨G,hA,hB⟩
    have hg : G.natDegree<k+1 := by
      have := kernel_multiplier_degree p q k Ac Bc G hBc (by simpa [← hA] using hdegA)
        (by simpa [← hB] using hdegB) htight
      omega
    refine ⟨Polynomial.toFn (k+1) G,?_,?_⟩ <;>
      rw [Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hg]
    · exact hA
    · exact hB
  · rintro ⟨g,hA,hB⟩
    exact ⟨Polynomial.ofFn (k+1) g,hA,hB⟩


noncomputable def outputIncrement (p : ℕ) (a : Fin p → ℝ) : ℝ[X] :=
  X*Polynomial.ofFn p a

noncomputable def numeratorLinear (p q : ℕ) (Ac Bc : ℝ[X]) :
    ((Fin p → ℝ) × (Fin q → ℝ)) →ₗ[ℝ] ℝ[X] where
  toFun x := Bc*outputIncrement p x.1-Ac*Polynomial.ofFn q x.2
  map_add' x y := by simp [outputIncrement,mul_add]; ring
  map_smul' c x := by simp [outputIncrement,smul_sub]

noncomputable def numeratorCoefficientMap (p q m : ℕ) (Ac Bc : ℝ[X]) :
    ((Fin p → ℝ) × (Fin q → ℝ)) →ₗ[ℝ] (Fin m → ℝ) :=
  (LinearMap.pi (fun i : Fin m => Polynomial.lcoeff ℝ (i.val+1))).comp
    (numeratorLinear p q Ac Bc)

noncomputable def weakCoefficientMap (p q k : ℕ) (Ac Bc : ℝ[X]) :
    (Fin (k+1) → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)) where
  toFun g := ((fun i => (Ac*Polynomial.ofFn (k+1) g).coeff (i.val+1)),
    (fun j => (Bc*Polynomial.ofFn (k+1) g).coeff j.val))
  map_add' g h := by ext <;> simp [mul_add]
  map_smul' c g := by ext <;> simp

theorem output_increment_degree (p : ℕ) (a : Fin p → ℝ) :
    (outputIncrement p a).natDegree≤p := by
  by_cases hp : p=0
  · subst p; simp [outputIncrement]
  have ha := Polynomial.ofFn_natDegree_lt (Nat.one_le_iff_ne_zero.mpr hp) a
  have hh := Polynomial.natDegree_mul_le (p:=(X:ℝ[X])) (q:=Polynomial.ofFn p a)
  simp only [Polynomial.natDegree_X] at hh
  dsimp [outputIncrement]
  omega

theorem output_increment_zero_constant (p : ℕ) (a : Fin p → ℝ) :
    (outputIncrement p a).coeff 0=0 := by
  simp [outputIncrement]

theorem actual_numerator_degree (p q m k : ℕ) (Ac Bc : ℝ[X])
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q)
    (hsize : m+k+1=p+q) (x : (Fin p → ℝ) × (Fin q → ℝ)) :
    (numeratorLinear p q Ac Bc x).natDegree≤m := by
  have hxA := output_increment_degree p x.1
  have hq : 1≤q := by omega
  have hxB := Polynomial.ofFn_natDegree_lt hq x.2
  have h1 := Polynomial.natDegree_mul_le (p:=Bc) (q:=outputIncrement p x.1)
  have hb1 : (Bc*outputIncrement p x.1).natDegree≤m := by omega
  have hb2 : (Ac*Polynomial.ofFn q x.2).natDegree≤m := by
    rcases hA with hzero|hh
    · simp [hzero]
    · have h2 := Polynomial.natDegree_mul_le (p:=Ac) (q:=Polynomial.ofFn q x.2)
      omega
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le hb1 hb2)

theorem actual_numerator_zero_constant (p q : ℕ) (Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (x : (Fin p → ℝ) × (Fin q → ℝ)) :
    (numeratorLinear p q Ac Bc x).coeff 0=0 := by
  simp [numeratorLinear,outputIncrement,Polynomial.mul_coeff_zero,hAc]

theorem numerator_coefficient_zero_iff (p q m k : ℕ) (Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (x : (Fin p → ℝ) × (Fin q → ℝ)) :
    numeratorCoefficientMap p q m Ac Bc x=0 ↔ numeratorLinear p q Ac Bc x=0 := by
  constructor
  · intro hx
    apply Polynomial.ext
    intro j
    cases j with
    | zero => exact actual_numerator_zero_constant p q Ac Bc hAc x
    | succ j =>
      by_cases hj : j<m
      · have he := congrFun hx ⟨j,hj⟩
        simpa [numeratorCoefficientMap] using he
      · have hd := actual_numerator_degree p q m k Ac Bc hA hB hsize x
        simpa using Polynomial.coeff_eq_zero_of_natDegree_lt (p:=numeratorLinear p q Ac Bc x)
          (show (numeratorLinear p q Ac Bc x).natDegree<j+1 by omega)
  · intro hx
    ext i
    change (numeratorLinear p q Ac Bc x).coeff (i.val+1)=0
    rw [hx]
    simp

theorem weak_coefficient_realizes (p q k : ℕ) (Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (g : Fin (k+1) → ℝ) :
    outputIncrement p (weakCoefficientMap p q k Ac Bc g).1=Ac*Polynomial.ofFn (k+1) g ∧
    Polynomial.ofFn q (weakCoefficientMap p q k Ac Bc g).2=Bc*Polynomial.ofFn (k+1) g := by
  have hg := Polynomial.ofFn_natDegree_lt (show 1≤k+1 by omega) g
  have hdegA : (Ac*Polynomial.ofFn (k+1) g).natDegree≤p := by
    rcases hA with hzero|hh
    · simp [hzero]
    · have hmul := Polynomial.natDegree_mul_le (p:=Ac) (q:=Polynomial.ofFn (k+1) g)
      omega
  have hdegB : (Bc*Polynomial.ofFn (k+1) g).natDegree<q := by
    have hmul := Polynomial.natDegree_mul_le (p:=Bc) (q:=Polynomial.ofFn (k+1) g)
    omega
  constructor
  · simpa [outputIncrement,weakCoefficientMap,finitePolynomial,nonconstantCoefficients] using
      polynomial_from_nonconstant_coefficients p (Ac*Polynomial.ofFn (k+1) g)
        (by simp [Polynomial.mul_coeff_zero,hAc]) hdegA
  · simpa [weakCoefficientMap,Polynomial.toFn] using
      Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hdegB


theorem weak_coefficient_injective (p q k : ℕ) (Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q) :
    Function.Injective (weakCoefficientMap p q k Ac Bc) := by
  intro g h he
  have hb := congrArg (fun x : (Fin p → ℝ) × (Fin q → ℝ) => Polynomial.ofFn q x.2) he
  dsimp only at hb
  rw [(weak_coefficient_realizes p q k Ac Bc hAc hA hB g).2,
      (weak_coefficient_realizes p q k Ac Bc hAc hA hB h).2] at hb
  exact Polynomial.injective_ofFn (k+1) (mul_left_cancel₀ hBc hb)

theorem actual_kernel_eq_weak_range (p q m k : ℕ) (Ac Bc : ℝ[X])
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q)
    (hsize : m+k+1=p+q) :
    LinearMap.ker (numeratorCoefficientMap p q m Ac Bc)=
      LinearMap.range (weakCoefficientMap p q k Ac Bc) := by
  ext x
  change numeratorCoefficientMap p q m Ac Bc x=0 ↔ ∃ g,weakCoefficientMap p q k Ac Bc g=x
  rw [numerator_coefficient_zero_iff p q m k Ac Bc hAc hA hB hsize]
  constructor
  · intro he
    have hq : 1≤q := by omega
    obtain ⟨g,hga,hgb⟩ := (finite_numerator_kernel p q k Ac Bc
      (outputIncrement p x.1) (Polynomial.ofFn q x.2) hcop hBc
      (output_increment_degree p x.1) (Polynomial.ofFn_natDegree_lt hq x.2) htight).mp he
    refine ⟨g,?_⟩
    apply Prod.ext
    · funext i
      have hh := congrArg (fun P : ℝ[X] => P.coeff (i.val+1)) hga
      simpa [outputIncrement,weakCoefficientMap,Polynomial.coeff_X_mul,
        Polynomial.ofFn_coeff_eq_val_of_lt _ i.isLt] using hh.symm
    · funext j
      have hh := congrArg (fun P : ℝ[X] => P.coeff j.val) hgb
      simpa [weakCoefficientMap,Polynomial.ofFn_coeff_eq_val_of_lt _ j.isLt] using hh.symm
  · rintro ⟨g,rfl⟩
    change Bc*outputIncrement p (weakCoefficientMap p q k Ac Bc g).1-
      Ac*Polynomial.ofFn q (weakCoefficientMap p q k Ac Bc g).2=0
    rw [(weak_coefficient_realizes p q k Ac Bc hAc hA hB g).1,
      (weak_coefficient_realizes p q k Ac Bc hAc hA hB g).2]
    ring

theorem actual_numerator_surjective (p q m k : ℕ) (Ac Bc : ℝ[X])
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q)
    (hsize : m+k+1=p+q) :
    Function.Surjective (numeratorCoefficientMap p q m Ac Bc) := by
  have hk := actual_kernel_eq_weak_range p q m k Ac Bc hcop hAc hBc hA hB htight hsize
  have hi := weak_coefficient_injective p q k Ac Bc hAc hBc hA hB
  have hw : finrank ℝ (LinearMap.range (weakCoefficientMap p q k Ac Bc))=k+1 := by
    rw [LinearMap.finrank_range_of_inj hi]
    simp
  have hd := (numeratorCoefficientMap p q m Ac Bc).finrank_range_add_finrank_ker
  rw [hk,hw] at hd
  simp only [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  omega


noncomputable def splitCoefficientMap (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) :
    ((Fin m → ℝ) × (Fin (k+1) → ℝ)) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)) where
  toFun x := S x.1+weakCoefficientMap p q k Ac Bc x.2
  map_add' x y := by simp; abel
  map_smul' c x := by simp [smul_add]

theorem canonical_split_bijective (p q m k : ℕ) (Ac Bc : ℝ[X])
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q)
    (hsize : m+k+1=p+q)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id) :
    Function.Bijective (splitCoefficientMap p q m k Ac Bc S) := by
  let T := numeratorCoefficientMap p q m Ac Bc
  let W := weakCoefficientMap p q k Ac Bc
  have hk : LinearMap.ker T=LinearMap.range W :=
    actual_kernel_eq_weak_range p q m k Ac Bc hcop hAc hBc hA hB htight hsize
  have hWi : Function.Injective W := weak_coefficient_injective p q k Ac Bc hAc hBc hA hB
  have hSb : ∀ β,T (S β)=β := by
    intro β
    exact congrArg (fun f : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) => f β) hS
  have hW : ∀ α,T (W α)=0 := by
    intro α
    apply LinearMap.mem_ker.mp
    rw [hk]
    exact ⟨α,rfl⟩
  constructor
  · intro x y hx
    change S x.1+W x.2=S y.1+W y.2 at hx
    have hβ := congrArg T hx
    simp only [map_add,hSb,hW,add_zero] at hβ
    apply Prod.ext hβ
    apply hWi
    rw [hβ] at hx
    exact add_left_cancel hx
  · intro x
    have hr : x-S (T x)∈LinearMap.ker T := by
      change T (x-S (T x))=0
      simp only [map_sub,hSb,sub_self]
    rw [hk] at hr
    obtain ⟨α,hα⟩ := hr
    refine ⟨(T x,α),?_⟩
    change S (T x)+W α=x
    rw [hα]
    abel

theorem canonical_strong_numerator (p q m k : ℕ) (Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (β : Fin m → ℝ) :
    Bc*outputIncrement p (S β).1-Ac*Polynomial.ofFn q (S β).2=X*Polynomial.ofFn m β := by
  have hp := polynomial_from_nonconstant_coefficients m (numeratorLinear p q Ac Bc (S β))
    (actual_numerator_zero_constant p q Ac Bc hAc (S β))
    (actual_numerator_degree p q m k Ac Bc hA hB hsize (S β))
  change X*Polynomial.ofFn m (numeratorCoefficientMap p q m Ac Bc (S β))=
    Bc*outputIncrement p (S β).1-Ac*Polynomial.ofFn q (S β).2 at hp
  have hSb : numeratorCoefficientMap p q m Ac Bc (S β)=β :=
    congrArg (fun f : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) => f β) hS
  rw [hSb] at hp
  exact hp.symm

/-- Actual monomial preimages, complete weak columns, and the realized strong numerator. -/
theorem exists_canonical_strong_weak_coordinates (p q m k : ℕ) (Ac Bc : ℝ[X])
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q)
    (hsize : m+k+1=p+q) :
    ∃ S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)),
      (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id ∧
      Function.Bijective (splitCoefficientMap p q m k Ac Bc S) ∧
      ∀ β : Fin m → ℝ,
        Bc*outputIncrement p (S β).1-Ac*Polynomial.ofFn q (S β).2=X*Polynomial.ofFn m β := by
  have hs := actual_numerator_surjective p q m k Ac Bc hcop hAc hBc hA hB htight hsize
  obtain ⟨S,hS⟩ := (numeratorCoefficientMap p q m Ac Bc).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  exact ⟨S,hS,canonical_split_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS,
    canonical_strong_numerator p q m k Ac Bc hAc hA hB hsize S hS⟩


noncomputable def signedParameterEquiv (p q : ℕ) :
    ((Fin p → ℝ) × (Fin q → ℝ)) ≃ₗ[ℝ] (Fin p ⊕ Fin q → ℝ) where
  toFun x := Sum.elim (fun i => -x.1 i) (fun j => x.2 j)
  invFun x := ((fun i => -x (Sum.inl i)),(fun j => x (Sum.inr j)))
  left_inv x := by ext <;> simp
  right_inv x := by funext a; cases a <;> simp
  map_add' x y := by
    funext a
    cases a with
    | inl i =>
      change -(x.1 i+y.1 i)=(-x.1 i)+(-y.1 i)
      ring
    | inr j => rfl
  map_smul' c x := by funext a; cases a <;> simp

noncomputable def fullCoordinateMap (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) :
    (Fin m ⊕ Fin (k+1) → ℝ) →ₗ[ℝ] (Fin p ⊕ Fin q → ℝ) :=
  (signedParameterEquiv p q).toLinearMap.comp
    ((splitCoefficientMap p q m k Ac Bc S).comp
      (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin (k+1)) ℝ ℝ).toLinearMap)

theorem full_coordinate_bijective (p q m k : ℕ) (Ac Bc : ℝ[X])
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q)
    (hsize : m+k+1=p+q)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id) :
    Function.Bijective (fullCoordinateMap p q m k Ac Bc S) := by
  exact (signedParameterEquiv p q).bijective.comp
    ((canonical_split_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS).comp
      (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin (k+1)) ℝ ℝ).bijective)

theorem ofFn_coordinate_basis (n : ℕ) (i : Fin n) :
    Polynomial.ofFn n (fun j : Fin n => if j=i then (1:ℝ) else 0)=X^i.val := by
  ext j
  by_cases hj : j<n
  · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hj,Polynomial.coeff_X_pow]
    simp only [Fin.ext_iff]
  · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hj),Polynomial.coeff_X_pow]
    have hne : j≠i.val := by have hi := i.isLt; omega
    simp [hne]

/-- Its weak columns are the actual source columns, including the output sign. -/
theorem full_coordinate_weak_columns (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (a : Fin p ⊕ Fin q) (i : Fin (k+1)) :
    LinearMap.toMatrix' (fullCoordinateMap p q m k Ac Bc S) a (Sum.inr i)=
      weakDirectionMatrix p q k Ac Bc a i := by
  rw [LinearMap.toMatrix'_apply]
  have he : (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin (k+1)) ℝ ℝ)
      (fun j' => if j'=Sum.inr i then (1:ℝ) else 0)=
      (0,fun j : Fin (k+1) => if j=i then 1 else 0) := by
    apply Prod.ext
    · funext j
      change (if Sum.inl j=Sum.inr i then (1:ℝ) else 0)=0
      simp
    · funext j
      change (if Sum.inr j=Sum.inr i then (1:ℝ) else 0)=(if j=i then 1 else 0)
      simp
  change (signedParameterEquiv p q)
    ((splitCoefficientMap p q m k Ac Bc S)
      ((LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin (k+1)) ℝ ℝ)
        (fun j' => if j'=Sum.inr i then (1:ℝ) else 0))) a=_
  rw [he]
  cases a <;> simp [splitCoefficientMap,signedParameterEquiv,
      weakCoefficientMap,weakDirectionMatrix,ofFn_coordinate_basis]

/-- Source gcd property implies coprimeness of the reduced factors; no plant coprimeness is added. -/
theorem factors_coprime_of_greatest_divisor (D Ac Bc : ℝ[X]) (hD : D≠0)
    (hgreatest : ∀ Q : ℝ[X], Q∣D*Ac → Q∣D*Bc → Q∣D) :
    IsCoprime Ac Bc := by
  have hh : D*gcd Ac Bc∣D := hgreatest (D*gcd Ac Bc)
    (mul_dvd_mul_left D (gcd_dvd_left Ac Bc)) (mul_dvd_mul_left D (gcd_dvd_right Ac Bc))
  obtain ⟨u,hu⟩ := hh
  have hone : 1=gcd Ac Bc*u := by
    apply mul_left_cancel₀ hD
    calc D*1=D := mul_one D
         _=(D*gcd Ac Bc)*u := hu
         _=D*(gcd Ac Bc*u) := mul_assoc _ _ _
  exact (gcd_isUnit_iff Ac Bc).mp (isUnit_of_dvd_one ⟨u,hone⟩)


/-- Actual factorization transfers the source zero terms, degree bounds, and tight order. -/
theorem source_factor_conditions (p q k : ℕ) (A B D Ac Bc : ℝ[X])
    (hA0 : A.coeff 0=1) (hB0 : B.coeff 0≠0) (hD0 : D.coeff 0=1)
    (hFA : A-1=D*Ac) (hFB : B=D*Bc) (hk : D.natDegree=k)
    (hdegA : (A-1).natDegree≤p) (hdegB : B.natDegree<q)
    (htight : (A-1≠0 ∧ (A-1).natDegree=p) ∨ B.natDegree+1=q) :
    Ac.coeff 0=0 ∧ Bc≠0 ∧ (Ac=0 ∨ Ac.natDegree+k≤p) ∧
      Bc.natDegree+k<q ∧
      ((Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q) := by
  have hD : D≠0 := by intro he; simp [he] at hD0
  have hB : B≠0 := by intro he; simp [he] at hB0
  have hBc : Bc≠0 := by intro he; simp [he] at hFB; exact hB hFB
  have hBcdeg : B.natDegree=k+Bc.natDegree := by
    rw [hFB,Polynomial.natDegree_mul hD hBc,hk]
  have hac0 := congrArg (fun P : ℝ[X] => P.coeff 0) hFA
  have hAc0 : Ac.coeff 0=0 := by
    simpa [Polynomial.mul_coeff_zero,hA0,hD0] using hac0.symm
  have hAcdeg : Ac≠0 → (A-1).natDegree=k+Ac.natDegree := by
    intro hAc
    rw [hFA,Polynomial.natDegree_mul hD hAc,hk]
  refine ⟨hAc0,hBc,?_,by omega,?_⟩
  · by_cases hh : Ac=0
    · exact Or.inl hh
    · right; have hd := hAcdeg hh; omega
  · rcases htight with ⟨hA1,hh⟩|hh
    · left
      have ha : Ac≠0 := by intro he; simp [he] at hFA; exact hA1 hFA
      exact ⟨ha,by have hd := hAcdeg ha; omega⟩
    · right; omega

/-- The strong numerator is constructed from the source geometry, rather than assumed. -/
theorem canonical_frozen_weak_covariance_gain (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q)
    (hsize : m+k+1=p+q) :
    ∃ S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)),
      Function.Bijective (fullCoordinateMap p q m k Ac Bc S) ∧
      ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ (β : EuclideanSpace ℝ (Fin m))
        (α : EuclideanSpace ℝ (Fin (k+1))),
        let Ah := 1+D*Ac+outputIncrement p (S (WithLp.ofLp β)).1+Ac*finitePolynomial α
        let Bh := D*Bc+Polynomial.ofFn q (S (WithLp.ofLp β)).2+Bc*finitePolynomial α
        let Cw := (weakDirectionMatrix p q k Ac Bc)ᵀ*
          chronologicalMatrix (rawNoiseMatrix (p+q-1) p q Ah Bh)
        let Qw := Cw*Cwᵀ
        (Qw-(c*‖β‖^2)•(1:Matrix (Fin (k+1)) (Fin (k+1)) ℝ)).PosSemidef ∧
        ((C*‖β‖^2)•(1:Matrix (Fin (k+1)) (Fin (k+1)) ℝ)-Qw).PosSemidef := by
  obtain ⟨S,hS,_,_⟩ := exists_canonical_strong_weak_coordinates p q m k Ac Bc
    hcop hAc hBc hA hB htight hsize
  refine ⟨S,full_coordinate_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS,?_⟩
  apply frozen_weak_covariance_gain (a:=m) (m:=m) (k:=k) (LinearMap.id :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) Function.injective_id p q D Ac Bc
    (fun β => outputIncrement p (S (WithLp.ofLp β)).1)
    (fun β => Polynomial.ofFn q (S (WithLp.ofLp β)).2) hAc hA hB (by omega)
  intro β
  simpa [finitePolynomial] using canonical_strong_numerator p q m k Ac Bc hAc hA hB hsize S hS
    (WithLp.ofLp β)


theorem reduced_factors_coprime (D Ac Bc : ℝ[X]) (hD : D≠0)
    (hDgcd : Associated D (gcd (D*Ac) (D*Bc))) : IsCoprime Ac Bc := by
  apply factors_coprime_of_greatest_divisor D Ac Bc hD
  intro Q h1 h2
  exact (dvd_gcd h1 h2).trans hDgcd.dvd'

/-- The constructed coordinate isomorphism has the source weak columns exactly. -/
theorem exists_canonical_gamma (p q m k : ℕ) (Ac Bc : ℝ[X])
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q)
    (hsize : m+k+1=p+q) :
    ∃ S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)),
    ∃ Γ : (Fin m ⊕ Fin (k+1) → ℝ) ≃ₗ[ℝ] (Fin p ⊕ Fin q → ℝ),
      Γ.toLinearMap=fullCoordinateMap p q m k Ac Bc S ∧
      (∀ a i,LinearMap.toMatrix' Γ.toLinearMap a (Sum.inr i)=weakDirectionMatrix p q k Ac Bc a i) ∧
      ∀ β : Fin m → ℝ,
        Bc*outputIncrement p (S β).1-Ac*Polynomial.ofFn q (S β).2=X*Polynomial.ofFn m β := by
  obtain ⟨S,hS,_,hnum⟩ := exists_canonical_strong_weak_coordinates p q m k Ac Bc
    hcop hAc hBc hA hB htight hsize
  let Γ := LinearEquiv.ofBijective (fullCoordinateMap p q m k Ac Bc S)
    (full_coordinate_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS)
  refine ⟨S,Γ,rfl,?_,hnum⟩
  intro a i
  exact full_coordinate_weak_columns p q m k Ac Bc S a i

/-- Actual plant factorization gives the canonical weak covariance gain without N/hstrong inputs. -/
theorem source_canonical_weak_covariance_gain (p q m k : ℕ) (A B D Ac Bc : ℝ[X])
    (hA0 : A.coeff 0=1) (hB0 : B.coeff 0≠0) (hD0 : D.coeff 0=1)
    (hFA : A-1=D*Ac) (hFB : B=D*Bc) (hk : D.natDegree=k)
    (hDgcd : Associated D (gcd (A-1) B))
    (hdegA : (A-1).natDegree≤p) (hdegB : B.natDegree<q)
    (htight : (A-1≠0 ∧ (A-1).natDegree=p) ∨ B.natDegree+1=q)
    (hsize : m+k+1=p+q) :
    ∃ S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)),
      Function.Bijective (fullCoordinateMap p q m k Ac Bc S) ∧
      ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ (β : EuclideanSpace ℝ (Fin m))
        (α : EuclideanSpace ℝ (Fin (k+1))),
        let Ah := 1+D*Ac+outputIncrement p (S (WithLp.ofLp β)).1+Ac*finitePolynomial α
        let Bh := D*Bc+Polynomial.ofFn q (S (WithLp.ofLp β)).2+Bc*finitePolynomial α
        let Cw := (weakDirectionMatrix p q k Ac Bc)ᵀ*
          chronologicalMatrix (rawNoiseMatrix (p+q-1) p q Ah Bh)
        let Qw := Cw*Cwᵀ
        (Qw-(c*‖β‖^2)•(1:Matrix (Fin (k+1)) (Fin (k+1)) ℝ)).PosSemidef ∧
        ((C*‖β‖^2)•(1:Matrix (Fin (k+1)) (Fin (k+1)) ℝ)-Qw).PosSemidef := by
  obtain ⟨hAc,hBc,hA,hB,hT⟩ := source_factor_conditions p q k A B D Ac Bc
    hA0 hB0 hD0 hFA hFB hk hdegA hdegB htight
  have hD : D≠0 := by intro he; simp [he] at hD0
  have hcop : IsCoprime Ac Bc := reduced_factors_coprime D Ac Bc hD (by simpa [← hFA,← hFB] using hDgcd)
  exact canonical_frozen_weak_covariance_gain p q m k D Ac Bc hcop hAc hBc hA hB hT hsize

end GramCov.SourceWeak

namespace GramCov.SourceWeak
open Polynomial Matrix Module
open scoped BigOperators

/-- Projection against the actual signed physical parameter vector. -/
theorem raw_parameter_projection (p q : ℕ) (Ah Bh : ℝ[X])
    (x : (Fin p → ℝ) × (Fin q → ℝ)) :
    (∑ a : Fin p ⊕ Fin q,C (signedParameterEquiv p q x a)*rawNoisePolynomial p q Ah Bh a)=
      -(outputIncrement p x.1)*Bh+Polynomial.ofFn q x.2*(Ah-1) := by
  have hA : (∑ i : Fin p,C (-x.1 i)*X^(i.val+1))= -outputIncrement p x.1 := by
    dsimp [outputIncrement]
    rw [Polynomial.ofFn_eq_sum_monomial,Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_neg,pow_succ]
    ring
  have hB : (∑ j : Fin q,C (x.2 j)*X^j.val)=Polynomial.ofFn q x.2 := by
    rw [Polynomial.ofFn_eq_sum_monomial]
    simp only [← Polynomial.C_mul_X_pow_eq_monomial]
  rw [Fintype.sum_sum_type]
  change (∑ i : Fin p,C (-x.1 i)*(X^(i.val+1)*Bh))+
    (∑ j : Fin q,C (x.2 j)*(X^j.val*(Ah-1)))=_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul,← Finset.sum_mul,hA,hB]

theorem canonical_strong_projection (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (β : Fin m → ℝ) :
    (∑ a : Fin p ⊕ Fin q,C (signedParameterEquiv p q (S β) a)*
      rawNoisePolynomial p q (1+D*Ac) (D*Bc) a)= -D*(X*Polynomial.ofFn m β) := by
  rw [raw_parameter_projection]
  have hn := canonical_strong_numerator p q m k Ac Bc hAc hA hB hsize S hS β
  calc -(outputIncrement p (S β).1)*(D*Bc)+Polynomial.ofFn q (S β).2*(1+D*Ac-1)
      = -D*(Bc*outputIncrement p (S β).1-Ac*Polynomial.ofFn q (S β).2) := by ring
    _= -D*(X*Polynomial.ofFn m β) := by rw [hn]

noncomputable def strongDirectionMatrix (p q m : ℕ)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) :
    Matrix (Fin p ⊕ Fin q) (Fin m) ℝ :=
  LinearMap.toMatrix' ((signedParameterEquiv p q).toLinearMap.comp S)

theorem raw_matrix_transpose_parameter (b p q : ℕ) (Ah Bh : ℝ[X])
    (x : (Fin p → ℝ) × (Fin q → ℝ)) :
    WithLp.toLp 2 ((rawNoiseMatrix b p q Ah Bh)ᵀ*ᵥsignedParameterEquiv p q x)=
      nonconstantCoefficients b (-(outputIncrement p x.1)*Bh+Polynomial.ofFn q x.2*(Ah-1)) := by
  apply WithLp.ofLp_injective
  ext j
  rw [← raw_parameter_projection p q Ah Bh x]
  change (∑ a : Fin p ⊕ Fin q,(rawNoisePolynomial p q Ah Bh a).coeff (j.val+1)*
    signedParameterEquiv p q x a)=
    (∑ a : Fin p ⊕ Fin q,C (signedParameterEquiv p q x a)*rawNoisePolynomial p q Ah Bh a).coeff (j.val+1)
  rw [Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Polynomial.coeff_C_mul]
  ring

theorem strong_matrix_transpose_apply (b p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (β : EuclideanSpace ℝ (Fin m)) :
    WithLp.toLp 2 (((strongDirectionMatrix p q m S)ᵀ*rawNoiseMatrix b p q (1+D*Ac) (D*Bc))ᵀ*ᵥ
      WithLp.ofLp β)=nonconstantCoefficients b (-D*(X*finitePolynomial β)) := by
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,← Matrix.mulVec_mulVec]
  dsimp only [strongDirectionMatrix]
  rw [LinearMap.toMatrix'_mulVec]
  change WithLp.toLp 2 ((rawNoiseMatrix b p q (1+D*Ac) (D*Bc))ᵀ*ᵥ
    signedParameterEquiv p q (S (WithLp.ofLp β)))=_
  rw [raw_matrix_transpose_parameter]
  congr 1
  have hn := canonical_strong_numerator p q m k Ac Bc hAc hA hB hsize S hS (WithLp.ofLp β)
  dsimp only [finitePolynomial]
  calc -(outputIncrement p (S (WithLp.ofLp β)).1)*(D*Bc)+
      Polynomial.ofFn q (S (WithLp.ofLp β)).2*(1+D*Ac-1)
      = -D*(Bc*outputIncrement p (S (WithLp.ofLp β)).1-Ac*Polynomial.ofFn q (S (WithLp.ofLp β)).2) := by ring
    _= -D*(X*Polynomial.ofFn m (WithLp.ofLp β)) := by rw [hn]

theorem actual_matrix_gram_energy {r b : ℕ} (M : Matrix (Fin r) (Fin b) ℝ)
    (β : EuclideanSpace ℝ (Fin r)) :
    WithLp.ofLp β ⬝ᵥ ((M*Mᵀ)*ᵥWithLp.ofLp β)=
      ‖WithLp.toLp 2 (Mᵀ*ᵥWithLp.ofLp β)‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  change WithLp.ofLp β ⬝ᵥ ((M*Mᵀ)*ᵥWithLp.ofLp β)=∑ j,‖(Mᵀ*ᵥWithLp.ofLp β) j‖^2
  simp only [Real.norm_eq_abs,sq_abs]
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]
  simp only [dotProduct,pow_two]

theorem nonconstant_coefficient_neg_norm (b : ℕ) (P : ℝ[X]) :
    ‖nonconstantCoefficients b (-P)‖=‖nonconstantCoefficients b P‖ := by
  have hn : nonconstantCoefficients b (-P) = -nonconstantCoefficients b P := by
    apply WithLp.ofLp_injective
    ext j
    simp [nonconstantCoefficients]
  rw [hn,norm_neg]


theorem source_filter_coefficient_vector (k : ℕ) (D : ℝ[X]) (hdeg : D.natDegree≤k) :
    finitePolynomial (coefficientVector (k+1) D)=D := by
  exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega)

theorem true_strong_covariance_energy_gain (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hD : D≠0) (hDdeg : D.natDegree≤k)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id) :
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ β : EuclideanSpace ℝ (Fin m),
      let Cs := (strongDirectionMatrix p q m S)ᵀ*rawNoiseMatrix (m+k) p q (1+D*Ac) (D*Bc)
      c*‖β‖^2≤WithLp.ofLp β ⬝ᵥ ((Cs*Csᵀ)*ᵥWithLp.ofLp β) ∧
      WithLp.ofLp β ⬝ᵥ ((Cs*Csᵀ)*ᵥWithLp.ofLp β)≤C*‖β‖^2 := by
  let v := coefficientVector (k+1) D
  have hvp : finitePolynomial v=D := source_filter_coefficient_vector k D hDdeg
  have hv : v≠0 := by
    intro he
    apply hD
    rw [← hvp,he]
    simp [finitePolynomial]
  obtain ⟨c,C,hc,hC,hgain⟩ := short_nonconstant_residual_gain (a:=m) (m:=m) (k:=k)
    (LinearMap.id : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    Function.injective_id v hv
  refine ⟨c,C,hc,hC,?_⟩
  intro β
  dsimp only
  rw [actual_matrix_gram_energy,strong_matrix_transpose_apply (m+k) p q m k D Ac Bc hAc hA hB hsize S hS,
    neg_mul,nonconstant_coefficient_neg_norm]
  simpa only [hvp,LinearMap.id_apply] using hgain β

theorem true_strong_covariance_positive (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hD : D≠0) (hDdeg : D.natDegree≤k)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id) :
    let Cs := (strongDirectionMatrix p q m S)ᵀ*
      chronologicalMatrix (rawNoiseMatrix (m+k) p q (1+D*Ac) (D*Bc))
    (Cs*Csᵀ).PosDef := by
  dsimp only
  rw [chronological_projected_gram]
  obtain ⟨c,C,hc,hC,hgain⟩ := true_strong_covariance_energy_gain p q m k D Ac Bc
    hD hDdeg hAc hA hB hsize S hS
  let Cs := (strongDirectionMatrix p q m S)ᵀ*rawNoiseMatrix (m+k) p q (1+D*Ac) (D*Bc)
  have hQ : (Cs*Csᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Cs
  refine ⟨hQ.isHermitian,?_⟩
  intro x hx
  have hn : 0<‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr (by
    intro he
    apply hx
    exact WithLp.toLp_injective 2 he)
  have hb := (hgain (WithLp.toLp 2 x)).1
  dsimp only at hb
  simp only [WithLp.ofLp_toLp] at hb
  have hh := lt_of_lt_of_le (mul_pos hc (pow_pos hn 2)) hb
  simpa only [star_trivial] using hh


/-- The strong Gram uses the strong columns of this same complete source Gamma. -/
theorem full_coordinate_strong_columns (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (a : Fin p ⊕ Fin q) (i : Fin m) :
    LinearMap.toMatrix' (fullCoordinateMap p q m k Ac Bc S) a (Sum.inl i)=
      strongDirectionMatrix p q m S a i := by
  dsimp only [strongDirectionMatrix]
  rw [LinearMap.toMatrix'_apply,LinearMap.toMatrix'_apply]
  have he : (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin (k+1)) ℝ ℝ)
      (fun j' => if j'=Sum.inl i then (1:ℝ) else 0)=
      ((fun j : Fin m => if j=i then 1 else 0),0) := by
    apply Prod.ext
    · funext j
      change (if Sum.inl j=Sum.inl i then (1:ℝ) else 0)=(if j=i then 1 else 0)
      simp
    · funext j
      change (if Sum.inr j=Sum.inl i then (1:ℝ) else 0)=0
      simp
  change (signedParameterEquiv p q)
    ((splitCoefficientMap p q m k Ac Bc S)
      ((LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin (k+1)) ℝ ℝ)
        (fun j' => if j'=Sum.inl i then (1:ℝ) else 0))) a=_
  rw [he]
  simp [splitCoefficientMap]

end GramCov.SourceWeak
