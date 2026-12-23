import Paper.B2FreezeRemainder
import Paper.B2WhitenedCoordinates
import Paper.B2ResidueSource

set_option autoImplicit false
namespace GramCov.SourceWeak
open Polynomial Matrix RLS MeasureTheory Filter
open scoped BigOperators MatrixOrder ProbabilityTheory

theorem quadratic_outer_real {ι : Type*} [Fintype ι] (x v : ι → ℝ) :
    x ⬝ᵥ(vecMulVec v v *ᵥx)=(x ⬝ᵥv)^2 := by
  have hm : vecMulVec v v *ᵥx=(v ⬝ᵥx) •v := by
    ext i
    simp only [Matrix.mulVec,Matrix.vecMulVec,Matrix.of_apply,dotProduct,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hm,dotProduct_smul,smul_eq_mul,dotProduct_comm v x,pow_two]

/-- The single actual augmented Loewner comparison gives its exact real quadratic comparison. -/
theorem augmented_matrix_comparison_quadratic {J : Type*} (d : ℕ) (s : Finset J)
    (G : J → Mat (d+1)) (a : J → Vec (d+1)) (c E : ℝ)
    (hcomp : (∑ j ∈ s,(c • G j-vecMulVec (a j) (a j)))≤E • (1:Mat (d+1))) :
    ∀ x : Vec (d+1),c*(x ⬝ᵥ((∑ j ∈ s,G j) *ᵥx))-E*(∑ i,x i^2)≤
      ∑ j ∈ s,(x ⬝ᵥa j)^2 := by
  intro x
  have hh := (Matrix.le_iff.mp hcomp).2 x
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,Matrix.sum_mulVec,dotProduct_sum,
    quadratic_outer_real] at hh ⊢
  rw [Finset.sum_sub_distrib,←Finset.mul_sum] at hh
  have hn : x ⬝ᵥx=∑ i,x i^2 := by simp only [dotProduct,pow_two]
  rw [hn] at hh
  linarith

/-- The transpose of the actual residual-first augmentation has the exact source f pairing. -/
theorem predictive_augmentation_transpose_action (d : ℕ) (f x : Vec d) (r : ℝ) :
    (predictiveAugmentationMatrix d f)ᵀ*ᵥFin.cons r x=x-r •f := by
  ext j
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.transpose_apply,
    predictiveAugmentationMatrix,Fin.cons_zero,Fin.cons_succ,Fin.cases_zero,Fin.cases_succ,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have hs : (∑ i : Fin d,(1:Mat d) i j*x i)=x j := by simp [Matrix.one_apply]
  rw [hs]
  ring

/-- The very same augmented mean and noise matrix gives both principal quadratic signals. -/
theorem predictive_augmentation_quadratic (d b : ℕ) (f m x : Vec d)
    (C : Matrix (Fin d) (Fin b) ℝ) (r : ℝ) :
    let A := predictiveAugmentationMatrix d f
    let G := vecMulVec (A*ᵥm) (A*ᵥm)+(A*C)*(A*C)ᵀ
    (Fin.cons r x) ⬝ᵥ(G*ᵥFin.cons r x)=
      ((x-r •f) ⬝ᵥm)^2+(x-r •f) ⬝ᵥ((C*Cᵀ)*ᵥ(x-r •f)) := by
  let A := predictiveAugmentationMatrix d f
  have htrans : Aᵀ*ᵥFin.cons r x=x-r •f := predictive_augmentation_transpose_action d f x r
  have hp (v : Vec d) : (Fin.cons r x) ⬝ᵥ(A*ᵥv)=(x-r •f) ⬝ᵥv := by
    rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,htrans]
  dsimp only
  rw [Matrix.add_mulVec,dotProduct_add,quadratic_outer_real,hp]
  have hcov : (A*C)*(A*C)ᵀ=A*(C*Cᵀ)*Aᵀ := by rw [Matrix.transpose_mul];simp only [Matrix.mul_assoc]
  rw [hcov]
  simp only [←Matrix.mulVec_mulVec]
  rw [hp,htrans]

theorem dot_fin_cons (d : ℕ) (r a : ℝ) (x y : Vec d) :
    (Fin.cons r x) ⬝ᵥ(Fin.cons a y)=r*a+x ⬝ᵥy := by
  simp only [dotProduct,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem energy_fin_cons (d : ℕ) (r : ℝ) (x : Vec d) :
    (∑ i : Fin (d+1),(Fin.cons r x i)^2)=r^2+∑ i : Fin d,x i^2 := by
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

set_option maxHeartbeats 1200000 in
/-- Both actual principal lower bounds come from one and the same augmented matrix event and the same sum of true coupled remainders. -/
theorem actual_joint_principal_comparison {J : Type*} (d b : ℕ) (s : Finset J)
    (f m : J → Vec d) (C : J → Matrix (Fin d) (Fin b) ℝ) (W : J → Vec b)
    (ζφ : J → Vec d) (ζε : J → ℝ) (c E : ℝ) :
    let A := fun j => predictiveAugmentationMatrix d (f j)
    let G := fun j => vecMulVec (A j*ᵥm j) (A j*ᵥm j)+(A j*C j)*(A j*C j)ᵀ
    let ideal := fun j => m j+C j*ᵥW j
    (∑ j ∈ s,(c •G j-vecMulVec (Fin.cons (-(f j ⬝ᵥideal j)) (ideal j))
      (Fin.cons (-(f j ⬝ᵥideal j)) (ideal j))))≤E •(1:Mat (d+1)) →
    let E' := E/2+∑ j ∈ s,(ζε j^2+∑ i : Fin d,ζφ j i^2)
    (∀ x : Vec d,(c/2)*(∑ j ∈ s,((x ⬝ᵥm j)^2+x ⬝ᵥ((C j*(C j)ᵀ)*ᵥx)))-E'*(∑ i,x i^2)≤
      ∑ j ∈ s,(x ⬝ᵥ(ideal j+ζφ j))^2) ∧
    (c/2)*(∑ j ∈ s,((f j ⬝ᵥm j)^2+f j ⬝ᵥ((C j*(C j)ᵀ)*ᵥf j)))-E'≤
      ∑ j ∈ s,(-(f j ⬝ᵥideal j)+ζε j)^2 := by
  dsimp only
  intro hcomp
  let A := fun j => predictiveAugmentationMatrix d (f j)
  let G := fun j => vecMulVec (A j*ᵥm j) (A j*ᵥm j)+(A j*C j)*(A j*C j)ᵀ
  let ideal := fun j => m j+C j*ᵥW j
  let aa : J → Vec (d+1) := fun j => Fin.cons (-(f j ⬝ᵥideal j)) (ideal j)
  let zz : J → Vec (d+1) := fun j => Fin.cons (ζε j) (ζφ j)
  have hquad := augmented_matrix_comparison_quadratic d s G aa c E hcomp
  have hjoint := GramCov.joint_gram_perturbation s aa zz (∑ j ∈ s,G j) c E hquad
  have herr : (∑ j ∈ s,∑ i : Fin (d+1),(zz j i)^2)=∑ j ∈ s,(ζε j^2+∑ i : Fin d,ζφ j i^2) := by
    simp only [zz,energy_fin_cons]
  rw [herr] at hjoint
  have hproj (j : J) (x : Vec d) : (Fin.cons 0 x) ⬝ᵥ(G j*ᵥFin.cons 0 x)=
      (x ⬝ᵥm j)^2+x ⬝ᵥ((C j*(C j)ᵀ)*ᵥx) := by
    simpa only [zero_smul,sub_zero] using predictive_augmentation_quadratic d b (f j) (m j) x (C j) 0
  have hres (j : J) : (Fin.cons 1 (0:Vec d)) ⬝ᵥ(G j*ᵥFin.cons 1 (0:Vec d))=
      (f j ⬝ᵥm j)^2+f j ⬝ᵥ((C j*(C j)ᵀ)*ᵥf j) := by
    simpa only [one_smul,zero_sub,neg_dotProduct,neg_sq,Matrix.mulVec_neg,
      dotProduct_neg,neg_neg] using predictive_augmentation_quadratic d b (f j) (m j) 0 (C j) 1
  constructor
  · intro x
    have hp := hjoint (Fin.cons 0 x)
    simp only [Matrix.sum_mulVec,dotProduct_sum] at hp
    simp_rw [hproj] at hp
    simp only [energy_fin_cons,zero_pow (by norm_num : 2≠0),zero_add,
      aa,zz,dotProduct_add,dot_fin_cons,zero_mul,zero_add] at hp
    simpa only [ideal,dotProduct_add] using hp
  · have hp := hjoint (Fin.cons 1 (0:Vec d))
    simp only [Matrix.sum_mulVec,dotProduct_sum] at hp
    simp_rw [hres] at hp
    simpa only [energy_fin_cons,one_pow,Pi.zero_apply,zero_pow (by norm_num : 2≠0),
      Finset.sum_const_zero,add_zero,mul_one,aa,zz,dotProduct_add,dot_fin_cons,
      one_mul,zero_dotProduct,add_zero,ideal,dotProduct_add] using hp

noncomputable def actualFrozenAnnihilator (p q d : ℕ) (A B : ℝ[X])
    (T : Vec d →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (e : ℕ → Vec d) (t : ℕ) : ℝ[X] :=
  let f:=e (t-(p+q-1))
  A*(B+Polynomial.ofFn q (T f).2)-B*(A+outputIncrement p (T f).1-1)

noncomputable def actualFilteredCoordinate (p q d : ℕ) (A B : ℝ[X])
    (T : Vec d →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (e : ℕ → Vec d)
    (Y U : Signal) (t : ℕ) : Vec d :=
  let Γ:=((signedParameterEquiv p q).toLinearMap.comp T).toMatrix'
  fun i=>polynomialFilter (actualFrozenAnnihilator p q d A B T e t)
    (fun n=>(Γᵀ*ᵥsignalRegressor p q Y U n) i) (t:ℤ)

noncomputable def actualFilteredResidual (p q d : ℕ) (A B : ℝ[X])
    (T : Vec d →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (e : ℕ → Vec d)
    (Y U R : Signal) (t : ℕ) : ℝ :=
  polynomialFilter (actualFrozenAnnihilator p q d A B T e t)
    (frozenCEResidual A B Y U R) (t:ℤ)

noncomputable def actualAnnihilatorRemainderPair (p q d : ℕ) (A B : ℝ[X])
    (T : Vec d →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (e : ℕ → Vec d)
    (Y U R : Signal) (t : ℕ) : Vec d × ℝ :=
  let f:=e (t-(p+q-1))
  let Γ:=((signedParameterEquiv p q).toLinearMap.comp T).toMatrix'
  let r:=frozenCEResidual (A+outputIncrement p (T f).1) (B+Polynomial.ofFn q (T f).2) Y U R
  let ζφ:=Γᵀ*ᵥ(fun a=>polynomialFilter (rawReferencePolynomial p q A B a) r (t:ℤ))
  (ζφ,polynomialFilter (actualFrozenAnnihilator p q d A B T e t) r (t:ℤ)-f ⬝ᵥζφ)

/-- The actual physical plant constructs both ideal-plus-remainder identities; they are not extra target representation hypotheses. -/
theorem actual_filtered_pair_representation (p q d : ℕ) (A B : ℝ[X])
    (hA0 : A.coeff 0=1) (hA : (A-1).natDegree≤p) (hB : B.natDegree<q)
    (T : Vec d →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (e : ℕ → Vec d)
    (Y U W R : Signal)
    (hplant : ∀ n : ℕ,polynomialFilter A Y (n:ℤ)=polynomialFilter B U (n:ℤ)+W (n:ℤ))
    (t : ℕ) (ht : p+q-1≤t) :
    let f:=e (t-(p+q-1))
    let m:=frozenComparisonReference p q d A B T R (t:ℤ)
    let C:=frozenComparisonNoise p q d A B T f
    let Wblock:Vec (p+q-1):=fun i=>W ((t:ℤ)-((p+q-1:ℕ):ℤ)+(i.val:ℤ))
    let ζ:=actualAnnihilatorRemainderPair p q d A B T e Y U R t
    actualFilteredCoordinate p q d A B T e Y U t=m+C*ᵥWblock+ζ.1 ∧
    actualFilteredResidual p q d A B T e Y U R t= -(f ⬝ᵥ(m+C*ᵥWblock))+ζ.2 := by
  exact actual_annihilator_pair p q A B hA0 hA hB T (e (t-(p+q-1))) Y U W R hplant t ht

/-- The actual remainder pair in the joint comparison is exactly the energy controlled by the proved weighted-prefix estimate. -/
theorem actual_remainder_pair_energy_window (p q d : ℕ) (A B : ℝ[X])
    (T : Vec d →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (e : ℕ → Vec d)
    (Y U R : Signal) (a : ℕ) :
    let ζ:=actualAnnihilatorRemainderPair p q d A B T e Y U R (a+(p+q-1))
    (∑ i,ζ.1 i^2)+ζ.2^2=actualJointRemainderEnergy p q d A B T e Y U R a := by
  simp only [actualAnnihilatorRemainderPair,actualFrozenAnnihilator,actualJointRemainderEnergy,Nat.add_sub_cancel]

set_option maxHeartbeats 1500000 in
/-- The actual original ARX/FIR plant, with no supplied ideal representation, turns the one augmented comparison into both actual filtered-residual and actual filtered-Gram lower bounds. -/
theorem actual_filtered_joint_principal_comparison (p q d : ℕ) (A B : ℝ[X])
    (hA0 : A.coeff 0=1) (hA : (A-1).natDegree≤p) (hB : B.natDegree<q)
    (T : Vec d →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (e : ℕ → Vec d)
    (Y U W R : Signal)
    (hplant : ∀ n : ℕ,polynomialFilter A Y (n:ℤ)=polynomialFilter B U (n:ℤ)+W (n:ℤ))
    (s : Finset ℕ) (htime : ∀ t∈s,p+q-1≤t) (c E : ℝ) :
    let b:=p+q-1
    let f:=fun t=>e (t-b)
    let m : ℕ → Vec d :=fun t=>frozenComparisonReference p q d A B T R (t:ℤ)
    let C:=fun t=>frozenComparisonNoise p q d A B T (f t)
    let Wblock : ℕ → Vec b :=fun t (i : Fin b)=>W ((t:ℤ)-(b:ℤ)+(i.val:ℤ))
    let Aaug:=fun t=>predictiveAugmentationMatrix d (f t)
    let G:=fun t=>vecMulVec (Aaug t*ᵥm t) (Aaug t*ᵥm t)+(Aaug t*C t)*(Aaug t*C t)ᵀ
    let ideal:=fun t=>m t+C t*ᵥWblock t
    (∑ t∈s,(c •G t-vecMulVec (Fin.cons (-(f t ⬝ᵥideal t)) (ideal t))
      (Fin.cons (-(f t ⬝ᵥideal t)) (ideal t))))≤E •(1:Mat (d+1)) →
    let ζ:=fun t=>actualAnnihilatorRemainderPair p q d A B T e Y U R t
    let E':=E/2+∑ t∈s,((ζ t).2^2+∑ i : Fin d,(ζ t).1 i^2)
    (∀ x : Vec d,(c/2)*(∑ t∈s,((x ⬝ᵥm t)^2+x ⬝ᵥ((C t*(C t)ᵀ)*ᵥx)))-E'*(∑ i,x i^2)≤
      ∑ t∈s,(x ⬝ᵥactualFilteredCoordinate p q d A B T e Y U t)^2) ∧
    (c/2)*(∑ t∈s,((f t ⬝ᵥm t)^2+f t ⬝ᵥ((C t*(C t)ᵀ)*ᵥf t)))-E'≤
      ∑ t∈s,(actualFilteredResidual p q d A B T e Y U R t)^2 := by
  dsimp only
  intro hcomp
  let b:=p+q-1
  let f:=fun t=>e (t-b)
  let m : ℕ → Vec d :=fun t=>frozenComparisonReference p q d A B T R (t:ℤ)
  let C:=fun t=>frozenComparisonNoise p q d A B T (f t)
  let Wblock : ℕ → Vec b :=fun t (i : Fin b)=>W ((t:ℤ)-(b:ℤ)+(i.val:ℤ))
  let ζ:=fun t=>actualAnnihilatorRemainderPair p q d A B T e Y U R t
  have hb := actual_joint_principal_comparison d b s f m C Wblock (fun t=>(ζ t).1) (fun t=>(ζ t).2) c E hcomp
  have hrepr (t : ℕ) (ht : t∈s) :
      actualFilteredCoordinate p q d A B T e Y U t=m t+C t*ᵥWblock t+(ζ t).1 ∧
      actualFilteredResidual p q d A B T e Y U R t= -(f t ⬝ᵥ(m t+C t*ᵥWblock t))+(ζ t).2 :=
    actual_filtered_pair_representation p q d A B hA0 hA hB T e Y U W R hplant t (htime t ht)
  constructor
  · intro x
    apply (hb.1 x).trans_eq
    apply Finset.sum_congr rfl
    intro t ht
    rw [←(hrepr t ht).1]
  · apply hb.2.trans_eq
    apply Finset.sum_congr rfl
    intro t ht
    rw [←(hrepr t ht).2]

noncomputable def natInnovationSignal (w : ℕ → ℝ) : Signal :=
  fun z=>if 0≤z then w z.toNat else 0

theorem nat_innovation_signal_ofNat (w : ℕ → ℝ) (n : ℕ) :
    natInnovationSignal w (n:ℤ)=w n := by simp [natInnovationSignal]

theorem nat_innovation_signal_block (w : ℕ → ℝ) (b t : ℕ) (ht : b≤t) :
    (fun i : Fin b=>natInnovationSignal w ((t:ℤ)-(b:ℤ)+(i.val:ℤ)))=fun i : Fin b=>w (t-b+i.val) := by
  funext i
  have hc : (t:ℤ)-(b:ℤ)+(i.val:ℤ)=((t-b+i.val:ℕ):ℤ) := by rw [Int.ofNat_add,Int.ofNat_sub ht]
  rw [hc,nat_innovation_signal_ofNat]

/-- The exact two source principal conclusions, with the real common remainder energy kept in E'. -/
noncomputable def actualJointPrincipalStatement (p q d : ℕ) (A B : ℝ[X])
    (T : Vec d →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (e : ℕ → Vec d)
    (Y U R : Signal) (c E : ℝ) (edge N : ℕ) : Prop :=
  let f:=fun t=>e (t-(p+q-1))
  let m : ℕ → Vec d :=fun t=>frozenComparisonReference p q d A B T R (t:ℤ)
  let C:=fun t=>frozenComparisonNoise p q d A B T (f t)
  let ζ:=fun t=>actualAnnihilatorRemainderPair p q d A B T e Y U R t
  let E':=E/2+∑ t∈Finset.Ico edge N,((ζ t).2^2+∑ i : Fin d,(ζ t).1 i^2)
  (∀ x : Vec d,(c/2)*(∑ t∈Finset.Ico edge N,((x ⬝ᵥm t)^2+x ⬝ᵥ((C t*(C t)ᵀ)*ᵥx)))-E'*(∑ i,x i^2)≤
    ∑ t∈Finset.Ico edge N,(x ⬝ᵥactualFilteredCoordinate p q d A B T e Y U t)^2) ∧
  (c/2)*(∑ t∈Finset.Ico edge N,((f t ⬝ᵥm t)^2+f t ⬝ᵥ((C t*(C t)ᵀ)*ᵥf t)))-E'≤
    ∑ t∈Finset.Ico edge N,(actualFilteredResidual p q d A B T e Y U R t)^2

/-- This is the exact physical plant application on the source interval, before any probability bookkeeping. -/
theorem actual_filtered_joint_statement (p q d : ℕ) (A B : ℝ[X])
    (hA0 : A.coeff 0=1) (hA : (A-1).natDegree≤p) (hB : B.natDegree<q)
    (T : Vec d →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (e : ℕ → Vec d)
    (Y U W R : Signal)
    (hplant : ∀ n : ℕ,polynomialFilter A Y (n:ℤ)=polynomialFilter B U (n:ℤ)+W (n:ℤ))
    (edge N : ℕ) (hedge : p+q-1≤edge) (c E : ℝ) :
    let b:=p+q-1
    let f:=fun t=>e (t-b)
    let m : ℕ → Vec d :=fun t=>frozenComparisonReference p q d A B T R (t:ℤ)
    let C:=fun t=>frozenComparisonNoise p q d A B T (f t)
    let Wblock : ℕ → Vec b :=fun t i=>W ((t:ℤ)-(b:ℤ)+(i.val:ℤ))
    let Aaug:=fun t=>predictiveAugmentationMatrix d (f t)
    let G:=fun t=>vecMulVec (Aaug t*ᵥm t) (Aaug t*ᵥm t)+(Aaug t*C t)*(Aaug t*C t)ᵀ
    let ideal:=fun t=>m t+C t*ᵥWblock t
    (∑ t∈Finset.Ico edge N,(c •G t-vecMulVec (Fin.cons (-(f t ⬝ᵥideal t)) (ideal t))
      (Fin.cons (-(f t ⬝ᵥideal t)) (ideal t))))≤E •(1:Mat (d+1)) →
    actualJointPrincipalStatement p q d A B T e Y U R c E edge N := by
  exact actual_filtered_joint_principal_comparison p q d A B hA0 hA hB T e Y U W R hplant
    (Finset.Ico edge N) (fun t ht=>hedge.trans (Finset.mem_Ico.mp ht).1) c E

/-- The bounded predictable extension is exactly the original error on every actual pre-exit row; the scalar innovation block has the same real plant time indexing. -/
theorem source_frozen_row_before_exit {Ω : Type*} (p q d : ℕ) (A B : ℝ[X])
    (T : Vec d →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (δ c : ℝ)
    (R : ℤ → Ω → ℝ) (e : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (w : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) (ht : p+q-1≤t) (hball : ‖e (t-(p+q-1)) ω‖≤δ) :
    let b:=p+q-1
    let f:=WithLp.ofLp (e (t-b) ω)
    let m:=frozenComparisonReference p q d A B T (fun j=>R j ω) (t:ℤ)
    let C:=frozenComparisonNoise p q d A B T f
    let Wblock : Vec b:=fun i=>natInnovationSignal (fun n=>w n ω) ((t:ℤ)-(b:ℤ)+(i.val:ℤ))
    let Aaug:=predictiveAugmentationMatrix d f
    let G:=vecMulVec (Aaug*ᵥm) (Aaug*ᵥm)+(Aaug*C)*(Aaug*C)ᵀ
    let ideal:=m+C*ᵥWblock
    sourceFrozenComparisonRow p q d A B T δ c R e w t ω=
      c •G-vecMulVec (Fin.cons (-(f ⬝ᵥideal)) ideal) (Fin.cons (-(f ⬝ᵥideal)) ideal) := by
  dsimp only [sourceFrozenComparisonRow]
  rw [bounded_error_extension_agrees δ _ hball]
  rw [nat_innovation_signal_block (fun n=>w n ω) (p+q-1) t ht]

/-- The one common all-time comparison event is measurable; no uncountable intersection over test vectors is needed. -/
theorem all_time_matrix_comparison_measurable {Ω : Type*} [MeasurableSpace Ω]
    (d edge : ℕ) (D : ℕ → Ω → Mat d) (hD : ∀ t,Measurable (D t)) (E : ℝ) :
    MeasurableSet {ω | ∀ N,(∑ t∈Finset.Ico edge N,D t ω)≤E •(1:Mat d)} := by
  simp only [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro N
  exact (GramCov.matrix_order_closed (E •(1:Mat d))).measurableSet.preimage (by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    simpa only [Matrix.sum_apply,Finset.sum_apply,Function.comp_apply] using
      (Finset.measurable_fun_sum (Finset.Ico edge N) fun t _=>
        (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hD t))))

set_option maxHeartbeats 1600000 in
/-- The actual original plant obtains both principal conclusions on one F0-conditional high-probability event, uniformly over every finite pre-exit interval. All scalar-to-matrix, residue, stopping-extension and true ideal-remainder interfaces are proved internally. -/
theorem source_actual_joint_principal_probability (p q : ℕ) (hp : 1≤p) (hq : 1≤q) (A B : ℝ[X])
    (hA0 : A.coeff 0=1) (hA : (A-1).natDegree≤p) (hB : B.natDegree<q)
    (T : Vec (p+q) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (δ Mref s K σ2 : ℝ) (hδ : 0≤δ) (href : 0≤Mref) (hs : 2<s) (hK : 0≤K) (hσ : 0<σ2) :
    ∃ c : ℝ,0<c ∧ ∀ η : ℝ,0<η → ∃ E : ℝ,0≤E ∧
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℕ mΩ)
      (hTropp : ∀ a : Fin (p+q-1),NormalizedMatrixLowerBound μ
        (residueFiltration ℱ ((2*(p+q))-(p+q-1)+a.val) (p+q-1)) ((p+q)+1))
      (w : ℕ → Ω → ℝ) (hw : ∀ j,StronglyMeasurable[ℱ (j+1)] (w j))
      (hMoment : ∀ j,Paper002.positiveConditionalMoment (ℱ j) μ
        (fun ω=>ENNReal.ofReal (|w j ω|^s)) ≤ᵐ[μ] fun _=>ENNReal.ofReal K)
      (hmean : ∀ j,μ[w j | ℱ j] =ᵐ[μ] fun _=>0)
      (hvar : ∀ j,μ[fun ω=>w j ω*w j ω | ℱ j] =ᵐ[μ] fun _=>σ2)
      (R : ℤ → Ω → ℝ) (hR : ∀ j,StronglyMeasurable[ℱ 0] (R j)) (hRb : ∀ ω j,|R j ω|≤Mref)
      (e : ℕ → Ω → EuclideanSpace ℝ (Fin (p+q))) (he : ∀ n,StronglyMeasurable[ℱ n] (e n))
      (Y U : ℤ → Ω → ℝ)
      (hplant : ∀ ω (n : ℕ),polynomialFilter A (fun j=>Y j ω) (n:ℤ)=
        polynomialFilter B (fun j=>U j ω) (n:ℤ)+w n ω),
      ∃ good : Set Ω,MeasurableSet good ∧
        ((fun _=>1-η)≤ᵐ[μ] μ[(good.indicator (fun _=>(1:ℝ))) | ℱ 0]) ∧
        ∀ ω∈good,∀ N : ℕ,
          (∀ t∈Finset.Ico (2*(p+q)) N,‖e (t-(p+q-1)) ω‖≤δ) →
          actualJointPrincipalStatement p q (p+q) A B T (fun n=>WithLp.ofLp (e n ω))
            (fun j=>Y j ω) (fun j=>U j ω) (fun j=>R j ω) c E (2*(p+q)) N := by
  obtain ⟨c,hc,hsource⟩ := source_scalar_original_edge_comparison_constants p q hp hq A B T
    δ Mref s K σ2 hδ href hs hK hσ
  refine ⟨c,hc,?_⟩
  intro η hη
  obtain ⟨E,hE,hprob⟩ := hsource η hη
  refine ⟨E,hE,?_⟩
  intro Ω mΩ μ hμ ℱ hTropp w hw hMoment hmean hvar R hR hRb e he Y U hplant
  let D:=sourceFrozenComparisonRow p q (p+q) A B T δ c R e w
  let good : Set Ω:={ω | ∀ N,(∑ t∈Finset.Ico (2*(p+q)) N,D t ω)≤E •(1:Mat ((p+q)+1))}
  have hD (t : ℕ) : Measurable (D t) := source_frozen_comparison_row_measurable p q (p+q) A B T δ c R
    (fun j=>(hR j).mono (ℱ.le 0)) e (fun j=>(he j).mono (ℱ.le j)) w
    (fun j=>(hw j).mono (ℱ.le (j+1))) t
  refine ⟨good,all_time_matrix_comparison_measurable ((p+q)+1) (2*(p+q)) D hD E,
    hprob μ ℱ hTropp w hw hMoment hmean hvar R hR hRb e he,?_⟩
  intro ω hω N hball
  have hpw (n : ℕ) : polynomialFilter A (fun j=>Y j ω) (n:ℤ)=
      polynomialFilter B (fun j=>U j ω) (n:ℤ)+natInnovationSignal (fun j=>w j ω) (n:ℤ) := by
    simpa only [nat_innovation_signal_ofNat] using hplant ω n
  apply actual_filtered_joint_statement p q (p+q) A B hA0 hA hB T (fun n=>WithLp.ofLp (e n ω))
    (fun j=>Y j ω) (fun j=>U j ω) (natInnovationSignal (fun j=>w j ω)) (fun j=>R j ω)
    hpw (2*(p+q)) N (by omega) c E
  apply le_trans ?_ (hω N)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro t ht
  exact (source_frozen_row_before_exit p q (p+q) A B T δ c R e w t ω
    (by have := (Finset.mem_Ico.mp ht).1;omega) (hball t ht)).symm

/-- The actual FIR annihilator cancels the fresh-noise numerator identically, including the zero-width block q=1. -/
theorem frozen_comparison_noise_fir_zero (q d : ℕ) (B : ℝ[X])
    (T : Vec d →ₗ[ℝ] ((Fin 0 → ℝ) × (Fin q → ℝ))) (f : Vec d) :
    frozenComparisonNoise 0 q d 1 B T f=0 := by
  have ho : outputIncrement 0 (T f).1=0 := by simp [outputIncrement]
  have hn (Bh : ℝ[X]) : rawNoiseMatrix (0+q-1) 0 q 1 Bh=0 := by
    ext a j
    cases a with
    | inl i => exact Fin.elim0 i
    | inr i => simp [rawNoiseMatrix,rawNoisePolynomial]
  simp only [frozenComparisonNoise,ho,add_zero,hn]
  have hz : chronologicalMatrix (0:Matrix (Fin 0⊕Fin q) (Fin (0+q-1)) ℝ)=0 := rfl
  rw [hz,Matrix.mul_zero]

/-- Every FIR comparison row is exactly zero at c=1, so its joint comparison needs no random matrix inequality. -/
theorem source_frozen_comparison_row_fir_zero {Ω : Type*} (q d : ℕ) (B : ℝ[X])
    (T : Vec d →ₗ[ℝ] ((Fin 0 → ℝ) × (Fin q → ℝ))) (δ : ℝ)
    (R : ℤ → Ω → ℝ) (e : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (w : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    sourceFrozenComparisonRow 0 q d 1 B T δ 1 R e w t ω=0 := by
  simp only [sourceFrozenComparisonRow,frozen_comparison_noise_fir_zero]
  simp [predictive_augmentation_action]


/-- FIR models have the same actual joint lower bounds deterministically, including the memoryless b=0 endpoint, with c=1 and E=0. -/
theorem fir_actual_filtered_joint_statement (q d : ℕ) (B : ℝ[X]) (hB : B.natDegree<q)
    (T : Vec d →ₗ[ℝ] ((Fin 0 → ℝ) × (Fin q → ℝ))) (e : ℕ → Vec d)
    (Y U W R : Signal)
    (hplant : ∀ n : ℕ,polynomialFilter 1 Y (n:ℤ)=polynomialFilter B U (n:ℤ)+W (n:ℤ))
    (edge N : ℕ) (hedge : 0+q-1≤edge) :
    actualJointPrincipalStatement 0 q d 1 B T e Y U R 1 0 edge N := by
  apply actual_filtered_joint_statement 0 q d 1 B (by simp) (by simp) hB T e Y U W R hplant edge N hedge 1 0
  simp [frozen_comparison_noise_fir_zero,predictive_augmentation_action]

end GramCov.SourceWeak
