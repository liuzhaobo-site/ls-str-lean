import Paper.RecordRecurrence
import Paper.EuclideanOperator

set_option autoImplicit false
namespace GramCov.RecordMeasure
open Polynomial Matrix
open scoped BigOperators

abbrev BoundaryCoordinates (P B : ℝ[X]) := (Fin P.natDegree ⊕ Fin B.natDegree) → ℝ

noncomputable def boundaryOutputLinear (P B : ℝ[X]) : BoundaryCoordinates P B →ₗ[ℝ] ℝ :=
  (B.coeff 0)⁻¹ • ((∑ i : Fin P.natDegree,P.coeff (i.val+1) •
    (LinearMap.proj (Sum.inl i) : BoundaryCoordinates P B →ₗ[ℝ] ℝ))-
    (∑ i : Fin B.natDegree,B.coeff (i.val+1) •
      (LinearMap.proj (Sum.inr i) : BoundaryCoordinates P B →ₗ[ℝ] ℝ)))

noncomputable def boundaryStepLinear (P B : ℝ[X]) : BoundaryCoordinates P B →ₗ[ℝ] BoundaryCoordinates P B :=
  LinearMap.pi (fun j : Fin P.natDegree ⊕ Fin B.natDegree=>match j with
    | Sum.inl i=>if hi : (0:ℕ) < i.val then
        (LinearMap.proj (Sum.inl ⟨i.val-1,by have :=i.isLt; omega⟩) : BoundaryCoordinates P B →ₗ[ℝ] ℝ) else 0
    | Sum.inr i=>if hi : (0:ℕ) < i.val then
        (LinearMap.proj (Sum.inr ⟨i.val-1,by have :=i.isLt; omega⟩) : BoundaryCoordinates P B →ₗ[ℝ] ℝ) else boundaryOutputLinear P B)

noncomputable def boundaryState (P B : ℝ[X]) (h y : ℤ → ℝ) (t : ℤ) : BoundaryCoordinates P B :=
  fun j=>match j with
    | Sum.inl i=>h (t-(i.val:ℤ)-1)
    | Sum.inr i=>y (t-(i.val:ℤ)-1)

theorem boundary_output_apply (P B : ℝ[X]) (h y : ℤ → ℝ) (t : ℤ) :
    boundaryOutputLinear P B (boundaryState P B h y t)=
      (B.coeff 0)⁻¹*((∑ i∈Finset.range P.natDegree,P.coeff (i+1)*h (t-(i:ℤ)-1))-
        (∑ i∈Finset.range B.natDegree,B.coeff (i+1)*y (t-(i:ℤ)-1))) := by
  simp only [boundaryOutputLinear,LinearMap.smul_apply,LinearMap.sub_apply,
    LinearMap.sum_apply,LinearMap.proj_apply,smul_eq_mul,boundaryState]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>P.coeff (i+1)*h (t-(i:ℤ)-1)),
    Fin.sum_univ_eq_sum_range (fun i : ℕ=>B.coeff (i+1)*y (t-(i:ℤ)-1))]

theorem actual_boundary_output (P B : ℝ[X]) (h y : ℤ → ℝ) (t : ℤ)
    (hB : B.coeff 0≠0) (hzero : h t=0)
    (heq : GramCov.SourceWeak.polynomialFilter B y t=GramCov.SourceWeak.polynomialFilter P h t) :
    y t=boundaryOutputLinear P B (boundaryState P B h y t) := by
  rw [boundary_output_apply]
  apply (eq_inv_mul_iff_mul_eq₀ hB).mpr
  rw [GramCov.SourceWeak.polynomial_filter_coefficients,
    GramCov.SourceWeak.polynomial_filter_coefficients,Finset.sum_range_succ',Finset.sum_range_succ'] at heq
  simp only [Nat.cast_zero,sub_zero,hzero,mul_zero,zero_add] at heq
  have hshift (f : ℤ → ℝ) (Q : ℝ[X]) :
      (∑ i∈Finset.range Q.natDegree,Q.coeff (i+1)*f (t-((i+1:ℕ):ℤ)))=
        ∑ i∈Finset.range Q.natDegree,Q.coeff (i+1)*f (t-(i:ℤ)-1) := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 2
    push_cast
    ring
  rw [hshift y B,hshift h P] at heq
  linarith

theorem actual_boundary_state_step (P B : ℝ[X]) (h y : ℤ → ℝ) (t : ℤ)
    (hB : B.coeff 0≠0) (hzero : h t=0)
    (heq : GramCov.SourceWeak.polynomialFilter B y t=GramCov.SourceWeak.polynomialFilter P h t) :
    boundaryState P B h y (t+1)=boundaryStepLinear P B (boundaryState P B h y t) := by
  funext j
  cases j with
  | inl i=>
    by_cases hi : (0:ℕ) < i.val
    · simp only [boundaryStepLinear,LinearMap.pi_apply,dif_pos hi,LinearMap.proj_apply,boundaryState]
      congr 1
      omega
    · have hi0 : i.val=0 :=by omega
      simp only [boundaryStepLinear,LinearMap.pi_apply,dif_neg hi,LinearMap.zero_apply,boundaryState,hi0,
        Nat.cast_zero,sub_zero]
      simpa only [add_sub_cancel_right] using hzero
  | inr i=>
    by_cases hi : (0:ℕ) < i.val
    · simp only [boundaryStepLinear,LinearMap.pi_apply,dif_pos hi,LinearMap.proj_apply,boundaryState]
      congr 1
      omega
    · have hi0 : i.val=0 :=by omega
      simp only [boundaryStepLinear,LinearMap.pi_apply,dif_neg hi,boundaryState,hi0,Nat.cast_zero,sub_zero,
        add_sub_cancel_right]
      exact actual_boundary_output P B h y t hB hzero heq

theorem actual_boundary_state_future (P B : ℝ[X]) (h y : ℤ → ℝ) (N : ℤ)
    (hB : B.coeff 0≠0) (hzero : ∀ t : ℤ,N≤t → h t=0)
    (heq : ∀ t : ℤ,N≤t → GramCov.SourceWeak.polynomialFilter B y t=GramCov.SourceWeak.polynomialFilter P h t) :
    ∀ n : ℕ,boundaryState P B h y (N+(n:ℤ))=
      ((boundaryStepLinear P B)^n) (boundaryState P B h y N) := by
  intro n
  induction n with
  | zero=>simp only [Nat.cast_zero,add_zero,pow_zero,Module.End.one_apply]
  | succ n ih=>
    rw [Nat.cast_add,Nat.cast_one,←add_assoc,
      actual_boundary_state_step P B h y (N+(n:ℤ)) hB (hzero _ (by omega)) (heq _ (by omega)),
      ih,pow_succ']
    rfl

noncomputable def boundaryOutputAtEuclidean (P B : ℝ[X]) (n : ℕ) :
    EuclideanSpace ℝ (Fin P.natDegree ⊕ Fin B.natDegree) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (((boundaryOutputLinear P B).comp
    ((boundaryStepLinear P B)^n)).comp
      (WithLp.linearEquiv 2 ℝ (BoundaryCoordinates P B)).toLinearMap)

theorem actual_boundary_output_uniform (P B : ℝ[X]) (k : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (h y : ℤ → ℝ) (N : ℤ),
      B.coeff 0≠0 → (∀ t : ℤ,N≤t → h t=0) →
      (∀ t : ℤ,N≤t → GramCov.SourceWeak.polynomialFilter B y t=GramCov.SourceWeak.polynomialFilter P h t) →
      ∀ n : ℕ,n<k → |y (N+(n:ℤ))|≤C*‖WithLp.toLp 2 (boundaryState P B h y N)‖ := by
  let C : ℝ:=∑ i∈Finset.range k,‖boundaryOutputAtEuclidean P B i‖
  refine ⟨C,Finset.sum_nonneg (fun i hi=>norm_nonneg _),?_⟩
  intro h y N hB hzero heq n hn
  have hstate:=actual_boundary_state_future P B h y N hB hzero heq n
  have hout:=actual_boundary_output P B h y (N+(n:ℤ)) hB (hzero _ (by omega)) (heq _ (by omega))
  have hCn : ‖boundaryOutputAtEuclidean P B n‖≤C := by
    exact Finset.single_le_sum (fun i hi=>norm_nonneg _) (Finset.mem_range.mpr hn)
  calc
    |y (N+(n:ℤ))|=‖boundaryOutputAtEuclidean P B n
      (WithLp.toLp 2 (boundaryState P B h y N))‖ := by
        rw [hout,hstate]
        rfl
    _ ≤ ‖boundaryOutputAtEuclidean P B n‖*‖WithLp.toLp 2 (boundaryState P B h y N)‖ :=
      (boundaryOutputAtEuclidean P B n).le_opNorm _
    _ ≤ C*‖WithLp.toLp 2 (boundaryState P B h y N)‖ :=
      mul_le_mul_of_nonneg_right hCn (norm_nonneg _)

theorem actual_record_end_output_uniform (P B : ℝ[X]) (k : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (a b : ℤ) (q : ℤ → ℝ) (c : ℕ → ℝ),
      B.coeff 0≠0 → (B : PowerSeries ℝ)*PowerSeries.mk c=(P : PowerSeries ℝ) →
      ∀ n : ℕ,n<k →
        |realRecordResponse (retainedRecord a b q) c (b+(n:ℤ))|≤
          C*‖WithLp.toLp 2 (boundaryState P B (retainedRecord a b q)
            (realRecordResponse (retainedRecord a b q) c) b)‖ := by
  obtain ⟨C,hC,hbound⟩:=actual_boundary_output_uniform P B k
  refine ⟨C,hC,?_⟩
  intro a b q c hB hc n hn
  apply hbound (retainedRecord a b q) (realRecordResponse (retainedRecord a b q) c) b hB _ _ n hn
  · intro t ht
    rw [retained_record_apply,if_neg]
    omega
  · intro t ht
    exact actual_record_response_denominator P B (retainedRecord a b q) c hc t

/-- The actual preserved source filter initialized at the fixed original a, with no restart truncation. -/
noncomputable def preservedResponse (a : ℤ) (q : ℤ → ℝ) (c : ℕ → ℝ) (t : ℤ) : ℝ :=
  ∑ l∈Finset.Ico a (t+1),q l*realCausalCoefficient c (t-l)

theorem retained_record_response_interval (a b : ℤ) (q : ℤ → ℝ) (c : ℕ → ℝ) (t : ℤ) :
    realRecordResponse (retainedRecord a b q) c t=
      ∑ l∈Finset.Ico a b,q l*realCausalCoefficient c (t-l) := by
  classical
  have hh:=Finset.sum_subset (retained_record_support a b q)
    (f:=fun l=>retainedRecord a b q l*realCausalCoefficient c (t-l))
  have he := hh (fun l hl hn=>by dsimp only; rw [Finsupp.notMem_support_iff.mp hn,zero_mul])
  change (∑ l∈(retainedRecord a b q).support,retainedRecord a b q l*realCausalCoefficient c (t-l))=_
  rw [he]
  apply Finset.sum_congr rfl
  intro l hl
  dsimp only
  rw [retained_record_apply,if_pos (Finset.mem_Ico.mp hl)]

theorem retained_response_before_end (a b : ℤ) (q : ℤ → ℝ) (c : ℕ → ℝ) (t : ℤ) (ht : t<b) :
    realRecordResponse (retainedRecord a b q) c t=preservedResponse a q c t := by
  rw [retained_record_response_interval]
  unfold preservedResponse
  symm
  apply Finset.sum_subset (Finset.Ico_subset_Ico le_rfl (by omega))
  intro l hl hnot
  have hln : ¬0≤t-l := by
    have hlow:=(Finset.mem_Ico.mp hl).1
    simp only [Finset.mem_Ico,not_and_or,not_le,not_lt] at hnot
    omega
  simp only [realCausalCoefficient,if_neg hln,mul_zero]

theorem retained_state_is_preserved_state (P B : ℝ[X]) (a b : ℤ) (q : ℤ → ℝ) (c : ℕ → ℝ) :
    boundaryState P B (retainedRecord a b q) (realRecordResponse (retainedRecord a b q) c) b=
      boundaryState P B (fun t=>if a≤t then q t else 0) (preservedResponse a q c) b := by
  funext j
  cases j with
  | inl i=>
    change retainedRecord a b q (b-(i.val:ℤ)-1)=_
    rw [retained_record_apply]
    have ht : b-(i.val:ℤ)-1<b :=by omega
    simp only [and_iff_left ht]
    rfl
  | inr i=>
    exact retained_response_before_end a b q c _ (by omega)

noncomputable def weakEndState (h : ℤ → ℝ) (b : ℤ) (k : ℕ) : Fin k → ℝ :=
  fun i=>h (b-(i.val:ℤ)-1)

theorem weak_end_lag_bound (h : ℤ → ℝ) (b : ℤ) (k : ℕ)
    (hzero : ∀ t : ℤ,b≤t → h t=0) (n : ℕ) (hn : n<k) (i : Fin (k+1)) :
    |h (b+(n:ℤ)-(i:ℤ))|≤‖WithLp.toLp 2 (weakEndState h b k)‖ := by
  by_cases ht : b≤b+(n:ℤ)-(i:ℤ)
  · rw [hzero _ ht,abs_zero]
    exact norm_nonneg _
  · let r : Fin k:=⟨i.val-n-1,by have :=i.isLt; omega⟩
    have he : b+(n:ℤ)-(i:ℤ)=b-(r.val:ℤ)-1 :=by
      dsimp only [r]
      omega
    rw [he]
    exact PiLp.norm_apply_le (WithLp.toLp 2 (weakEndState h b k)) r

theorem actual_record_end_preserved_output_uniform (P B : ℝ[X]) (k : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (a b : ℤ) (q : ℤ → ℝ) (c : ℕ → ℝ),
      B.coeff 0≠0 → (B : PowerSeries ℝ)*PowerSeries.mk c=(P : PowerSeries ℝ) →
      ∀ n : ℕ,n<k →
        |realRecordResponse (retainedRecord a b q) c (b+(n:ℤ))|≤
          C*‖WithLp.toLp 2 (boundaryState P B (fun t=>if a≤t then q t else 0)
            (preservedResponse a q c) b)‖ := by
  obtain ⟨C,hC,hbound⟩:=actual_record_end_output_uniform P B k
  refine ⟨C,hC,?_⟩
  intro a b q c hB hc n hn
  have hh:=hbound a b q c hB hc n hn
  rw [retained_state_is_preserved_state] at hh
  exact hh

theorem retained_record_before_zero (a : ℤ) (N : ℕ) (q : ℤ → ℝ) (t : ℤ) (ht : t<0) :
    retainedRecord a (N:ℤ) q t=retainedRecord a 0 q t := by
  rw [retained_record_apply,retained_record_apply]
  have htN : t<(N:ℤ) :=by omega
  simp only [and_iff_left ht,and_iff_left htN]

theorem retained_response_before_zero (a : ℤ) (N : ℕ) (q : ℤ → ℝ) (c : ℕ → ℝ)
    (t : ℤ) (ht : t<0) :
    realRecordResponse (retainedRecord a (N:ℤ) q) c t=
      realRecordResponse (retainedRecord a 0 q) c t := by
  rw [retained_response_before_end a (N:ℤ) q c t (by omega),
    retained_response_before_end a 0 q c t ht]

theorem observed_initial_outer_rows_fixed (k N : ℕ) (q : ℤ → ℝ)
    (c : ℕ → ℝ) (t : ℤ) (ht : t<0) (i : Fin (k+1)) :
    retainedRecord (-(k:ℤ)) (N:ℤ) q (t-(i:ℤ))=
      retainedRecord (-(k:ℤ)) 0 q (t-(i:ℤ)) ∧
    realRecordResponse (retainedRecord (-(k:ℤ)) (N:ℤ) q) c t=
      realRecordResponse (retainedRecord (-(k:ℤ)) 0 q) c t := by
  exact ⟨retained_record_before_zero _ N q _ (by omega),
    retained_response_before_zero _ N q c t ht⟩

end GramCov.RecordMeasure
