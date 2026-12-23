import Paper.SourceFilterGram
import Paper.SourceActualStrongUpper

set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators
open Paper002.Moment.BurstWindow

/-- The actual zero-history true-controller reference output is the causal original reference. -/
theorem source_true_reference_output_signal (p q : ℕ) (truth : Vec (p+(q+1)))
    (hb : truth (Fin.natAdd p 0)≠0) (r : ℕ→ℝ) :
    fixedOutputSignal p q truth truth r 0=causalSignal r := by
  funext t
  by_cases ht : 0≤t
  · obtain ⟨n,rfl⟩:=Int.eq_ofNat_of_zero_le ht
    simpa only [causalSignal,Int.natCast_nonneg,if_true,Int.toNat_natCast] using actual_true_reference_output p q truth r hb n
  · rw [fixed_output_negative p q truth truth r 0 t (by omega)]
    simp only [causalSignal,if_neg ht]

/-- The reference regressor in actual B.2 is precisely B filtering the true-controller reference record. -/
theorem source_reference_filtered_identity (p q d : ℕ) (A B : ℝ[X])
    (Γ : Matrix (Fin p⊕Fin q) (Fin d) ℝ) (Y U R : Signal)
    (hY : Y=R) (hBU : polynomialFilter B U=polynomialFilter A R) (n : ℤ) :
    Γᵀ*ᵥ(fun a=>polynomialFilter (rawReferencePolynomial p q A B a) R n)=
      fun i=>polynomialFilter B (fun t=>(Γᵀ*ᵥsignalRegressor p q Y U t) i) n := by
  have hraw (a : Fin p⊕Fin q) : polynomialFilter B (fun t=>signalRegressor p q Y U t a)=
      polynomialFilter (rawReferencePolynomial p q A B a) R:=by
    rw [filter_actual_regressor_coordinate]
    cases a with
    | inl i=>simpa only [hY,Sum.elim_inl,rawReferencePolynomial]
    | inr i=>
      simp only [Sum.elim_inr,rawReferencePolynomial]
      rw [polynomial_filter_composition,hBU,←polynomial_filter_composition]
  ext i
  have hh:=congrFun (finite_linear_filter B (fun a=>Γ a i) (fun a t=>signalRegressor p q Y U t a)) n
  simp_rw [hraw] at hh
  exact hh.symm

/-- Physical Sum-index coordinates in the B.2 reference are exactly the same finite source reference row. -/
theorem source_actual_reference_signal_row (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (r : ℕ→ℝ) (n : ℕ) :
    let T:=sourceFiniteParameterMap p (q+1) m k Ac Bc S W
    let Γ:=LinearMap.toMatrix' ((signedParameterEquiv p (q+1)).toLinearMap.comp T)
    Γᵀ*ᵥsignalRegressor p (q+1) (fixedOutputSignal p q truth truth r 0)
      (fixedInputSignal p q truth truth r 0) (n:ℤ)=
      (sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*ᵥPaper002.closedPhi p q
        (fixedStateRun p q truth truth r 0 n) (r n) := by
  dsimp only
  rw [fixed_regressor_signal_coordinates]
  ext i
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_add,Matrix.transpose_apply,
    source_finite_parameter_matrix,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
    Fin.append_left,Fin.append_right,signalRegressor,Sum.elim_inl,Sum.elim_inr]

/-- The actual B.2 reference Gram has the original uniform lower comparison with the actual true-controller reference Gram. -/
theorem source_actual_reference_gram (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (A B Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=A)
    (hmodelB : impulseInputPolynomial p q truth=B)
    (hb : truth (Fin.natAdd p 0)≠0)
    (hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z B≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m) :
    ∃C : ℝ,1≤C ∧ ∀(r : ℕ→ℝ)(N : ℕ)(x : Vec (m+(k+1))),
      let T:=sourceFiniteParameterMap p (q+1) m k Ac Bc S W
      let rr:=fun j=>(sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*ᵥPaper002.closedPhi p q
        (fixedStateRun p q truth truth r 0 j) (r j)
      let mref:=fun j=>frozenComparisonReference p (q+1) (m+(k+1)) A B T (causalSignal r) (j:ℤ)
      (∑t∈Finset.range N,(x ⬝ᵥrr t)^2)≤C*(∑t∈Finset.range N,(x ⬝ᵥmref t)^2) := by
  obtain ⟨C,hC,hgram⟩:=source_polynomial_vector_filter_gram B hmin
  refine ⟨C,hC,?_⟩
  intro r N x
  dsimp only
  let T:=sourceFiniteParameterMap p (q+1) m k Ac Bc S W
  let Γ:=LinearMap.toMatrix' ((signedParameterEquiv p (q+1)).toLinearMap.comp T)
  let Y:=fixedOutputSignal p q truth truth r 0
  let U:=fixedInputSignal p q truth truth r 0
  let v:=fun t=>Γᵀ*ᵥsignalRegressor p (q+1) Y U t
  have hY : Y=causalSignal r:=source_true_reference_output_signal p q truth hb r
  have hBU : polynomialFilter B U=polynomialFilter A (causalSignal r):=by
    rw [←hY]
    funext t
    by_cases ht : 0≤t
    · obtain ⟨n,rfl⟩:=Int.eq_ofNat_of_zero_le ht
      have hh:=fixed_signal_plant_equation p q truth truth r 0 n
      simpa only [hmodelA,hmodelB,Pi.zero_apply,add_zero] using hh.symm
    · rw [zero_prehistory_polynomial_filter _ _ (fixed_input_negative p q truth truth r 0) t (by omega),
        zero_prehistory_polynomial_filter _ _ (fixed_output_negative p q truth truth r 0) t (by omega)]
  have hv : ∀j<0,v j=0:=by
    intro j hj
    have he : signalRegressor p (q+1) Y U j=0:=by
      funext a
      cases a with
      | inl i=>exact fixed_output_negative p q truth truth r 0 _ (by omega)
      | inr i=>exact fixed_input_negative p q truth truth r 0 _ (by omega)
    dsimp only [v]
    rw [he,Matrix.mulVec_zero]
  have hh:=(hgram (m+(k+1)) v hv N x).1
  have hr (j : ℕ) : v (j:ℤ)=(sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*ᵥPaper002.closedPhi p q
      (fixedStateRun p q truth truth r 0 j) (r j):=source_actual_reference_signal_row p q m k truth Ac Bc S W r j
  have hm (j : ℕ) : (fun i=>polynomialFilter B (fun n=>v n i) (j:ℤ))=
      frozenComparisonReference p (q+1) (m+(k+1)) A B T (causalSignal r) (j:ℤ):=
    (source_reference_filtered_identity p (q+1) (m+(k+1)) A B Γ Y U (causalSignal r) hY hBU (j:ℤ)).symm
  simpa only [hr,hm] using hh

/-- Omitting the bounded initial reference rows costs only a fixed quadratic remainder, with source constants independent of c0 and the entry condition number. -/
theorem source_actual_reference_window_gram (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (A B Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=A)
    (hmodelB : impulseInputPolynomial p q truth=B)
    (hb : truth (Fin.natAdd p 0)≠0)
    (hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z B≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (Y : ℝ) (hY : 0≤Y) :
    ∃C Q : ℝ,1≤C ∧ 0≤Q ∧ ∀(r : ℕ→ℝ),(∀j,|r j|≤Y)→∀(edge N : ℕ)(x : Vec (m+(k+1))),
      let T:=sourceFiniteParameterMap p (q+1) m k Ac Bc S W
      let rr:=fun j=>(sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*ᵥPaper002.closedPhi p q
        (fixedStateRun p q truth truth r 0 j) (r j)
      let mref:=fun j=>frozenComparisonReference p (q+1) (m+(k+1)) A B T (causalSignal r) (j:ℤ)
      (∑t∈Finset.range N,(x ⬝ᵥrr t)^2)≤C*(∑t∈Finset.Ico edge N,(x ⬝ᵥmref t)^2)+
        C*(edge:ℝ)*Q^2*‖WithLp.toLp 2 x‖^2 := by
  obtain ⟨C,hC,hgram⟩:=source_actual_reference_gram p q m k truth A B Ac Bc hmodelA hmodelB hb hmin S W
  let T:=sourceFiniteParameterMap p (q+1) m k Ac Bc S W
  let Γ:=LinearMap.toMatrix' ((signedParameterEquiv p (q+1)).toLinearMap.comp T)
  obtain ⟨Q,hQ,hbound⟩:=coordinate_reference_uniform_bound p (q+1) Γ A B Y hY
  refine ⟨C,Q,hC,hQ.le,?_⟩
  intro r hr edge N x
  dsimp only
  let mref:=fun j : ℕ=>frozenComparisonReference p (q+1) (m+(k+1)) A B T (causalSignal r) (j:ℤ)
  have hcausal : ∀j : ℤ,|causalSignal r j|≤Y:=by
    intro j
    by_cases hj : 0≤j
    · simpa only [causalSignal,if_pos hj] using hr j.toNat
    · simpa only [causalSignal,if_neg hj,abs_zero] using hY
  have hm (j : ℕ) : ‖WithLp.toLp 2 (mref j)‖≤Q:=hbound (causalSignal r) hcausal (j:ℤ)
  have hterm (j : ℕ) : (x ⬝ᵥmref j)^2≤Q^2*‖WithLp.toLp 2 x‖^2:=by
    have hh:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (mref j)
    have hnorm:=pow_le_pow_left₀ (norm_nonneg _) (hm j) 2
    simp only [←coordinate_square_euclidean,coordinateSquare,dotProduct] at hnorm ⊢
    have hx : 0≤∑i : Fin (m+(k+1)),(x i)^2:=Finset.sum_nonneg (fun i hi=>sq_nonneg _)
    exact hh.trans ((mul_le_mul_of_nonneg_left hnorm hx).trans_eq (by ring))
  have hmiss:=shifted_prefix_energy_upper (fun j=>(x ⬝ᵥmref j)^2) 0 edge N (Nat.zero_le _)
    (Q^2*‖WithLp.toLp 2 x‖^2) (by positivity) (fun j hj=>hterm j)
  simp only [Nat.sub_zero] at hmiss
  have hh:=(hgram r N x).trans (mul_le_mul_of_nonneg_left hmiss (zero_le_one.trans hC))
  convert hh using 1 <;> ring

end GramCov.RecordMeasure
