import Paper.BurstKernelRecurrence
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace GramCov.RecordMeasure
open GramCov.SourceWeak

-- The finite history forcing is quantitatively controlled by the actual lag state, without an initial moment bound.
theorem initial_history_degree_bound (P : ℝ[X]) (h : ℤ → ℝ) :
    (initialHistoryPolynomial P h).natDegree≤P.natDegree := by
  unfold initialHistoryPolynomial
  cases hd:P.natDegree with
  | zero=>simp
  | succ d=>
    have hh:=PowerSeries.natDegree_trunc_lt
      (PowerSeries.mk (fun n : ℕ=>polynomialFilter P (negativeHistory h) (n:ℤ))) d
    omega

theorem finite_initial_history_coefficient_bound (P : ℝ[X]) (h : ℤ → ℝ) (L : ℝ) (hL : 0≤L)
    (hh : ∀ i : Fin P.natDegree,|h (-(i.val:ℤ)-1)|≤L) (n : ℕ) :
    |(initialHistoryPolynomial P h).coeff n|≤(∑ j∈Finset.range (P.natDegree+1),|P.coeff j|)*L := by
  rw [initial_history_polynomial_coefficient,polynomial_filter_coefficients,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  dsimp only [negativeHistory]
  split_ifs with hneg
  · have hjd:=Finset.mem_range.mp hj
    have hi : j-n-1<P.natDegree := by omega
    have he : (n:ℤ)-(j:ℤ)=-((j-n-1:ℕ):ℤ)-1 := by omega
    rw [he]
    exact hh ⟨j-n-1,hi⟩
  · simpa only [abs_zero] using hL

theorem boundary_history_forcing_bound (P B : ℝ[X]) (h y : ℤ → ℝ) :
    let E:=initialHistoryPolynomial P h-initialHistoryPolynomial B y
    E.natDegree≤max P.natDegree B.natDegree ∧ ∀ n : ℕ,
      |E.coeff n|≤((∑ j∈Finset.range (P.natDegree+1),|P.coeff j|)+
        (∑ j∈Finset.range (B.natDegree+1),|B.coeff j|))*‖WithLp.toLp 2 (boundaryState P B h y 0)‖ := by
  dsimp only
  constructor
  · exact Polynomial.natDegree_sub_le _ _ |>.trans
      (max_le_max (initial_history_degree_bound P h) (initial_history_degree_bound B y))
  · intro n
    let S:=boundaryState P B h y 0
    have hcoord (i : Fin P.natDegree ⊕ Fin B.natDegree) : |S i|≤‖WithLp.toLp 2 S‖ := by
      have hh : (S i)^2≤∑ j : Fin P.natDegree ⊕ Fin B.natDegree,(S j)^2:=
        Finset.single_le_sum (fun j _=>sq_nonneg _) (Finset.mem_univ i)
      have hn:‖WithLp.toLp 2 S‖^2=∑ j : Fin P.natDegree ⊕ Fin B.natDegree,(S j)^2 := by
        rw [EuclideanSpace.norm_sq_eq]
        change (∑ j : Fin P.natDegree ⊕ Fin B.natDegree,‖S j‖^2)=_
        simp only [Real.norm_eq_abs,sq_abs]
      have hnorm:=norm_nonneg (WithLp.toLp 2 S)
      nlinarith [sq_abs (S i)]
    have hp:=finite_initial_history_coefficient_bound P h ‖WithLp.toLp 2 S‖ (norm_nonneg _)
      (fun i=>by simpa only [S,boundaryState,Int.zero_sub] using hcoord (Sum.inl i)) n
    have hb:=finite_initial_history_coefficient_bound B y ‖WithLp.toLp 2 S‖ (norm_nonneg _)
      (fun i=>by simpa only [S,boundaryState,Int.zero_sub] using hcoord (Sum.inr i)) n
    rw [Polynomial.coeff_sub]
    exact (abs_sub _ _).trans (by nlinarith only [hp,hb])

-- This is a fixed stable realization estimate: the system constants precede all actual histories.
theorem rational_homogeneous_boundary_geometric (P B : ℝ[X])
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0) :
    ∃ C ρ : ℝ,0<C ∧ 0<ρ ∧ ρ<1 ∧ ∀ (h y : ℤ → ℝ),
      (∀ n : ℕ,h (n:ℤ)=0) →
      (∀ n : ℕ,polynomialFilter B y (n:ℤ)=polynomialFilter P h (n:ℤ)) →
      ∀ n : ℕ,|y (n:ℤ)|≤C*ρ^n*‖WithLp.toLp 2 (boundaryState P B h y 0)‖ := by
  obtain ⟨cinv,h0,hs,⟨ρ,CI,hρ,hρ1,hCI,hgeom⟩,hinv⟩:=minimum_phase_causal_inverse B hmin
  let L:=max P.natDegree B.natDegree
  let K:=(∑ j∈Finset.range (P.natDegree+1),|P.coeff j|)+
    (∑ j∈Finset.range (B.natDegree+1),|B.coeff j|)
  let T:=∑ j∈Finset.range (L+1),(ρ^j)⁻¹
  have hK : 0≤K:=by dsimp [K];positivity
  have hT : 0≤T:=by dsimp [T];positivity
  refine ⟨1+CI*K*T,ρ,by positivity,hρ,hρ1,?_⟩
  intro h y hh heq
  let E:=initialHistoryPolynomial P h-initialHistoryPolynomial B y
  have hmk : PowerSeries.mk (fun n : ℕ=>h (n:ℤ))=0 := by
    ext n
    simp only [PowerSeries.coeff_mk,hh,map_zero]
  have hseries : (B:PowerSeries ℝ)*PowerSeries.mk (fun n : ℕ=>y (n:ℤ))=(E:PowerSeries ℝ) := by
    ext n
    have hb:=full_history_filter B y n
    have hp:=full_history_filter P h n
    rw [hmk,mul_zero,map_zero,zero_add] at hp
    have he:=heq n
    rw [hb,hp] at he
    simp only [E,Polynomial.coe_sub,map_sub,Polynomial.coeff_coe]
    linarith
  have hsol : PowerSeries.mk (fun n : ℕ=>y (n:ℤ))=PowerSeries.mk cinv*(E:PowerSeries ℝ) := by
    rw [←hseries,←mul_assoc,mul_comm (PowerSeries.mk cinv) (B:PowerSeries ℝ),hinv,one_mul]
  have hbound:=boundary_history_forcing_bound P B h y
  have hEsum : (∑ j∈Finset.range (E.natDegree+1),|E.coeff j| *(ρ^j)⁻¹)≤
      (K*‖WithLp.toLp 2 (boundaryState P B h y 0)‖)*T := by
    calc
      _≤∑ j∈Finset.range (E.natDegree+1),(K*‖WithLp.toLp 2 (boundaryState P B h y 0)‖)*(ρ^j)⁻¹ := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right (hbound.2 j) (by positivity)
      _≤∑ j∈Finset.range (L+1),(K*‖WithLp.toLp 2 (boundaryState P B h y 0)‖)*(ρ^j)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by have hd:=hbound.1;change E.natDegree≤L at hd;omega))
          (fun j _ _=>by positivity)
      _=_:=by rw [←Finset.mul_sum]
  intro n
  have he:=congrArg (PowerSeries.coeff n) hsol
  simp only [PowerSeries.coeff_mk] at he
  rw [he,mul_comm (PowerSeries.mk cinv) (E:PowerSeries ℝ)]
  have hg:=finite_forcing_geometric cinv E ρ CI hρ hCI.le hgeom n
  have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEsum hCI.le) (pow_nonneg hρ.le n)
  have hnn:=mul_nonneg (pow_nonneg hρ.le n) (norm_nonneg (WithLp.toLp 2 (boundaryState P B h y 0)))
  nlinarith only [hg,hm,hnn]


theorem polynomial_filter_time_shift (P : ℝ[X]) (x : ℤ → ℝ) (N t : ℤ) :
    polynomialFilter P (fun s=>x (N+s)) t=polynomialFilter P x (N+t) := by
  rw [polynomial_filter_coefficients,polynomial_filter_coefficients]
  apply Finset.sum_congr rfl
  intro j hj
  congr 2
  ring

theorem rational_homogeneous_boundary_energy (P B : ℝ[X])
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0) :
    ∃ C : ℝ,0<C ∧ ∀ (h y : ℤ → ℝ) (N : ℤ),
      (∀ n : ℕ,h (N+(n:ℤ))=0) →
      (∀ n : ℕ,polynomialFilter B y (N+(n:ℤ))=polynomialFilter P h (N+(n:ℤ))) →
      ∀ t : ℕ,(∑ n∈Finset.range t,y (N+(n:ℤ))^2)≤C*‖WithLp.toLp 2 (boundaryState P B h y N)‖^2 := by
  obtain ⟨C,ρ,hC,hρ,hρ1,hbound⟩:=rational_homogeneous_boundary_geometric P B hmin
  have hρsq : ρ^2<1:=by nlinarith
  have hden : 0<1-ρ^2:=by linarith
  have hs : HasSum (fun n : ℕ=>(ρ^2)^n) (1-ρ^2)⁻¹:=
    hasSum_geometric_of_abs_lt_one (by simpa only [abs_of_nonneg (sq_nonneg ρ)] using hρsq)
  refine ⟨C^2*(1-ρ^2)⁻¹,by positivity,?_⟩
  intro h y N hh heq t
  have hg:=hbound (fun s=>h (N+s)) (fun s=>y (N+s)) hh (fun n=>by
    rw [polynomial_filter_time_shift,polynomial_filter_time_shift]
    exact heq n)
  have hstate : boundaryState P B (fun s=>h (N+s)) (fun s=>y (N+s)) 0=boundaryState P B h y N := by
    ext j
    cases j <;> simp only [boundaryState,zero_sub] <;> congr 1 <;> ring
  rw [hstate] at hg
  have hsum: (∑ n∈Finset.range t,y (N+(n:ℤ))^2)≤
      (C^2*‖WithLp.toLp 2 (boundaryState P B h y N)‖^2)*(∑ n∈Finset.range t,(ρ^2)^n) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hh:=pow_le_pow_left₀ (abs_nonneg _) (hg n) 2
    have hpow : (ρ^n)^2=(ρ^2)^n := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    simpa only [sq_abs,mul_pow,hpow,mul_assoc,mul_left_comm,mul_comm] using hh
  have hle: (∑ n∈Finset.range t,(ρ^2)^n)≤(1-ρ^2)⁻¹:=hs.summable.sum_le_tsum _ (fun n hn=>by positivity) |>.trans_eq hs.tsum_eq
  have hm:=mul_le_mul_of_nonneg_left hle (by positivity : 0≤C^2*‖WithLp.toLp 2 (boundaryState P B h y N)‖^2)
  nlinarith only [hsum,hm]

end GramCov.RecordMeasure
