import Paper.BurstPlantSignals
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak GramCov.RecordMeasure

-- latex/main.tex:1006-1011, equation C.3. Finite B convolution avoids a restart-zero approximation.
theorem plant_kernel_window_filter_energy_upper (p q : ℕ) (truth v : Vec (p+(q+1)))
    (hker : ∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥv=0)
    (Y U : ℤ → ℝ) (w : ℕ → ℝ)
      (hplant : ∀ n : ℕ,polynomialFilter (1-impulseOutputPolynomial p q truth) Y (n:ℤ)=
        polynomialFilter (impulseInputPolynomial p q truth) U (n:ℤ)+w n) (N t : ℕ) :
    (∑ n∈Finset.range t,(∑ j : Fin (q+1),v (Fin.natAdd p j)*w (N+(n+q-j.val)))^2)≤
      ((q:ℝ)+1)*(∑ j : Fin (q+1),truth (Fin.natAdd p j)^2)*
      (∑ n∈Finset.range (t+q),(physicalSignalRegressor p q Y U (N+n) ⬝ᵥv)^2) := by
  have hb:=finite_filter_energy_upper q t (fun j=>truth (Fin.natAdd p j))
    (fun n=>physicalSignalRegressor p q Y U (N+n) ⬝ᵥv)
  have he (n : ℕ) : (∑ j : Fin (q+1),truth (Fin.natAdd p j)*
      (physicalSignalRegressor p q Y U (N+(n+q-j.val)) ⬝ᵥv))=
      -(∑ j : Fin (q+1),v (Fin.natAdd p j)*w (N+(n+q-j.val))) := by
    have hh:=plant_kernel_finite_filter p q truth v hker Y U w hplant (N+n)
    have hj (j : Fin (q+1)) : N+n+q-j.val=N+(n+q-j.val):=by have hh:=j.isLt;omega
    simpa only [hj] using hh
  simp_rw [he,neg_sq] at hb
  exact hb

theorem plant_kernel_basis_window_lower (p q a : ℕ) (ha : 0<a)
    (truth : Vec (p+(q+1))) (hB : impulseInputPolynomial p q truth≠0)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (hV : Function.Injective (fun x : Vec a=>V*ᵥx))
    (hker : ∀ x : Vec a,actualKernelNumerator p q truth (V*ᵥx)=0) :
    ∃ c : ℝ,0<c ∧ ∀ (Y U : ℤ → ℝ) (w : ℕ → ℝ)
      (hplant : ∀ n : ℕ,polynomialFilter (1-impulseOutputPolynomial p q truth) Y (n:ℤ)=
        polynomialFilter (impulseInputPolynomial p q truth) U (n:ℤ)+w n) (N t : ℕ) (L : ℝ),0≤L →
      (∀ z : Vec (q+1),L*‖WithLp.toLp 2 z‖^2≤
        ∑ n∈Finset.range t,(∑ j : Fin (q+1),z j*w (N+(n+q-j.val)))^2) →
      ∀ x : Vec a,c*L*‖WithLp.toLp 2 x‖^2≤
        ∑ n∈Finset.range (t+q),(physicalSignalRegressor p q Y U (N+n) ⬝ᵥ(V*ᵥx))^2 := by
  let Q:=GramCov.referenceGram (fun j : Fin (q+1)=>fun i : Fin a=>V (Fin.natAdd p j) i)
  have hQ : Q.PosDef:=kernel_input_gram_positive p q a truth hB V hV hker
  obtain ⟨κ,hκ,hκb⟩:=GramCov.AuxiliaryCovariance.positive_gram_uniform_lower ha Q hQ
  let K:=1+((q:ℝ)+1)*(∑ j : Fin (q+1),truth (Fin.natAdd p j)^2)
  have hK : 0<K:=by dsimp only [K];positivity
  refine ⟨κ/K,div_pos hκ hK,?_⟩
  intro Y U w hplant N t L hL hnoise x
  have hcoef : κ*‖WithLp.toLp 2 x‖^2≤‖WithLp.toLp 2 (fun j : Fin (q+1)=>(V*ᵥx) (Fin.natAdd p j))‖^2 := by
    have hh:=hκb x
    simpa only [Q,GramCov.reference_gram_quadratic,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,Matrix.mulVec] using hh
  have hn:=hnoise (fun j : Fin (q+1)=>(V*ᵥx) (Fin.natAdd p j))
  have hk : ∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥ(V*ᵥx)=0:=
    (actual_finite_kernel_iff_numerator_zero p q truth _).mpr (hker x)
  have he:=plant_kernel_window_filter_energy_upper p q truth (V*ᵥx) hk Y U w hplant N t
  have he0 : 0≤∑ n∈Finset.range (t+q),(physicalSignalRegressor p q Y U (N+n) ⬝ᵥ(V*ᵥx))^2:=Finset.sum_nonneg (fun n hn=>sq_nonneg _)
  have hkb : ((q:ℝ)+1)*(∑ j : Fin (q+1),truth (Fin.natAdd p j)^2)≤K:=by dsimp only [K];linarith
  have hleft:=mul_le_mul_of_nonneg_left hcoef hL
  have hh:=hleft.trans (hn.trans (he.trans (mul_le_mul_of_nonneg_right hkb he0)))
  have hd : κ/K*L*‖WithLp.toLp 2 x‖^2=(κ*L*‖WithLp.toLp 2 x‖^2)/K:=by ring
  rw [hd]
  apply (div_le_iff₀ hK).mpr
  nlinarith only [hh]

theorem plant_kernel_window_projection_lower (p q m : ℕ) (e : Fin m ≃ Fin (p+(q+1)))
    (truth : Vec (p+(q+1))) (hB : impulseInputPolynomial p q truth≠0)
    (Γ : Matrix (Fin (p+(q+1))) (Fin m) ℝ) (hΓ : Function.Injective (fun x : Vec m=>Γ*ᵥx)) :
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let G:=actualImpulseGram p q truth Γs (p+(q+1))
    let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
    let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    ∃ c : ℝ,0<c ∧ ∀ (Y U : ℤ → ℝ) (w : ℕ → ℝ)
      (hplant : ∀ n : ℕ,polynomialFilter (1-impulseOutputPolynomial p q truth) Y (n:ℤ)=
        polynomialFilter (impulseInputPolynomial p q truth) U (n:ℤ)+w n) (N t : ℕ) (L : ℝ),0≤L →
      (∀ z : Vec (q+1),L*‖WithLp.toLp 2 z‖^2≤
        ∑ n∈Finset.range t,(∑ j : Fin (q+1),z j*w (N+(n+q-j.val)))^2) →
      ∀ x : Vec m,P*ᵥx=0 → c*L*‖WithLp.toLp 2 x‖^2≤
        ∑ n∈Finset.range (t+q),((Γᵀ*ᵥphysicalSignalRegressor p q Y U (N+n)) ⬝ᵥx)^2 := by
  classical
  dsimp only
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let G:=actualImpulseGram p q truth Γs (p+(q+1))
  let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
  let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
  obtain ⟨a,V,hV,hVK,hVs⟩:=actual_kernel_basis_exists m P
  by_cases ha : 0<a
  · let T:=Γ*V
    have hT : Function.Injective (fun x : Vec a=>T*ᵥx):=by
      intro x y hxy
      apply hV
      apply hΓ
      simpa only [T,←Matrix.mulVec_mulVec] using hxy
    have hk (x : Vec a) : actualKernelNumerator p q truth (T*ᵥx)=0:=by
      have hh:=(actual_rectangular_projection_kernel p q m e truth Γ (V*ᵥx)).mp (hVK x)
      simpa only [T,Matrix.mulVec_mulVec] using hh
    obtain ⟨c,hc,hb⟩:=plant_kernel_basis_window_lower p q a ha truth hB T hT hk
    let C:=(1+‖GramCov.euclideanOperator V‖)^2
    have hC : 0<C:=by dsimp only [C];positivity
    refine ⟨c/C,div_pos hc hC,?_⟩
    intro Y U w hplant N t L hL hnoise x hx
    obtain ⟨y,hy⟩:=hVs x hx
    have hnorm:=finite_matrix_squared_norm_bound V y
    rw [hy] at hnorm
    change ‖WithLp.toLp 2 x‖^2≤C*‖WithLp.toLp 2 y‖^2 at hnorm
    have hh:=hb Y U w hplant N t L hL hnoise y
    have heq (n : ℕ) : physicalSignalRegressor p q Y U (N+n) ⬝ᵥ(T*ᵥy)=
        (Γᵀ*ᵥphysicalSignalRegressor p q Y U (N+n)) ⬝ᵥx:=by
      dsimp only [T]
      rw [←Matrix.mulVec_mulVec,hy,dotProduct_mulVec,Matrix.mulVec_transpose]
    simp_rw [heq] at hh
    have hl:=mul_le_mul_of_nonneg_left hnorm (mul_nonneg hc.le hL)
    have hd : c/C*L*‖WithLp.toLp 2 x‖^2=(c*L*‖WithLp.toLp 2 x‖^2)/C:=by ring
    rw [hd]
    apply (div_le_iff₀ hC).mpr
    have hmul:=mul_le_mul_of_nonneg_right hh hC.le
    nlinarith only [hl,hmul]
  · have ha0 : a=0:=by omega
    refine ⟨1,by norm_num,?_⟩
    intro Y U w hplant N t L hL hnoise x hx
    obtain ⟨y,hy⟩:=hVs x hx
    have hz : V*ᵥy=0:=by subst a;simp
    have hx0 : x=0:=hy.symm.trans hz
    rw [hx0,WithLp.toLp_zero,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero]
    exact Finset.sum_nonneg (fun n hn=>sq_nonneg _)
end Paper002.Moment.BurstWindow
