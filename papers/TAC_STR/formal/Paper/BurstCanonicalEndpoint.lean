import Paper.CanonicalNoise
import Paper.BurstStatePrefix
import Paper.CovarianceLower
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Real Matrix Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.CanonicalNoise

theorem companion_norm_geometric {q : ℕ} (b : Vec (q+1))
    (hmin : ∀z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0) :
    ∃C ρ : ℝ,0<C ∧ 0<ρ ∧ ρ<1 ∧ ∀(x : Vec (q+1)) (n : ℕ),
      ‖WithLp.toLp 2 ((companionMatrix b)^n*ᵥx)‖≤C*ρ^n*‖WithLp.toLp 2 x‖ := by
  obtain ⟨C,ρ,hC,hρ,hρ1,hdec⟩:=companion_geometric_decay b hmin
  refine ⟨C*((q+1:ℕ):ℝ),ρ,by positivity,hρ,hρ1,?_⟩
  intro x n
  have habs : coordinateAbs x≤((q+1:ℕ):ℝ)*‖WithLp.toLp 2 x‖:=by
    calc
      _≤∑_i : Fin (q+1),‖WithLp.toLp 2 x‖:=by
        apply Finset.sum_le_sum
        intro i hi
        exact PiLp.norm_apply_le (WithLp.toLp 2 x) i
      _=_:=by simp
  have hm:=mul_le_mul_of_nonneg_left habs (mul_nonneg hC.le (pow_nonneg hρ.le n))
  exact (hdec x n).trans (by nlinarith only [hm])

theorem conjugate_norm_geometric {m : ℕ} (F U : RLS.Mat m) (hU : IsUnit U)
    (C ρ : ℝ) (hC : 0<C) (hρ : 0<ρ) (hρ1 : ρ<1)
    (hdec : ∀(x : RLS.Vec m) (n : ℕ),‖WithLp.toLp 2 ((F^n)*ᵥx)‖≤C*ρ^n*‖WithLp.toLp 2 x‖) :
    ∃K : ℝ,0<K ∧ ∀(x : RLS.Vec m) (n : ℕ),
      ‖WithLp.toLp 2 ((conjugateState U F)^n*ᵥx)‖≤K*ρ^n*‖WithLp.toLp 2 x‖ := by
  let A:=‖euclideanOperator U‖
  let B:=‖euclideanOperator U⁻¹‖
  let K:=1+A*C*B
  have hA : 0≤A:=norm_nonneg _
  have hB : 0≤B:=norm_nonneg _
  have hK : 0<K:=by dsimp [K];positivity
  refine ⟨K,hK,?_⟩
  intro x n
  have hi : U*ᵥ(U⁻¹*ᵥx)=x:=by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp hU),Matrix.one_mulVec]
  have he:=conjugate_power U F hU (U⁻¹*ᵥx) n
  rw [hi] at he
  rw [he]
  have hUop:=(euclideanOperator U).le_opNorm (WithLp.toLp 2 ((F^n)*ᵥ(U⁻¹*ᵥx)))
  rw [euclidean_operator_apply] at hUop
  have hIop:=(euclideanOperator U⁻¹).le_opNorm (WithLp.toLp 2 x)
  rw [euclidean_operator_apply] at hIop
  have hd:=hdec (U⁻¹*ᵥx) n
  have hs:=mul_le_mul_of_nonneg_left hd hA
  have ht:=mul_le_mul_of_nonneg_left hIop (mul_nonneg (mul_nonneg hA hC.le) (pow_nonneg hρ.le n))
  have hk : A*C*B≤K:=by dsimp [K];linarith
  have hm:=mul_le_mul_of_nonneg_right hk (mul_nonneg (pow_nonneg hρ.le n) (norm_nonneg (WithLp.toLp 2 x)))
  nlinarith only [hUop,hs,ht,hm]

-- latex/main.tex:325-329,1034-1055. The canonical z at N is retained as the actual initial state of the same noise recursion.
theorem actual_canonical_noise_endpoint {q : ℕ} (b : Vec (q+1))
    (hmin : ∀z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0)
    (U : RLS.Mat (q+1)) (hU : IsUnit U) :
    let F:=conjugateState U (companionMatrix b)
    let c:=U*ᵥinputImpulse b
    ∃C ρ : ℝ,0<C ∧ 0<ρ ∧ ρ<1 ∧ ∀(w : ℕ → ℝ) (N T : ℕ) (L : ℝ),0≤L →
      (∀j<T,|w (N+j)|≤L) →
      ‖WithLp.toLp 2 (linearNoiseRun F c (fun j (_ : Unit)=>w j) (N+T) ())‖≤
        C*ρ^T*‖WithLp.toLp 2 (linearNoiseRun F c (fun j (_ : Unit)=>w j) N ())‖+C*L := by
  dsimp only
  let F:=conjugateState U (companionMatrix b)
  let c:=U*ᵥinputImpulse b
  obtain ⟨C₀,ρ,hC₀,hρ,hρ1,hdec⟩:=companion_norm_geometric b hmin
  obtain ⟨Ch,hCh,hhom⟩:=conjugate_norm_geometric (companionMatrix b) U hU C₀ ρ hC₀ hρ hρ1 hdec
  have hsumm : ∀i,Summable (fun j : ℕ=>|((F^j)*ᵥc) i|):=by
    intro i
    have hh:=transformed_impulse_summable (fun j : ℕ=>(companionMatrix b)^j*ᵥinputImpulse b)
      (companion_impulse_summable b hmin) U i
    simpa only [F,c,conjugate_power U (companionMatrix b) hU] using hh
  obtain ⟨Cz,hCz,hzero⟩:=GramCov.linear_noise_prefix_bound F c hsumm
  let C:=1+Ch+Real.sqrt Cz
  have hC : 0<C:=by dsimp [C];positivity
  have hChC : Ch≤C:=by dsimp [C];linarith [Real.sqrt_nonneg Cz]
  have hCzC : Real.sqrt Cz≤C:=by dsimp [C];linarith
  refine ⟨C,ρ,hC,hρ,hρ1,?_⟩
  intro w N T L hL hw
  have hz:=hzero (fun j=>w (N+j)) T (L^2) (sq_nonneg _)
    (fun j hj=>by have hh:=hw j hj;nlinarith only [hh,sq_abs (w (N+j)),abs_nonneg (w (N+j)),hL])
  have hznorm : ‖WithLp.toLp 2 (linearNoiseRun F c (fun j (_ : Unit)=>w (N+j)) T ())‖≤Real.sqrt Cz*L:=by
    have hs:=Real.sq_sqrt hCz.le
    have hp : 0≤Real.sqrt Cz*L:=mul_nonneg (Real.sqrt_nonneg Cz) hL
    nlinarith only [hz,hs,hp,norm_nonneg (WithLp.toLp 2 (linearNoiseRun F c (fun j (_ : Unit)=>w (N+j)) T ()))]
  rw [AuxiliaryCovariance.linear_noise_after_history]
  have ha:=norm_add_le (WithLp.toLp 2 ((F^T)*ᵥlinearNoiseRun F c (fun j (_ : Unit)=>w j) N ()))
    (WithLp.toLp 2 (linearNoiseRun F c (fun j (_ : Unit)=>w (N+j)) T ()))
  have hh:=hhom (linearNoiseRun F c (fun j (_ : Unit)=>w j) N ()) T
  change ‖WithLp.toLp 2 ((F^T)*ᵥlinearNoiseRun F c (fun j (_ : Unit)=>w j) N ())‖≤
    Ch*ρ^T*‖WithLp.toLp 2 (linearNoiseRun F c (fun j (_ : Unit)=>w j) N ())‖ at hh
  have hi:=mul_le_mul_of_nonneg_right hChC
    (mul_nonneg (pow_nonneg hρ.le T) (norm_nonneg (WithLp.toLp 2 (linearNoiseRun F c (fun j (_ : Unit)=>w j) N ()))))
  have hl:=mul_le_mul_of_nonneg_right hCzC hL
  change ‖WithLp.toLp 2 ((F^T)*ᵥlinearNoiseRun F c (fun j (_ : Unit)=>w j) N ())+
    WithLp.toLp 2 (linearNoiseRun F c (fun j (_ : Unit)=>w (N+j)) T ())‖≤
    C*ρ^T*‖WithLp.toLp 2 (linearNoiseRun F c (fun j (_ : Unit)=>w j) N ())‖+C*L
  nlinarith only [ha,hh,hznorm,hi,hl]

end GramCov.CanonicalNoise
