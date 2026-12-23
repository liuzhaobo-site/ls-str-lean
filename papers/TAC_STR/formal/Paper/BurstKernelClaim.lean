import Paper.BurstKernelProjectionEnergy
import Paper.BurstFirSpectrum
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

theorem actual_kernel_basis_rational_noise_covariance (p q m : ℕ) (truth : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (V : Matrix (Fin (p+(q+1))) (Fin m) ℝ) (hV : Function.Injective (fun x : Vec m => V*ᵥx))
    (hker : ∀ i : Fin m,∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥ(fun k => V k i)=0) :
    ∃ g : ℕ → Vec m,g 0=0 ∧
      (∀ i : Fin m,(impulseInputPolynomial p q truth : PowerSeries ℝ)*PowerSeries.mk (fun n=>g n i)=
        -(impulseInputPolynomial p q (fun j=>V j i) : PowerSeries ℝ)) ∧
      (∀ i : Fin m,Summable (fun n : ℕ => |g n i|)) ∧
      (∀ i : Fin m,∃ a C : ℝ,0<a ∧ a<1 ∧ 0<C ∧ ∀ n : ℕ,|g n i|≤C*a^n) ∧
      (GramCov.referenceGram (fun j : Fin (q+1) => g j.val)).PosDef ∧
      ∀ i : Fin m,∀ (s₀ : ClosedState p q) (r w : ℕ → ℝ),
        ∃ h : ℕ → ℝ,∃ a C : ℝ,0<a ∧ a<1 ∧ 0≤C ∧
          (∀ n : ℕ,|h n|≤C*a^n) ∧
          ∀ n : ℕ,closedTrajectory p q truth s₀ r w n ⬝ᵥ(fun k => V k i)=
            (∑ j∈Finset.range (n+1),g j i*w (n-j))+h n := by
  classical
  have hex (i : Fin m) := actual_kernel_noise_representation p q truth (fun k => V k i) hmin (hker i)
  choose G hG0 hGs hGa hGB hGr using hex
  let g : ℕ → Vec m := fun n i => G i n
  have hsum (x : Vec m) : (impulseInputPolynomial p q truth : PowerSeries ℝ)*
      PowerSeries.mk (fun n => g n ⬝ᵥx)=-(impulseInputPolynomial p q (V*ᵥx) : PowerSeries ℝ) := by
    rw [scalar_series_dot,Finset.mul_sum,input_polynomial_matrix_apply]
    change (∑ i : Fin m,(impulseInputPolynomial p q truth : PowerSeries ℝ)*
      (PowerSeries.C (x i)*PowerSeries.mk (fun n => g n i)))=
      -Polynomial.coeToPowerSeries.ringHom (∑ i : Fin m,Polynomial.C (x i)*impulseInputPolynomial p q (fun k => V k i))
    rw [map_sum]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_mul,Polynomial.coe_C]
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    change (impulseInputPolynomial p q truth : PowerSeries ℝ)*(PowerSeries.C (x i)*PowerSeries.mk (G i))=
      -(PowerSeries.C (x i)*(impulseInputPolynomial p q (fun k => V k i) : PowerSeries ℝ))
    calc
      _=PowerSeries.C (x i)*((impulseInputPolynomial p q truth : PowerSeries ℝ)*PowerSeries.mk (G i)) := by ring
      _=_ := by rw [hGB i,mul_neg]
  have hk (x : Vec m) : actualKernelNumerator p q truth (V*ᵥx)=0 := by
    apply (actual_finite_kernel_iff_numerator_zero p q truth (V*ᵥx)).mp
    intro j hj
    change (∑ k,actualInputImpulse p q truth j k*(∑ i,V k i*x i))=0
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    calc
      (∑ k,actualInputImpulse p q truth j k*(V k i*x i))=
          (actualInputImpulse p q truth j ⬝ᵥ(fun k => V k i))*x i := by
        simp only [dotProduct,Finset.sum_mul,mul_assoc]
      _=0 := by rw [hker i j hj,zero_mul]
  refine ⟨g,?_,(fun i=>hGB i),hGs,hGa,finite_kernel_noise_gram_positive p q m truth
    (minimum_phase_input_nonzero p q truth hmin) V hV hk g hsum,hGr⟩
  ext i
  exact hG0 i


theorem infinite_kernel_covariance_lower {a : ℕ} (g : ℕ → Vec a)
    (hg : ∀ i,Summable (fun n : ℕ=>|g n i|)) (D : ℕ)
    (hfinite : (GramCov.referenceGram (fun j : Fin D=>g j.val)).PosDef)
    (v : ℝ) (hv : 0<v) :
    (v • GramCov.CanonicalNoise.impulseCovariance g).PosDef ∧
    (v • GramCov.CanonicalNoise.impulseCovariance g-v • GramCov.referenceGram (fun j : Fin D=>g j.val)).PosSemidef := by
  have hs : (GramCov.CanonicalNoise.impulseCovariance g).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [Matrix.conjTranspose_apply,star_trivial,GramCov.CanonicalNoise.impulseCovariance]
    apply tsum_congr
    intro n
    ring
  have hvs : (v • GramCov.CanonicalNoise.impulseCovariance g).IsHermitian := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_smul,star_trivial] using
      congrArg (fun A=>v • A) hs
  have hlow (x : Vec a) : x ⬝ᵥ(GramCov.referenceGram (fun j : Fin D=>g j.val)*ᵥx)≤
      x ⬝ᵥ(GramCov.CanonicalNoise.impulseCovariance g*ᵥx) := by
    rw [GramCov.reference_gram_quadratic,GramCov.CanonicalNoise.impulse_covariance_quadratic g hg x]
    have hh:=(GramCov.CanonicalNoise.impulse_projection_square_summable g hg x).sum_le_tsum
      (Finset.range D) (fun n hn=>sq_nonneg (x ⬝ᵥg n))
    rw [←Fin.sum_univ_eq_sum_range] at hh
    simpa only [dotProduct_comm] using hh
  constructor
  · constructor
    · exact hvs
    · intro x hx
      have hh:=mul_pos hv (by simpa only [star_trivial] using hfinite.2 x hx)
      have hm:=mul_le_mul_of_nonneg_left (hlow x) hv.le
      simpa only [star_trivial,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul] using hh.trans_le hm
  · constructor
    · exact hvs.sub (hfinite.smul hv).isHermitian
    · intro x
      have hh:=mul_le_mul_of_nonneg_left (hlow x) hv.le
      simpa only [star_trivial,Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,
        sub_nonneg] using hh

theorem one_input_kernel_zero (p : ℕ) (truth v : Vec (p+(0+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p 0 truth)≠0)
    (hker : ∀ j<p+(0+1),actualInputImpulse p 0 truth j ⬝ᵥv=0) : v=0 := by
  have hz:=kernel_input_zero_constant p 0 truth v hker
  have hi : impulseInputPolynomial p 0 v=0 := by
    rw [input_polynomial_ofFn]
    have he : (fun j : Fin (0+1)=>v (Fin.natAdd p j))=0:=by
      ext j
      have hj : j=0:=Fin.ext (by have hh:=j.isLt;omega)
      rw [hj]
      simpa only [input_polynomial_ofFn,Polynomial.ofFn_coeff_eq_val_of_lt
        (fun j : Fin (0+1)=>v (Fin.natAdd p j)) (show 0<0+1 by omega)] using hz
    rw [he,map_zero]
  exact kernel_input_zero_implies_zero p 0 truth v (minimum_phase_input_nonzero p 0 truth hmin)
    ((actual_finite_kernel_iff_numerator_zero p 0 truth v).mp hker) hi

theorem actual_kernel_basis_exists (m : ℕ) (P : Mat m) :
    ∃ a : ℕ,∃ V : Matrix (Fin m) (Fin a) ℝ,
      Function.Injective (fun x : Vec a=>V*ᵥx) ∧
      (∀ x : Vec a,P*ᵥ(V*ᵥx)=0) ∧
      ∀ v : Vec m,P*ᵥv=0 → ∃ x : Vec a,V*ᵥx=v := by
  let K:=LinearMap.ker (Matrix.toLin' P)
  obtain ⟨a,V,hV,hin,hspan⟩:=finite_submodule_basis_matrix m K
  refine ⟨a,V,hV,?_,?_⟩
  · intro x
    exact hin x
  · intro v hv
    exact hspan v hv

theorem zero_initial_finite_kernel_gram {a : ℕ} (g : ℕ → Vec a) (hg : g 0=0) (q : ℕ) :
    GramCov.referenceGram (fun j : Fin (q+1)=>g j.val)=
      ∑ j∈Finset.range q,Matrix.vecMulVec (g (j+1)) (g (j+1)) := by
  ext i j
  simp only [GramCov.referenceGram,Matrix.sum_apply,Matrix.vecMulVec_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ=>g k i*g k j) (q+1),Finset.sum_range_succ']
  simp only [hg,Pi.zero_apply,mul_zero,add_zero]

-- Complete source claim latex/main.tex278-296: actual projector, actual kernel noise response/covariance and retained homogeneous state.
theorem actual_kernel_filter_and_homogeneous (p q m : ℕ) (e : Fin m ≃ Fin (p+(q+1)))
    (truth : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (Γ : Matrix (Fin (p+(q+1))) (Fin m) ℝ) (hΓ : Function.Injective (fun x : Vec m=>Γ*ᵥx))
    (v : ℝ) (hv : 0<v) :
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let G:=actualImpulseGram p q truth Γs (p+(q+1))
    let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
    let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    let VK:=Γ*(1-P)
    (Pᵀ=P ∧ P*P=P) ∧
    (∀ x : Vec m,P*ᵥx=0 ↔ actualKernelNumerator p q truth (Γ*ᵥx)=0) ∧
    (∃ a : ℕ,∃ V : Matrix (Fin m) (Fin a) ℝ,Function.Injective (fun x : Vec a=>V*ᵥx) ∧
      (∀ x : Vec a,P*ᵥ(V*ᵥx)=0) ∧ ∀ z : Vec m,P*ᵥz=0 → ∃ x : Vec a,V*ᵥx=z) ∧
    (∀ (a : ℕ) (V : Matrix (Fin m) (Fin a) ℝ),Function.Injective (fun x : Vec a=>V*ᵥx) →
      (∀ i : Fin a,P*ᵥ(fun j=>V j i)=0) →
      ∃ g : ℕ → Vec a,g 0=0 ∧
        (∀ i : Fin a,(impulseInputPolynomial p q truth : PowerSeries ℝ)*PowerSeries.mk (fun n=>g n i)=
          -(impulseInputPolynomial p q (fun j=>(Γ*V) j i) : PowerSeries ℝ)) ∧ (∀ i,Summable (fun n : ℕ=>|g n i|)) ∧
        (∀ i,∃ ρ C : ℝ,0<ρ ∧ ρ<1 ∧ 0<C ∧ ∀ n : ℕ,|g n i|≤C*ρ^n) ∧
        (v • GramCov.referenceGram (fun j : Fin (q+1)=>g j.val)).PosDef ∧
        (v • GramCov.CanonicalNoise.impulseCovariance g).PosDef ∧
        (v • GramCov.CanonicalNoise.impulseCovariance g-v • GramCov.referenceGram (fun j : Fin (q+1)=>g j.val)).PosSemidef ∧
        ∀ i : Fin a,∀ (s₀ : ClosedState p q) (r w : ℕ → ℝ),
          ∃ h : ℕ → ℝ,∃ ρ C : ℝ,0<ρ ∧ ρ<1 ∧ 0≤C ∧ (∀ n : ℕ,|h n|≤C*ρ^n) ∧
          ∀ n : ℕ,closedTrajectory p q truth s₀ r w n ⬝ᵥ(fun j=>(Γ*V) j i)=
            (∑ j∈Finset.range (n+1),g j i*w (n-j))+h n) ∧
    (q=0 → P=1) ∧
    (∃ C : ℝ,0<C ∧ ∀ (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ),q≤N →
      (∀ n : ℕ,w (N+n)=0) →
      Summable (fun n : ℕ=>‖WithLp.toLp 2 ((1-P)*ᵥ(Γᵀ*ᵥclosedTrajectory p q truth s₀ r w (N+n)))‖^2) ∧
      (∑' n : ℕ,‖WithLp.toLp 2 ((1-P)*ᵥ(Γᵀ*ᵥclosedTrajectory p q truth s₀ r w (N+n)))‖^2)≤
        C*‖WithLp.toLp 2 (actualKernelBoundaryState p q m truth VK s₀ r w N)‖^2) := by
  dsimp only
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let G:=actualImpulseGram p q truth Γs (p+(q+1))
  let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
  let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
  have hp:=pulled_projection_properties e (rangeProjection G hG)
    (range_projection_symmetric G hG) (range_projection_idempotent G hG)
  refine ⟨hp,fun x=>actual_rectangular_projection_kernel p q m e truth Γ x,
    actual_kernel_basis_exists m P,?_,?_,
    actual_projected_kernel_homogeneous_energy p q m e truth hmin Γ⟩
  · intro a V hV hVP
    let T:=Γ*V
    have hT : Function.Injective (fun x : Vec a=>T*ᵥx) := by
      intro x y hxy
      apply hV
      apply hΓ
      simpa only [T,←Matrix.mulVec_mulVec] using hxy
    have hc (i : Fin a) : ∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥ(fun b=>T b i)=0 := by
      have hn:actualKernelNumerator p q truth (Γ*ᵥ(fun b=>V b i))=0:=
        (actual_rectangular_projection_kernel p q m e truth Γ _).mp (hVP i)
      have he:Γ*ᵥ(fun b=>V b i)=(fun b=>T b i):=by
        rw [show (fun b=>V b i)=V*ᵥPi.single i (1:ℝ) by rw [Matrix.mulVec_single_one];rfl,
          Matrix.mulVec_mulVec,Matrix.mulVec_single_one]
        rfl
      rw [he] at hn
      exact (actual_finite_kernel_iff_numerator_zero p q truth _).mpr hn
    obtain ⟨g,hg0,hseries,hgs,hgeom,hfinite,hresp⟩:=actual_kernel_basis_rational_noise_covariance p q a truth hmin T hT hc
    have hcov:=infinite_kernel_covariance_lower g hgs (q+1) hfinite v hv
    exact ⟨g,hg0,hseries,hgs,hgeom,hfinite.smul hv,hcov.1,hcov.2,hresp⟩
  · intro hq
    subst q
    have hk (x : Vec m) (hx : P*ᵥx=0) : x=0 := by
      have hn:=((actual_rectangular_projection_kernel p 0 m e truth Γ x).mp hx)
      have hh:=one_input_kernel_zero p truth (Γ*ᵥx) hmin
        ((actual_finite_kernel_iff_numerator_zero p 0 truth _).mpr hn)
      exact hΓ (by simpa only [Matrix.mulVec_zero] using hh)
    have hid (x : Vec m) : P*ᵥx=x := by
      have hz:P*ᵥ(x-P*ᵥx)=0:=by rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,hp.2,sub_self]
      exact (sub_eq_zero.mp (hk _ hz)).symm
    ext i j
    have hh:=congrFun (hid (Pi.single j (1:ℝ))) i
    simpa only [Matrix.mulVec_single_one,Matrix.col_apply,Pi.single_apply,Matrix.one_apply] using hh

end Paper002.Moment.BurstWindow
