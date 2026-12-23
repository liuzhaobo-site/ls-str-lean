import Paper.BurstKernelFullProjection
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak GramCov.RecordMeasure

-- latex/main.tex:278-296, including the all-N homogeneous conclusion of equation4.5.
theorem actual_kernel_filter_and_full_homogeneous (p q m : ℕ) (e : Fin m ≃ Fin (p+(q+1)))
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
    (∃ C : ℝ,0<C ∧ ∀ (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ),
      (∀ n : ℕ,w (N+n)=0) →
      Summable (fun n : ℕ=>‖WithLp.toLp 2 ((1-P)*ᵥ(Γᵀ*ᵥclosedTrajectory p q truth s₀ r w (N+n)))‖^2) ∧
      (∑' n : ℕ,‖WithLp.toLp 2 ((1-P)*ᵥ(Γᵀ*ᵥclosedTrajectory p q truth s₀ r w (N+n)))‖^2)≤
        C*‖WithLp.toLp 2 (actualFullKernelState p q m truth VK s₀ r w N)‖^2) := by
  dsimp only
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let G:=actualImpulseGram p q truth Γs (p+(q+1))
  let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
  let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
  have hp:=pulled_projection_properties e (rangeProjection G hG)
    (range_projection_symmetric G hG) (range_projection_idempotent G hG)
  refine ⟨hp,fun x=>actual_rectangular_projection_kernel p q m e truth Γ x,
    actual_kernel_basis_exists m P,?_,?_,
    actual_full_projected_kernel_homogeneous_energy p q m e truth hmin Γ⟩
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
