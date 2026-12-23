import Paper.BurstKernelBasis
import Paper.EuclideanOperator
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

theorem finite_matrix_squared_norm_bound {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ) (x : Vec m) :
    ‖WithLp.toLp 2 (B*ᵥx)‖^2≤(1+‖GramCov.euclideanOperator B‖)^2*‖WithLp.toLp 2 x‖^2 := by
  have hb := (GramCov.euclideanOperator B).le_opNorm (WithLp.toLp 2 x)
  rw [GramCov.euclidean_operator_apply] at hb
  have hn : ‖WithLp.toLp 2 (B*ᵥx)‖≤(1+‖GramCov.euclideanOperator B‖)*‖WithLp.toLp 2 x‖ := by
    nlinarith only [hb,norm_nonneg (WithLp.toLp 2 x)]
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  simpa only [mul_pow] using hs

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- Source: latex/main.tex:278-291 and988. Instantiate the actual ker H basis,
-- including the empty kernel; no user-supplied kernel basis remains.
theorem source_kernel_projection_information (p q : ℕ) (truth : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (Γ : Mat (p+(q+1))) (hΓ : Function.Injective (fun x : Vec (p+(q+1)) => Γ*ᵥx))
    (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ]fun _ => 0)
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K) :
    let P := rangeProjection (actualImpulseGram p q truth Γ (p+(q+1)))
      (actual_impulse_gram_positive p q truth Γ (p+(q+1)))
    ∀ᵐ ω ∂μ,∃ a : ℝ,0<a ∧ ∀ᶠ N in (atTop : Filter ℕ),
      ∀ (s₀ : ClosedState p q) (r : ℕ → ℝ) (v : Vec (p+(q+1))),P*ᵥv=0 →
      a*((N:ℕ):ℝ)*‖WithLp.toLp 2 v‖^2≤
        ∑ n∈Finset.range N,((Γᵀ*ᵥclosedTrajectory p q truth s₀ r (fun j => w j ω) n) ⬝ᵥv)^2 := by
  classical
  dsimp only
  let P := rangeProjection (actualImpulseGram p q truth Γ (p+(q+1)))
    (actual_impulse_gram_positive p q truth Γ (p+(q+1)))
  let K : Submodule ℝ (Vec (p+(q+1))) := LinearMap.ker (Matrix.toLin' P)
  obtain ⟨m,B,hBi,hBm,hBs⟩ := finite_submodule_basis_matrix (p+(q+1)) K
  by_cases hm : 0<m
  · let V := Γ*B
    have hVi : Function.Injective (fun x : Vec m => V*ᵥx) := by
      intro x y hxy
      apply hBi
      apply hΓ
      simpa only [V,←Matrix.mulVec_mulVec] using hxy
    have hk (x : Vec m) : actualKernelNumerator p q truth (V*ᵥx)=0 := by
      have hpx : P*ᵥ(B*ᵥx)=0 := hBm x
      have hh := (actual_projection_kernel_iff_numerator_zero p q truth Γ (B*ᵥx)).mp hpx
      simpa only [V,Matrix.mulVec_mulVec] using hh
    have hker (i : Fin m) (j : ℕ) (hj : j<p+(q+1)) :
        actualInputImpulse p q truth j ⬝ᵥ(fun k => V k i)=0 := by
      have he : V*ᵥ(Pi.single i (1:ℝ))=(fun k => V k i) := by
        rw [Matrix.mulVec_single_one]
        rfl
      have hh := hk (Pi.single i (1:ℝ))
      rw [he] at hh
      exact (actual_finite_kernel_iff_numerator_zero p q truth (fun k => V k i)).mpr hh j hj
    have hsource := source_actual_kernel_linear_information p q m hm truth hmin V hVi hker
      F w σ ν hσ hν hw hvar hmean hhigh
    let C := (1+‖GramCov.euclideanOperator B‖)^2
    have hC : 0<C := by dsimp [C];positivity
    filter_upwards [hsource] with ω hω
    obtain ⟨c,hc,hce⟩ := hω
    refine ⟨c/C,div_pos hc hC,?_⟩
    filter_upwards [hce] with N hN
    intro s₀ r v hv
    have hvK : v∈K := hv
    obtain ⟨x,hx⟩ := hBs v hvK
    have hnorm := finite_matrix_squared_norm_bound B x
    rw [hx] at hnorm
    change ‖WithLp.toLp 2 v‖^2≤C*‖WithLp.toLp 2 x‖^2 at hnorm
    have hmul := mul_le_mul_of_nonneg_left hnorm (mul_nonneg hc.le (Nat.cast_nonneg N))
    have hbound := hN s₀ r x
    have heq (n : ℕ) : closedTrajectory p q truth s₀ r (fun j => w j ω) n ⬝ᵥ(V*ᵥx)=
        (Γᵀ*ᵥclosedTrajectory p q truth s₀ r (fun j => w j ω) n) ⬝ᵥv := by
      dsimp only [V]
      rw [←Matrix.mulVec_mulVec,hx,transpose_mulVec_dot]
    simp_rw [heq] at hbound
    have hleft : c/C*((N:ℕ):ℝ)*‖WithLp.toLp 2 v‖^2≤c*((N:ℕ):ℝ)*‖WithLp.toLp 2 x‖^2 := by
      have he : c/C*((N:ℕ):ℝ)*‖WithLp.toLp 2 v‖^2=
          (c*((N:ℕ):ℝ)*‖WithLp.toLp 2 v‖^2)/C := by ring
      rw [he]
      exact (div_le_iff₀ hC).mpr (by nlinarith only [hmul])
    exact hleft.trans hbound
  · have hm0 : m=0 := by omega
    refine ae_of_all μ (fun ω => ⟨1,by norm_num,?_⟩)
    exact Filter.Eventually.of_forall (fun N s₀ r v hv => by
      have hvK : v∈K := hv
      obtain ⟨x,hx⟩ := hBs v hvK
      have hz : B*ᵥx=0 := by
        subst m
        simp
      have hv0 : v=0 := hx.symm.trans hz
      rw [hv0,WithLp.toLp_zero,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero]
      exact Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem source_kernel_actual_information (p q : ℕ) (truth : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (Γ : Mat (p+(q+1))) (hΓ : Function.Injective (fun x : Vec (p+(q+1)) => Γ*ᵥx))
    (s₀ : Ω → ClosedState p q) (r : ℕ → Ω → ℝ)
    (hS : ∀ ω,(s₀ ω).1.2.PosDef)
    (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ]fun _ => 0)
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K) :
    let P := rangeProjection (actualImpulseGram p q truth Γ (p+(q+1)))
      (actual_impulse_gram_positive p q truth Γ (p+(q+1)))
    ∀ᵐ ω ∂μ,∃ a : ℝ,0<a ∧ ∀ᶠ N in (atTop : Filter ℕ),
      ∀ v : Vec (p+(q+1)),P*ᵥv=0 →
      a*((N:ℕ):ℝ)*‖WithLp.toLp 2 v‖^2≤
        v ⬝ᵥ((Γᵀ*(closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) N).1.2*Γ)*ᵥv) := by
  dsimp only
  filter_upwards [source_kernel_projection_information p q truth hmin Γ hΓ F w σ ν hσ hν hw hvar hmean hhigh] with ω hω
  obtain ⟨a,ha,hbound⟩ := hω
  refine ⟨a,ha,?_⟩
  filter_upwards [hbound] with N hN
  intro v hv
  have he := hN (s₀ ω) (fun j => r j ω) v hv
  have hp : 0≤(Γ*ᵥv) ⬝ᵥ((s₀ ω).1.2*ᵥ(Γ*ᵥv)) := by
    simpa only [star_trivial] using (hS ω).posSemidef.2 (Γ*ᵥv)
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,dotProduct_mulVec,Matrix.vecMul_transpose,
    closed_information,information_quadratic]
  simp_rw [transpose_mulVec_dot] at he
  linarith only [he,hp]

end Paper002.Moment.BurstWindow
