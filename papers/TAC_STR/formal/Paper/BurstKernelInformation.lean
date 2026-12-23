import Paper.BurstFiniteEnergy
import LegacyPaper002.GenuineNoise
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak

theorem finite_input_noise_pairing (p q m : ℕ) (V : Matrix (Fin (p+(q+1))) (Fin m) ℝ)
    (W : Fin (q+1) → ℝ) (x : Vec m) :
    (((fun i : Fin m => fun j : Fin (q+1) => V (Fin.natAdd p j) i) : Matrix (Fin m) (Fin (q+1)) ℝ)*ᵥW) ⬝ᵥx=
      ∑ j : Fin (q+1),(V*ᵥx) (Fin.natAdd p j)*W j := by
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem actual_kernel_information_from_noise_covariance (p q m : ℕ) (hm : 0<m)
    (truth : Vec (p+(q+1))) (hB : impulseInputPolynomial p q truth≠0)
    (V : Matrix (Fin (p+(q+1))) (Fin m) ℝ) (hV : Function.Injective (fun x : Vec m => V*ᵥx))
    (hker : ∀ x : Vec m,actualKernelNumerator p q truth (V*ᵥx)=0)
    (w : ℕ → ℝ) (v : ℝ) (hv : 0<v)
    (hcov : ∀ i j : ℕ,Tendsto (fun N =>
      (∑ n∈Finset.range N,w (n+i)*w (n+j))/N) atTop (𝓝 (if i=j then v else 0))) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ N in (atTop : Filter ℕ),∀ (s₀ : ClosedState p q) (r : ℕ → ℝ) (x : Vec m),
      c*((N:ℕ):ℝ)*‖WithLp.toLp 2 x‖^2≤
        ∑ n∈Finset.range (N+q),(closedTrajectory p q truth s₀ r w n ⬝ᵥ(V*ᵥx))^2 := by
  let C : Matrix (Fin m) (Fin (q+1)) ℝ := fun i j => V (Fin.natAdd p j) i
  have hCC : (C*Cᵀ).PosDef := by
    have he : C*Cᵀ=GramCov.referenceGram (fun j : Fin (q+1) => fun i : Fin m => V (Fin.natAdd p j) i) := by
      ext i j
      simp only [C,Matrix.mul_apply,Matrix.transpose_apply,GramCov.referenceGram,Matrix.sum_apply,Matrix.vecMulVec_apply]
    rw [he]
    exact kernel_input_gram_positive p q m truth hB V hV hker
  let τ : Fin (q+1) → ℕ := fun j => q-j.val
  have hτ : Function.Injective τ := by
    intro i j hij
    apply Fin.ext
    dsimp only [τ] at hij
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hlim := finite_indexed_filtered_noise_gram_limit τ hτ C w v hcov
  obtain ⟨c,hc,hbound⟩ := eventual_uniform_quadratic_lower hm
    (fun N : ℕ => ((N:ℕ):ℝ)⁻¹ • GramCov.referenceGram (fun n : Fin N => C*ᵥ(fun i : Fin (q+1) => w (n.val+τ i))))
    (v • (C*Cᵀ)) (hCC.smul hv) hlim
  let K := 1+((q:ℝ)+1)*(∑ j : Fin (q+1),truth (Fin.natAdd p j)^2)
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨c/K,div_pos hc hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 1] with N hN hN1
  intro s₀ r x
  have hNN : ((N:ℕ):ℝ)≠0 := by exact_mod_cast (by omega : N≠0)
  have hq := hN x
  rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,GramCov.reference_gram_quadratic] at hq
  have hs := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg N)
  have hsum : c*((N:ℕ):ℝ)*‖WithLp.toLp 2 x‖^2≤
      ∑ n∈Finset.range N,(∑ j : Fin (q+1),(V*ᵥx) (Fin.natAdd p j)*w (n+q-j.val))^2 := by
    have he : ((N:ℕ):ℝ)*(((N:ℕ):ℝ)⁻¹*∑ n : Fin N,(C*ᵥ(fun i : Fin (q+1) => w (n.val+τ i)) ⬝ᵥx)^2)=
        ∑ n : Fin N,(C*ᵥ(fun i : Fin (q+1) => w (n.val+τ i)) ⬝ᵥx)^2 := by
      rw [←mul_assoc,mul_inv_cancel₀ hNN,one_mul]
    rw [he] at hs
    have hr (n : ℕ) : (fun i : Fin (q+1) => w (n+τ i))=(fun i : Fin (q+1) => w (n+q-i.val)) := by
      funext i
      have hi := i.isLt
      dsimp [τ]
      congr 1
      omega
    simp_rw [hr] at hs
    simp_rw [C,finite_input_noise_pairing] at hs
    rw [Fin.sum_univ_eq_sum_range (fun n => (∑ j : Fin (q+1),(V*ᵥx) (Fin.natAdd p j)*w (n+q-j.val))^2) N] at hs
    nlinarith only [hs]
  have hk : ∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥ(V*ᵥx)=0 :=
    (actual_finite_kernel_iff_numerator_zero p q truth (V*ᵥx)).mpr (hker x)
  have he := actual_kernel_filter_energy_upper p q truth (V*ᵥx) hk s₀ r w N
  have henergy : 0≤∑ n∈Finset.range (N+q),(closedTrajectory p q truth s₀ r w n ⬝ᵥ(V*ᵥx))^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hKbound : ((q:ℝ)+1)*(∑ j : Fin (q+1),truth (Fin.natAdd p j)^2)≤K := by dsimp [K];linarith
  have hall := hsum.trans (he.trans (mul_le_mul_of_nonneg_right hKbound henergy))
  have hd : c/K*((N:ℕ):ℝ)*‖WithLp.toLp 2 x‖^2=(c*((N:ℕ):ℝ)*‖WithLp.toLp 2 x‖^2)/K := by ring
  rw [hd]
  exact (div_le_iff₀ hK).mpr (by simpa only [mul_comm] using hall)

theorem actual_kernel_linear_information (p q m : ℕ) (hm : 0<m)
    (truth : Vec (p+(q+1))) (hB : impulseInputPolynomial p q truth≠0)
    (V : Matrix (Fin (p+(q+1))) (Fin m) ℝ) (hV : Function.Injective (fun x : Vec m => V*ᵥx))
    (hker : ∀ x : Vec m,actualKernelNumerator p q truth (V*ᵥx)=0)
    (w : ℕ → ℝ) (v : ℝ) (hv : 0<v)
    (hcov : ∀ i j : ℕ,Tendsto (fun N =>
      (∑ n∈Finset.range N,w (n+i)*w (n+j))/N) atTop (𝓝 (if i=j then v else 0))) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ N in (atTop : Filter ℕ),∀ (s₀ : ClosedState p q) (r : ℕ → ℝ) (x : Vec m),
      c*((N:ℕ):ℝ)*‖WithLp.toLp 2 x‖^2≤
        ∑ n∈Finset.range N,(closedTrajectory p q truth s₀ r w n ⬝ᵥ(V*ᵥx))^2 := by
  obtain ⟨c,hc,hbound⟩ := actual_kernel_information_from_noise_covariance p q m hm truth hB V hV hker w v hv hcov
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hbound
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (N₀+2*q)] with N hN
  intro s₀ r x
  have hsub : N-q+q=N := by omega
  have hNq : N₀≤N-q := by omega
  have he := hN₀ (N-q) hNq s₀ r x
  rw [hsub] at he
  have hhalf : ((N:ℕ):ℝ)≤2*((N-q:ℕ):ℝ) := by exact_mod_cast (by omega : N≤2*(N-q))
  have hmul := mul_le_mul_of_nonneg_left hhalf (mul_nonneg hc.le (sq_nonneg ‖WithLp.toLp 2 x‖))
  nlinarith only [hmul,he]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem actual_kernel_information_strong_law (p q m : ℕ) (hm : 0<m)
    (truth : Vec (p+(q+1))) (hB : impulseInputPolynomial p q truth≠0)
    (V : Matrix (Fin (p+(q+1))) (Fin m) ℝ) (hV : Function.Injective (fun x : Vec m => V*ᵥx))
    (hker : ∀ x : Vec m,actualKernelNumerator p q truth (V*ᵥx)=0)
    (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (v ν : ℝ) (hv : 0<v) (hν : 2<ν) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hvar : ∀ n,μ[(fun ω => w n ω^2)|F n]=ᵐ[μ]fun _ => v)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ]fun _ => 0)
    (b : ℕ → Ω → ℝ≥0∞) (hb : ∀ n,Measurable[F n] (b n))
    (hcond : ∀ n S,MeasurableSet[F n] S →
      (∫⁻ ω in S,ENNReal.ofReal (|w n ω|^ν) ∂μ)≤∫⁻ ω in S,b n ω ∂μ)
    (hbounded : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,b n ω≤ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ,∃ c : ℝ,0<c ∧ ∀ᶠ N in (atTop : Filter ℕ),
      ∀ (s₀ : ClosedState p q) (r : ℕ → ℝ) (x : Vec m),
      c*((N:ℕ):ℝ)*‖WithLp.toLp 2 x‖^2≤
        ∑ n∈Finset.range N,(closedTrajectory p q truth s₀ r (fun j => w j ω) n ⬝ᵥ(V*ᵥx))^2 := by
  filter_upwards [forward_noise_covariance F w v ν hv hν hw hvar hmean b hb hcond hbounded] with ω hω
  exact actual_kernel_linear_information p q m hm truth hB V hV hker (fun n => w n ω) v hv hω

theorem source_actual_kernel_linear_information (p q m : ℕ) (hm : 0<m)
    (truth : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (V : Matrix (Fin (p+(q+1))) (Fin m) ℝ) (hV : Function.Injective (fun x : Vec m => V*ᵥx))
    (hker : ∀ i : Fin m,∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥ(fun k => V k i)=0)
    (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ]fun _ => 0)
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ,∃ c : ℝ,0<c ∧ ∀ᶠ N in (atTop : Filter ℕ),
      ∀ (s₀ : ClosedState p q) (r : ℕ → ℝ) (x : Vec m),
      c*((N:ℕ):ℝ)*‖WithLp.toLp 2 x‖^2≤
        ∑ n∈Finset.range N,(closedTrajectory p q truth s₀ r (fun j => w j ω) n ⬝ᵥ(V*ᵥx))^2 := by
  have hwg (n : ℕ) : Measurable (w n) := (hw n).mono (F.le (n+1)) le_rfl
  let b := fun n => positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν))
  have hb : ∀ n,Measurable[F n] (b n) := fun n => positive_moment_measurable _ _ _
  have hv : ∀ n,μ[(fun ω => w n ω^2)|F n]=ᵐ[μ] fun _ => σ^2 := by
    intro n
    have hi := GenuineNoise.genuine_variance_integrable μ F (w n) (hwg n) n σ (hvar n)
    exact positive_constant_to_condExp (F n) μ (F.le n) (fun ω => w n ω^2)
      ((hwg n).pow_const 2) hi.2 (ae_of_all μ fun _ => sq_nonneg _) (σ^2) (sq_nonneg _) (hvar n)
  have hconditional : ∀ n S,MeasurableSet[F n] S →
      (∫⁻ ω in S,ENNReal.ofReal (|w n ω|^ν) ∂μ)≤∫⁻ ω in S,b n ω ∂μ := by
    intro n S hS
    exact (positive_moment_set_integral (F n) μ (F.le n) _
      (((continuous_abs.measurable.comp (hwg n)).pow_const ν).ennreal_ofReal) S hS).symm.le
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
  exact actual_kernel_information_strong_law p q m hm truth
    (minimum_phase_input_nonzero p q truth hmin) V hV hk F w (σ^2) ν hσ hν hw hv hmean b hb hconditional hhigh

end Paper002.Moment.BurstWindow
