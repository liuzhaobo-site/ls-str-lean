import Paper.BurstKernelNoiseBound
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak GramCov.RecordMeasure GrowthNoise FirStoppedScore GuoGlobal
universe u

-- latex/main.tex:995-1001: the real kernel state depends on noise and finite initial history, not the large burst input.
theorem actual_full_kernel_state_power_bound (p q a : ℕ) (truth : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ)
    (hker : ∀ i : Fin a,∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥ(fun b=>V b i)=0)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (γ K : ℝ) (hγ : 0≤γ) (hK : 0<K)
    (hw : ∀ n,w n^2≤K*(1+(n:ℝ))^γ) :
    ∃ C : ℝ,0<C ∧ ∀ N : ℕ,q≤N →
      ‖WithLp.toLp 2 (actualFullKernelState p q a truth V s₀ r w N)‖^2≤C*(1+(N:ℝ))^γ := by
  obtain ⟨C,hC,hb⟩:=actual_full_kernel_state_noise_prefix p q a truth hmin V hker s₀ r w
  refine ⟨C*(K+1),by positivity,?_⟩
  intro N hN
  have hX : 1≤(1+(N:ℝ))^γ:=Real.one_le_rpow (by have hh:=Nat.cast_nonneg (α:=ℝ) N;linarith) hγ
  have hA : 1≤(K+1)*(1+(N:ℝ))^γ:=by nlinarith
  have hwb (j : ℕ) (hj : j<N) : w j^2≤(K+1)*(1+(N:ℝ))^γ:=by
    have hjN : (j:ℝ)≤(N:ℝ):=by exact_mod_cast hj.le
    have hp:=Real.rpow_le_rpow (by positivity : 0≤1+(j:ℝ)) (by linarith : 1+(j:ℝ)≤1+(N:ℝ)) hγ
    exact (hw j).trans ((mul_le_mul_of_nonneg_left hp hK.le).trans (by nlinarith))
  have hh:=hb N hN _ hA hwb
  nlinarith only [hh]

theorem actual_burst_kernel_state_power_bound (p q a : ℕ) (truth : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ)
    (hker : ∀ i : Fin a,∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥ(fun b=>V b i)=0)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (γ K : ℝ) (hγ : 0≤γ) (hK : 0<K)
    (hw : ∀ n,w n^2≤K*(1+(n:ℝ))^γ) :
    ∃ C : ℝ,0<C ∧ ∀ n : ℕ,1≤n →
      ‖WithLp.toLp 2 (actualFullKernelState p q a truth V s₀ r w (n+(p+(q+1))))‖^2≤C*((n:ℕ):ℝ)^γ := by
  obtain ⟨C,hC,hb⟩:=actual_full_kernel_state_power_bound p q a truth hmin V hker s₀ r w γ K hγ hK hw
  let D:=((p+(q+1):ℕ):ℝ)+2
  have hD : 0<D:=by dsimp only [D];positivity
  refine ⟨C*D^γ,mul_pos hC (Real.rpow_pos_of_pos hD _),?_⟩
  intro n hn
  have hn1 : 1≤((n:ℕ):ℝ):=by exact_mod_cast hn
  have hbase : 1+((n+(p+(q+1)):ℕ):ℝ)≤D*((n:ℕ):ℝ):=by
    rw [Nat.cast_add]
    dsimp only [D]
    nlinarith only [hn1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (p+(q+1))) (sub_nonneg.mpr hn1)]
  have hp:=Real.rpow_le_rpow (by positivity : 0≤1+((n+(p+(q+1)):ℕ):ℝ)) hbase hγ
  rw [Real.mul_rpow hD.le (by positivity : 0≤((n:ℕ):ℝ))] at hp
  exact (hb _ (by omega)).trans (by nlinarith only [mul_le_mul_of_nonneg_left hp hC.le])

theorem actual_burst_kernel_state_power_ae (p q a : ℕ) (truth : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ)
    (hker : ∀ i : Fin a,∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥ(fun b=>V b i)=0)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState p q) (r w : ℕ → Ω → ℝ)
    (hw : ∀ n,Measurable[F (n+1)] (w n)) (ν γ : ℝ) (hν : 2<ν) (hγ : 2/ν<γ)
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x=>ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ,∃ C : ℝ,0<C ∧ ∀ n : ℕ,1≤n →
      ‖WithLp.toLp 2 (actualFullKernelState p q a truth V (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (n+(p+(q+1))))‖^2≤C*((n:ℕ):ℝ)^γ := by
  have hzero : ∀ᵐ ω ∂μ,∃ Y : ℝ,∀ n : ℕ,|(0:ℝ)|≤Y:=Filter.Eventually.of_forall (fun ω=>⟨0,by simp⟩)
  have hn:=reference_noise_global_power_bound μ F (fun (_ : ℕ) (_ : Ω)=>(0:ℝ)) w hw ν γ hν hγ hhigh hzero
  have hγ0 : 0≤γ:=(div_nonneg (by norm_num) (by linarith : 0≤ν)).trans hγ.le
  filter_upwards [hn] with ω hn
  obtain ⟨K,hK,hwb⟩:=hn
  exact actual_burst_kernel_state_power_bound p q a truth hmin V hker (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) γ K hγ0 hK
    (fun n=>by simpa only [zero_pow (by norm_num : (2:ℕ)≠0),zero_add] using hwb n)
end Paper002.Moment.BurstWindow
