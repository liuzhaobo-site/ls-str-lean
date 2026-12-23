import Paper.BurstKernelPower
import Paper.BurstScaleAbsorption
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak GramCov.RecordMeasure GrowthNoise FirStoppedScore GuoGlobal
universe u

-- latex/main.tex:995-1001, original chi_N^K^2=O(n^gamma)=o(underline J), uniformly over all selected large inputs.
theorem kernel_state_small_from_power (p q a k : ℕ) (truth : Vec (p+(q+1)))
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (s₀ : ClosedState p q) (r w : ℕ → ℝ)
    (γ γ₁ C : ℝ) (hγ : γ<γ₁) (hγ₁ : γ₁<1) (hC : 0<C)
    (hb : ∀ n : ℕ,1≤n →
      ‖WithLp.toLp 2 (actualFullKernelState p q a truth V s₀ r w (n+(p+(q+1))))‖^2≤C*((n:ℕ):ℝ)^γ) :
    ∀ ε : ℝ,0<ε → ∀ᶠ n in (atTop : Filter ℕ),∀ U : ℝ,((n:ℕ):ℝ)^γ₁≤U →
      ‖WithLp.toLp 2 (actualFullKernelState p q a truth V s₀ r w (n+(p+(q+1))))‖^2≤
        ε*min ((n:ℕ):ℝ) (U/(Real.log (Real.exp 1+((n:ℕ):ℝ)))^k) := by
  intro ε hε
  filter_upwards [large_input_burst_noise_absorption k γ γ₁ ε C hγ hγ₁ hε hC,eventually_ge_atTop (1:ℕ)] with n hn hn1 U hU
  exact (hb n hn1).trans (hn U hU)

theorem actual_burst_kernel_state_small_ae (p q a k : ℕ) (truth : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ)
    (hker : ∀ i : Fin a,∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥ(fun b=>V b i)=0)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState p q) (r w : ℕ → Ω → ℝ)
    (hw : ∀ n,Measurable[F (n+1)] (w n)) (ν γ γ₁ : ℝ) (hν : 2<ν) (hγ : 2/ν<γ)
    (hγγ₁ : γ<γ₁) (hγ₁ : γ₁<1)
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x=>ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ,∀ ε : ℝ,0<ε → ∀ᶠ n in (atTop : Filter ℕ),∀ U : ℝ,((n:ℕ):ℝ)^γ₁≤U →
      ‖WithLp.toLp 2 (actualFullKernelState p q a truth V (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (n+(p+(q+1))))‖^2≤
        ε*min ((n:ℕ):ℝ) (U/(Real.log (Real.exp 1+((n:ℕ):ℝ)))^k) := by
  filter_upwards [actual_burst_kernel_state_power_ae p q a truth hmin V hker μ F s₀ r w hw ν γ hν hγ hhigh] with ω hω
  obtain ⟨C,hC,hb⟩:=hω
  exact kernel_state_small_from_power p q a k truth V (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) γ γ₁ C hγγ₁ hγ₁ hC hb

theorem actual_projected_burst_kernel_state_small (p q m k : ℕ) (e : Fin m ≃ Fin (p+(q+1)))
    (truth : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (Γ : Matrix (Fin (p+(q+1))) (Fin m) ℝ)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState p q) (r w : ℕ → Ω → ℝ)
    (hw : ∀ n,Measurable[F (n+1)] (w n)) (ν γ γ₁ : ℝ) (hν : 2<ν) (hγ : 2/ν<γ)
    (hγγ₁ : γ<γ₁) (hγ₁ : γ₁<1)
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x=>ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K) :
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let G:=actualImpulseGram p q truth Γs (p+(q+1))
    let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
    let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    let VK:=Γ*(1-P)
    ∀ᵐ ω ∂μ,∀ ε : ℝ,0<ε → ∀ᶠ n in (atTop : Filter ℕ),∀ U : ℝ,((n:ℕ):ℝ)^γ₁≤U →
      ‖WithLp.toLp 2 (actualFullKernelState p q m truth VK (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (n+(p+(q+1))))‖^2≤
        ε*min ((n:ℕ):ℝ) (U/(Real.log (Real.exp 1+((n:ℕ):ℝ)))^k) := by
  dsimp only
  exact actual_burst_kernel_state_small_ae p q m k truth hmin _ (actual_projected_kernel_columns p q m e truth Γ)
    μ F s₀ r w hw ν γ γ₁ hν hγ hγγ₁ hγ₁ hhigh
end Paper002.Moment.BurstWindow
