import LegacyPaper002.BurstCoercivitySource
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GenuineNoise GuoGlobal GuoEndpoint GrowthNoise EndpointFinal FirStoppedScore
universe u

theorem transpose_mulVec_dot {d : ℕ} (Γ : Mat d) (h v : Vec d) :
    (Γᵀ*ᵥh) ⬝ᵥv=h ⬝ᵥ(Γ*ᵥv) := by
  rw [dotProduct_comm,dotProduct_mulVec,Matrix.vecMul_transpose,dotProduct_comm]

theorem original_burst_transformed_gram (guo : GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Vec (p+(q+1))) (Γ : Mat (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState p q) (hs₀ : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ) (hr : ∀ n,Measurable[F 0] (r n)) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hS : ∀ ω,(s₀ ω).1.2.PosDef) (σ ν γ γ₁ : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hγ : 2/ν<γ) (hγγ₁ : γ<γ₁) (hγ₁ : γ₁<1)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ] fun _ => 0)
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐ ω ∂μ,∃ Y : ℝ,∀ n,|r n ω|≤Y)
    (hdefined : ∀ᵐ ω ∂μ,∀ n,closedGain p q
      (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)≠0) :
    ∀ᵐ ω ∂μ,∃ K : ℝ,0<K ∧ ∀ᶠ n in atTop,
      |truth (Fin.natAdd p 0)|/2≤|closedGain p q
        (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)-truth (Fin.natAdd p 0)| →
      ((n:ℕ):ℝ)^γ₁≤(closedInput p q
        (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2 →
      (∑ j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2 →
      ∀ v : Vec (p+(q+1)),
        ((closedInput p q (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2/
          (Real.log (Real.exp 1+((n:ℕ):ℝ)))^((p+(q+1))-1))*
          (∑ j∈Finset.range (p+(q+1)),(Γᵀ*ᵥactualInputImpulse p q truth j ⬝ᵥv)^2)≤
        K*(∑ j∈Finset.range (p+(q+1)),(Γᵀ*ᵥclosedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+j) ⬝ᵥv)^2)+
          K*((n:ℕ):ℝ)^γ*coordinateSquare v := by
  have hrw := original_burst_impulse_gram guo p q truth hB μ F s₀ hs₀ r w hr hw hS σ ν γ γ₁
    hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdefined
  filter_upwards [hrw] with ω hω
  obtain ⟨K,hK,hbound⟩ := hω
  let M := matrixAbsSum (Γᵀ*Γ)
  have hM : 0≤M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let D := K*(M+1)
  have hD : 0<D := by dsimp [D];positivity
  refine ⟨D,hD,?_⟩
  filter_upwards [hbound] with n hn hb hu hg v
  have hh := hn hb hu hg (Γ*ᵥv)
  simp only [←transpose_mulVec_dot] at hh
  have hcoord := coordinate_square_matrix_bound Γ v
  change coordinateSquare (Γ*ᵥv)≤M*coordinateSquare v at hcoord
  have hp : 0≤((n:ℕ):ℝ)^γ := Real.rpow_nonneg (Nat.cast_nonneg n) γ
  have hv : 0≤coordinateSquare v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : K≤D := by dsimp [D];nlinarith only [mul_nonneg hK.le hM]
  have h2 : K*M≤D := by dsimp [D];nlinarith only [hK]
  have hsum : 0≤∑ j∈Finset.range (p+(q+1)),
      (Γᵀ*ᵥclosedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+j) ⬝ᵥv)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm := mul_le_mul_of_nonneg_left hcoord (mul_nonneg hK.le hp)
  have hm1 := mul_le_mul_of_nonneg_right h1 hsum
  have hm2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hp hv)
  nlinarith only [hh,hm,hm1,hm2]

end Paper002.Moment.BurstWindow
