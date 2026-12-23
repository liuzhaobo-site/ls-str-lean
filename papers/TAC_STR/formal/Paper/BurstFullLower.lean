import Paper.BurstScaleAbsorption
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GenuineNoise GuoGlobal GuoEndpoint GrowthNoise EndpointFinal FirStoppedScore
universe u

theorem source_burst_information_lower (guo : GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Vec (p+(q+1))) (Γ : Mat (p+(q+1)))
    (hΓ : Function.Injective (fun x : Vec (p+(q+1)) => Γ*ᵥx))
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
    let P := rangeProjection (actualImpulseGram p q truth Γ (p+(q+1)))
      (actual_impulse_gram_positive p q truth Γ (p+(q+1)))
    ∀ᵐ ω ∂μ,∃ c : ℝ,0<c ∧ ∀ᶠ n in atTop,
      |truth (Fin.natAdd p 0)|/2≤|closedGain p q
        (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)-truth (Fin.natAdd p 0)| →
      ((n:ℕ):ℝ)^γ₁≤(closedInput p q
        (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2 →
      (∑ j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2 →
      let J := (closedInput p q (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2/
        (Real.log (Real.exp 1+((n:ℕ):ℝ)))^((p+(q+1))-1)
      ∀ v : Vec (p+(q+1)),
      c*(min ((n:ℕ):ℝ) J*‖WithLp.toLp 2 v‖^2+J*(v ⬝ᵥ(P*ᵥv)))≤
        v ⬝ᵥ((Γᵀ*(closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.2*Γ)*ᵥv) := by
  classical
  dsimp only
  let G := actualImpulseGram p q truth Γ (p+(q+1))
  let hGpos := actual_impulse_gram_positive p q truth Γ (p+(q+1))
  let P := rangeProjection G hGpos
  have hPs : Pᵀ=P := range_projection_symmetric G hGpos
  have hPi : P*P=P := range_projection_idempotent G hGpos
  have hfull := source_burst_full_information guo p q truth Γ hΓ hB μ F s₀ hs₀ r w hr hw hS σ ν γ γ₁
    hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdefined
  filter_upwards [hfull] with ω hω
  obtain ⟨c,C,hc,hC,hbound⟩ := hω
  have habs := large_input_burst_noise_absorption ((p+(q+1))-1) γ γ₁ (c/2) C hγγ₁ hγ₁ (by positivity) hC
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [hbound,habs] with n hn ha hbad hlarge hgood v
  let J := (closedInput p q (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2/
    (Real.log (Real.exp 1+((n:ℕ):ℝ)))^((p+(q+1))-1)
  have he := hn hbad hlarge hgood v
  have ha' := ha ((closedInput p q (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2) hlarge
  have hm := mul_le_mul_of_nonneg_right ha' (sq_nonneg ‖WithLp.toLp 2 v‖)
  have hκ : 1≤Real.log (Real.exp 1+((n:ℕ):ℝ)) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (by have hh := Nat.cast_nonneg (α:=ℝ) n;linarith : Real.exp 1≤Real.exp 1+((n:ℕ):ℝ))
  have hJ : 0≤J := div_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans hκ) _)
  have hP : 0≤v ⬝ᵥ(P*ᵥv) := by
    rw [←GramCov.projection_squared_norm P hPs hPi v]
    exact sq_nonneg _
  have hp := mul_nonneg (by positivity : 0≤c/2) (mul_nonneg hJ hP)
  change c*(min ((n:ℕ):ℝ) J*‖WithLp.toLp 2 v‖^2+J*(v ⬝ᵥ(P*ᵥv)))≤_ at he
  change (C*((n:ℕ):ℝ)^γ)*‖WithLp.toLp 2 v‖^2≤(c/2*min ((n:ℕ):ℝ) J)*‖WithLp.toLp 2 v‖^2 at hm
  change (c/2)*(min ((n:ℕ):ℝ) J*‖WithLp.toLp 2 v‖^2+J*(v ⬝ᵥ(P*ᵥv)))≤_
  nlinarith only [he,hm,hp]

end Paper002.Moment.BurstWindow
