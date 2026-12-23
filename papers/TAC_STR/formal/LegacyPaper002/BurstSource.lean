import LegacyPaper002.BurstScales

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GenuineNoise GuoGlobal GuoEndpoint GrowthNoise EndpointFinal
universe u

theorem original_burst_rows (guo : GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Vec (p+(q+1)))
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
    ∀ᵐ ω ∂μ,
      (∀ n,(3:ℝ)/4≤μ[({x | (∑ j∈Finset.range (p+(q+1)),w (n+j) x^2)≤
        4*((p+(q+1):ℕ):ℝ)*σ^2}.indicator (fun _ => (1:ℝ)))|F n] ω) ∧
      ∃ C : ℝ,0<C ∧ ∀ᶠ n in atTop,
        |truth (Fin.natAdd p 0)|/2≤|closedGain p q
          (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)-truth (Fin.natAdd p 0)| →
        ((n:ℕ):ℝ)^γ₁≤(closedInput p q
          (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2 →
        (∑ j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2 →
        (∀ j<p+(q+1),coordinateSquare (closedTrajectory p q truth (s₀ ω)
          (fun j => r j ω) (fun j => w j ω) (n+j))≤
          C*(closedInput p q (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2*
            (Real.log (Real.exp 1+((n:ℕ):ℝ)))^j) ∧
        GuoBursts.physicalHistorySquare p q (closedRun p q truth (s₀ ω)
          (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1))))≤
          C*(closedInput p q (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2*
            (Real.log (Real.exp 1+((n:ℕ):ℝ)))^((p+(q+1))-1) := by
  have hb : truth (Fin.natAdd p 0)≠0 := by
    have hz := hB 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero,GramCov.GrowthState.trueInputCoefficients] using hz
  have hη : 0 < |truth (Fin.natAdd p 0)|/2 := div_pos (abs_pos.mpr hb) (by norm_num)
  have hγ0 : 0≤γ := (div_nonneg (by norm_num) (by linarith : 0≤ν)).trans hγ.le
  have hE := original_exception guo p q truth hB μ F s₀ hs₀ r w hr hw hS σ ν γ
    (|truth (Fin.natAdd p 0)|/2) hσ hν hγ (hγγ₁.trans hγ₁) hη hmean hvar hhigh href hdefined
  have hnoise := reference_noise_global_power_bound μ F r w hw ν γ hν hγ hhigh href
  have hversions := source_burst_noise_versions μ F w hw σ hσ hvar (p+(q+1)) (by omega)
  filter_upwards [hE,hnoise,href,hdefined,hversions] with ω he hn hrω hd hv
  obtain ⟨Y,hY⟩ := hrω
  obtain ⟨Cf,hCf,hforcing⟩ := hn
  let run := fun n => closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let bad := {n | |truth (Fin.natAdd p 0)|/2≤|closedGain p q (run n)-truth (Fin.natAdd p 0)|}
  let large := {n : ℕ | ((n:ℕ):ℝ)^γ₁≤(closedInput p q (run n) (r n ω))^2}
  let lbad := atTop ⊓ 𝓟 bad
  let l := lbad ⊓ 𝓟 large
  have hle : l≤lbad := inf_le_left
  have hl : Tendsto (fun n : ℕ => ((n:ℕ):ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.mono_left (hle.trans inf_le_left)
  have hU : ∀ᶠ n in l,((n:ℕ):ℝ)^γ₁≤(closedInput p q (run n) (r n ω))^2 :=
    (eventually_mem_principal large).filter_mono inf_le_right
  have hnoisepower (j : ℕ) : w j ω^2≤Cf*(1+(j:ℝ))^γ := by
    nlinarith only [hforcing j,sq_nonneg (r j ω)]
  obtain ⟨C,hC,hrows⟩ := actual_rows_from_endpoint_rates p q truth (s₀ ω) (hS ω)
    (fun j => r j ω) (fun j => w j ω) hd hb (p+(q+1)) Y σ γ γ₁ Cf hY hγ0 hγγ₁ hCf.le hnoisepower
    l hl (he.2.2.1.mono hle) (he.2.2.2.mono hle) hU
  exact ⟨hv,C,hC,eventually_inf_principal.mp (eventually_inf_principal.mp hrows)⟩

end Paper002.Moment.BurstWindow
