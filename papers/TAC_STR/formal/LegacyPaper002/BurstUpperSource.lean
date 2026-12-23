import LegacyPaper002.BurstUpper
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GenuineNoise GuoGlobal GuoEndpoint GrowthNoise EndpointFinal FirStoppedScore
universe u

theorem original_burst_energy_trace (guo : GuoRegularizedLSBounds.{u})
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
    ∀ᵐ ω ∂μ,∃ C : ℝ,0<C ∧ ∀ᶠ n in atTop,
      |truth (Fin.natAdd p 0)|/2≤|closedGain p q
        (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)-truth (Fin.natAdd p 0)| →
      ((n:ℕ):ℝ)^γ₁≤(closedInput p q
        (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2 →
      (∑ j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2 →
      energy (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.2
        ((closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.1-truth)≤
          C*Real.log (Real.exp 1+((n:ℕ):ℝ)) ∧
      Matrix.trace (Γᵀ*(closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.2*Γ)≤
        C*(((n:ℕ):ℝ)+(closedInput p q (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2*
          (Real.log (Real.exp 1+((n:ℕ):ℝ)))^((p+(q+1))-1)) := by
  have hb : truth (Fin.natAdd p 0)≠0 := by
    have hz := hB 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero,GramCov.GrowthState.trueInputCoefficients] using hz
  have hη : 0 < |truth (Fin.natAdd p 0)|/2 := div_pos (abs_pos.mpr hb) (by norm_num)
  have he := original_exception guo p q truth hB μ F s₀ hs₀ r w hr hw hS σ ν γ
    (|truth (Fin.natAdd p 0)|/2) hσ hν hγ (hγγ₁.trans hγ₁) hη hmean hvar hhigh href hdefined
  have hrw := original_burst_rows guo p q truth hB μ F s₀ hs₀ r w hr hw hS σ ν γ γ₁
    hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdefined
  filter_upwards [he,hrw,hdefined] with ω heω hrω hd
  obtain ⟨CR,hCR,hrow⟩ := hrω.2
  let run := fun n => closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let bad := {n | |truth (Fin.natAdd p 0)|/2≤|closedGain p q (run n)-truth (Fin.natAdd p 0)|}
  let large := {n : ℕ | ((n:ℕ):ℝ)^γ₁≤(closedInput p q (run n) (r n ω))^2}
  let lbad := atTop ⊓ 𝓟 bad
  let l := lbad ⊓ 𝓟 large
  have hle : l≤lbad := inf_le_left
  have hl : Tendsto (fun n : ℕ => ((n:ℕ):ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.mono_left (hle.trans inf_le_left)
  have hbad : ∀ᶠ n in l,n∈bad := (eventually_mem_principal bad).filter_mono (hle.trans inf_le_right)
  have hlarge : ∀ᶠ n in l,n∈large := (eventually_mem_principal large).filter_mono inf_le_right
  have hrows : ∀ᶠ n in l,(∑ j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2 →
      ∀ j<p+(q+1),coordinateSquare (closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+j))≤
        CR*(closedInput p q (run n) (r n ω))^2*(Real.log (Real.exp 1+((n:ℕ):ℝ)))^j := by
    filter_upwards [hrow.filter_mono (hle.trans inf_le_left),hbad,hlarge] with n hn hb hl hG
    exact (hn hb hl hG).1
  obtain ⟨C,hC,hupper⟩ := burst_energy_trace_from_rates p q truth Γ (s₀ ω) (hS ω)
    (fun j => r j ω) (fun j => w j ω) hd (p+(q+1)) σ l hl (heω.1.mono hle) (heω.2.2.2.mono hle) CR hCR hrows
  exact ⟨C,hC,eventually_inf_principal.mp (eventually_inf_principal.mp hupper)⟩

end Paper002.Moment.BurstWindow
