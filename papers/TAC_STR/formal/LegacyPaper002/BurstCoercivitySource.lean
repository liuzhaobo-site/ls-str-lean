import LegacyPaper002.BurstCoercivity
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GenuineNoise GuoGlobal GuoEndpoint GrowthNoise EndpointFinal FirStoppedScore
universe u

theorem original_burst_impulse_gram (guo : GuoRegularizedLSBounds.{u})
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
    ∀ᵐ ω ∂μ,∃ K : ℝ,0<K ∧ ∀ᶠ n in atTop,
      |truth (Fin.natAdd p 0)|/2≤|closedGain p q
        (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)-truth (Fin.natAdd p 0)| →
      ((n:ℕ):ℝ)^γ₁≤(closedInput p q
        (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2 →
      (∑ j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2 →
      ∀ v : Vec (p+(q+1)),
        ((closedInput p q (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2/
          (Real.log (Real.exp 1+((n:ℕ):ℝ)))^((p+(q+1))-1))*
          (∑ j∈Finset.range (p+(q+1)),(actualInputImpulse p q truth j ⬝ᵥv)^2)≤
        K*(∑ j∈Finset.range (p+(q+1)),(closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+j) ⬝ᵥv)^2)+
          K*((n:ℕ):ℝ)^γ*coordinateSquare v := by
  have hb : truth (Fin.natAdd p 0)≠0 := by
    have hz := hB 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero,GramCov.GrowthState.trueInputCoefficients] using hz
  have hη : 0 < |truth (Fin.natAdd p 0)|/2 := div_pos (abs_pos.mpr hb) (by norm_num)
  have hγ0 : 0≤γ := (div_nonneg (by norm_num) (by linarith : 0≤ν)).trans hγ.le
  have he := original_exception guo p q truth hB μ F s₀ hs₀ r w hr hw hS σ ν γ
    (|truth (Fin.natAdd p 0)|/2) hσ hν hγ (hγγ₁.trans hγ₁) hη hmean hvar hhigh href hdefined
  have hrw := original_burst_rows guo p q truth hB μ F s₀ hs₀ r w hr hw hS σ ν γ γ₁
    hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdefined
  have hnz := reference_noise_global_power_bound μ F r w hw ν γ hν hγ hhigh href
  filter_upwards [he,hrw,hnz] with ω heω hrω hnω
  obtain ⟨C,hC,hrow⟩ := hrω.2
  obtain ⟨Cf,hCf,hforcing⟩ := hnω
  let run := fun n => closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let bad := {n | |truth (Fin.natAdd p 0)|/2≤|closedGain p q (run n)-truth (Fin.natAdd p 0)|}
  let l := atTop ⊓ 𝓟 bad
  have hl : Tendsto (fun n : ℕ => ((n:ℕ):ℝ)) l atTop := tendsto_natCast_atTop_atTop.mono_left inf_le_left
  have hnoisepower (j : ℕ) : w j ω^2≤Cf*(1+(j:ℝ))^γ := by
    nlinarith only [hforcing j,sq_nonneg (r j ω)]
  have hH := physical_history_rate_from_prefix p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω)
    l hl γ Cf hγ0 hCf.le hnoisepower heω.2.2.1
  obtain ⟨CH,hCH,hHb⟩ := hH.exists_nonneg
  obtain ⟨D,hD,hgram⟩ := actual_impulse_gram_coercivity p q truth (p+(q+1)) C hC.le
  let L := CH+4*((p+(q+1):ℕ):ℝ)*σ^2
  let K := D*(L+1)
  have hL : 0≤L := by dsimp [L];positivity
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨K,hK,?_⟩
  have hHb' := eventually_inf_principal.mp hHb.bound
  filter_upwards [hrow,hHb',eventually_ge_atTop (1:ℕ)] with n hnrow hnH hn hnB hnU hnG v
  have hn1 : (1:ℝ)≤((n:ℕ):ℝ) := by exact_mod_cast hn
  have hp : 1≤((n:ℕ):ℝ)^γ := Real.one_le_rpow hn1 hγ0
  have hp1 : 1≤((n:ℕ):ℝ)^γ₁ := Real.one_le_rpow hn1 (hγ0.trans hγγ₁.le)
  have hU : closedInput p q (run n) (r n ω)≠0 :=
    sq_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hp1.trans hnU))
  have hκ : 1≤Real.log (Real.exp 1+((n:ℕ):ℝ)) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (by have hh := Nat.cast_nonneg (α:=ℝ) n;linarith : Real.exp 1≤Real.exp 1+((n:ℕ):ℝ))
  have hhistory : GuoBursts.physicalHistorySquare p q (run n)≤CH*((n:ℕ):ℝ)^γ := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) γ)] using hnH hnB)
  have hE : GuoBursts.physicalHistorySquare p q (run n)+(∑ j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤L*((n:ℕ):ℝ)^γ := by
    have hh := mul_le_mul_of_nonneg_left hp (by positivity : 0≤4*((p+(q+1):ℕ):ℝ)*σ^2)
    dsimp [L]
    nlinarith only [hh,hhistory,hnG]
  have hg := hgram (s₀ ω) (fun j => r j ω) (fun j => w j ω) n _ hκ hU (hnrow hnB hnU hnG).1 v
  have h1 : D≤K := by dsimp [K];nlinarith only [mul_nonneg hD.le hL]
  have h2 : D*L≤K := by dsimp [K];nlinarith only [hD]
  have hv : 0≤coordinateSquare v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : 0≤∑ j∈Finset.range (p+(q+1)),(closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+j) ⬝ᵥv)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmE := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hv) hD.le
  have hm1 := mul_le_mul_of_nonneg_right h1 hsum
  have hm2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) γ) hv)
  nlinarith only [hg,hmE,hm1,hm2]

end Paper002.Moment.BurstWindow
