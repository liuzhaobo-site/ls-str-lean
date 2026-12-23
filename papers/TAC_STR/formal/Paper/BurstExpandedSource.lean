import Paper.BurstBasicJoint
import Paper.BurstExpandedState
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GenuineNoise GuoGlobal GuoEndpoint GrowthNoise EndpointFinal FirStoppedScore
open GramCov.RecordMeasure
universe u

theorem source_burst_expanded_state (guo : GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Vec (p+(q+1))) (m k : ℕ) (Ac Bc : ℝ[X])
    (Pfilter : Fin m → ℝ[X]) (cP : Fin m → ℕ → ℝ)
    (hcP : ∀ i,Summable (fun j : ℕ=>|cP i j|))
    (Fz : GramCov.RLS.Mat m) (cz : GramCov.RLS.Vec m)
    (hcz : ∀ i,Summable (fun j : ℕ=>|((Fz^j)*ᵥcz) i|))
    (a : ℕ) (VK : Matrix (Fin (p+(q+1))) (Fin a) ℝ)
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hAdegr : Ac=0 ∨ Ac.natDegree+k≤p) (hBdegr : Bc.natDegree+k<q+1)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q+1)
    (hsize : m+k+1=p+(q+1))
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hRightInv : (GramCov.SourceWeak.numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W)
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
      ‖WithLp.toLp 2 (actualExpandedState p q m k a truth Ac Bc Pfilter cP Fz cz VK
        (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (n+(p+(q+1))))‖^2≤
        C*(closedInput p q (closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n) (r n ω))^2*
          (Real.log (Real.exp 1+((n:ℕ):ℝ)))^((p+(q+1))-1) := by
  have hb0 : truth (Fin.natAdd p 0)≠0 := by
    have hz:=hB 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero,GramCov.GrowthState.trueInputCoefficients] using hz
  have hη : 0 < |truth (Fin.natAdd p 0)|/2:=div_pos (abs_pos.mpr hb0) (by norm_num)
  have hγ0 : 0≤γ:=(div_nonneg (by norm_num) (by linarith : 0≤ν)).trans hγ.le
  have he:=original_exception guo p q truth hB μ F s₀ hs₀ r w hr hw hS σ ν γ
    (|truth (Fin.natAdd p 0)|/2) hσ hν hγ (hγγ₁.trans hγ₁) hη hmean hvar hhigh href hdefined
  have hrw:=original_burst_rows guo p q truth hB μ F s₀ hs₀ r w hr hw hS σ ν γ γ₁
    hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdefined
  have hns:=reference_noise_global_power_bound μ F r w hw ν γ hν hγ hhigh href
  obtain ⟨CS,hCS,hstate⟩:=actual_expanded_state_prefix_bound p q m k a truth Ac Bc hAdegr (by omega)
    Pfilter cP hcP Fz cz hcz VK
  filter_upwards [he,hrw,hns] with ω he hrw hn
  obtain ⟨CR,hCR,hrows⟩:=hrw.2
  obtain ⟨Cf,hCf,hforce⟩:=hn
  obtain ⟨CM,hCM,hCMb⟩:=he.2.2.1.exists_nonneg
  have hnoise (j : ℕ) : w j ω^2≤Cf*(1+((j:ℕ):ℝ))^γ:=by
    nlinarith only [hforce j,sq_nonneg (r j ω)]
  obtain ⟨K,hK,hprefix⟩:=finite_burst_prefix_bound
    (closedTrajectory p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω)) (fun j=>w j ω)
    (p+(q+1)) (by omega) γ γ₁ CM CR Cf hγ0 hγγ₁.le hCM hCR.le hCf.le hnoise
  refine ⟨CR+CS*K,by positivity,?_⟩
  filter_upwards [eventually_inf_principal.mp hCMb.bound,hrows,eventually_ge_atTop (1:ℕ)] with n hm hrn hn hb hu hg
  have hm':prefixSquareMax (closedTrajectory p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω)) n≤CM*((n:ℕ):ℝ)^γ := by
    have hh:=hm hb
    simpa only [Real.norm_of_nonneg (prefix_max_nonnegative _ _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hh
  let U:=closedInput p q (closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n) (r n ω)
  let κ:=Real.log (Real.exp 1+((n:ℕ):ℝ))
  have hκ : 1≤κ:=by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (by have hh:=Nat.cast_nonneg (α:=ℝ) n;linarith : Real.exp 1≤Real.exp 1+((n:ℕ):ℝ))
  have hrow:=hrn hb hu hg
  have hp:=hprefix n U κ hn hκ hu hm' hrow.1
  have hs:=hstate (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (n+(p+(q+1))) (by omega) (by omega)
    (K*(U^2*κ^((p+(q+1))-1))) (CR*U^2*κ^((p+(q+1))-1)) (by positivity) hp.1 hp.2 hrow.2
  nlinarith only [hs]

end Paper002.Moment.BurstWindow
