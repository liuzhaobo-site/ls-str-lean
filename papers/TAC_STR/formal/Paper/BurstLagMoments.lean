import Paper.BurstKernelWindowInformation
import Paper.MartingaleLinear
import LegacyPaper002.RestartMoment
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak GramCov.RecordMeasure FirStoppedScore GuoGlobal
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- latex/main.tex:160-165,1006-1011. Cross-products at distinct times need no fourth moment.
theorem noise_square_initial_conditional_mean (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ) (v : ℝ)
    (hvar : ∀ n,μ[(fun ω=>w n ω^2)|F n]=ᵐ[μ]fun _=>v) (i : ℕ) :
    μ[(fun ω=>w i ω^2)|F 0]=ᵐ[μ]fun _=>v := by
  exact (condExp_condExp_of_le (F.mono (Nat.zero_le i)) (F.le i)).symm.trans
    ((condExp_congr_ae (hvar i)).trans (EventuallyEq.of_eq (condExp_const (F.le 0) v)))

theorem noise_cross_initial_square_moment (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (v : ℝ) (hv : 0<v) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hvar : ∀ n,μ[(fun ω=>w n ω^2)|F n]=ᵐ[μ]fun _=>v)
    (i j : ℕ) (hij : i<j) :
    positiveConditionalMoment (F 0) μ (fun ω=>ENNReal.ofReal (|w i ω*w j ω|^(2:ℝ)))=ᵐ[μ]
      fun _=>ENNReal.ofReal (v^2) := by
  have hI:=GramCov.NoiseSquare.square_integrable_of_positive_conditional_variance F w v hv hvar
  have hprod:=(noise_cross_product_integrable F w v hv hw hvar i j hij).integrable_sq
  have hcoef : StronglyMeasurable[F j] (fun ω=>w i ω^2):=
    (((hw i).mono (F.mono (by omega)) le_rfl).pow_const 2).stronglyMeasurable
  have hpI : Integrable (fun ω=>w i ω^2*w j ω^2) μ:=by simpa only [mul_pow] using hprod
  have hce : μ[(fun ω=>(w i ω*w j ω)^2)|F j]=ᵐ[μ]fun ω=>v*w i ω^2:=by
    have he : (fun ω=>(w i ω*w j ω)^2)=(fun ω=>w i ω^2*w j ω^2):=by funext ω;ring
    rw [he]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hcoef hpI (hI j),hvar j] with ω hp hv
    simpa only [Pi.mul_apply,hv,mul_comm] using hp
  have hce0 : μ[(fun ω=>(w i ω*w j ω)^2)|F 0]=ᵐ[μ]fun _=>v^2:=by
    have ht:=(condExp_condExp_of_le (F.mono (Nat.zero_le j)) (F.le j)).symm.trans (condExp_congr_ae hce)
    filter_upwards [ht,condExp_smul v (fun ω=>w i ω^2) (F 0),noise_square_initial_conditional_mean F w v hvar i] with ω ht hs hv
    have hs' : μ[(fun ω=>v*w i ω^2)|F 0] ω=v*μ[(fun ω=>w i ω^2)|F 0] ω:=by simpa only [Pi.smul_apply,smul_eq_mul] using hs
    rw [ht,hs',hv,pow_two]
  have hpm:=positive_moment_ofReal (F 0) μ (F.le 0) (fun ω=>(w i ω*w j ω)^2)
    (((hw i).mono (F.le (i+1)) le_rfl).mul ((hw j).mono (F.le (j+1)) le_rfl) |>.pow_const 2)
    hprod (ae_of_all μ fun ω=>sq_nonneg _)
  filter_upwards [hpm,hce0] with ω hp hc
  simpa only [Real.rpow_two,sq_abs,hc] using hp

noncomputable def delayedNoiseCross (w : ℕ → Ω → ℝ) (i j n : ℕ) : Ω → ℝ:=
  if j≤n then (fun ω=>w (n-j+i) ω*w n ω) else 0

theorem delayed_noise_cross_properties (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (v : ℝ) (hv : 0<v) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hvar : ∀ n,μ[(fun ω=>w n ω^2)|F n]=ᵐ[μ]fun _=>v)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ]fun _=>0) (i j : ℕ) (hij : i<j) :
    (∀ n,Measurable[F (n+1)] (delayedNoiseCross w i j n)) ∧
    (∀ n,Integrable (delayedNoiseCross w i j n) μ) ∧
    (∀ n,μ[delayedNoiseCross w i j n|F n]=ᵐ[μ]fun _=>0) ∧
    (∀ n,positiveConditionalMoment (F 0) μ (fun ω=>ENNReal.ofReal (|delayedNoiseCross w i j n ω|^(2:ℝ)))≤ᵐ[μ]
      fun _=>ENNReal.ofReal (v^2)) := by
  have he (n : ℕ) (hn : j≤n) : n-j+i<n:=by omega
  constructor
  · intro n
    by_cases hn : j≤n
    · simpa only [delayedNoiseCross,if_pos hn] using ((hw (n-j+i)).mono (F.mono (by omega)) le_rfl).mul (hw n)
    · simpa only [delayedNoiseCross,if_neg hn] using (measurable_const : Measurable[F (n+1)] (fun (_ : Ω)=>(0:ℝ)))
  constructor
  · intro n
    by_cases hn : j≤n
    · simpa only [delayedNoiseCross,if_pos hn] using (noise_cross_product_integrable F w v hv hw hvar (n-j+i) n (he n hn)).integrable (by norm_num)
    · simpa only [delayedNoiseCross,if_neg hn] using (integrable_const (0:ℝ) : Integrable (fun (_ : Ω)=>(0:ℝ)) μ)
  constructor
  · intro n
    by_cases hn : j≤n
    · simpa only [delayedNoiseCross,if_pos hn] using noise_cross_conditional_mean F w v hv hw hvar hmean (n-j+i) n (he n hn)
    · simp only [delayedNoiseCross,if_neg hn,condExp_zero]
      exact ae_of_all μ fun _=>rfl
  · intro n
    by_cases hn : j≤n
    · simpa only [delayedNoiseCross,if_pos hn] using (noise_cross_initial_square_moment F w v hv hw hvar (n-j+i) n (he n hn)).le
    · simp only [delayedNoiseCross,if_neg hn,Pi.zero_apply,abs_zero,Real.zero_rpow (by norm_num : (2:ℝ)≠0),ENNReal.ofReal_zero]
      filter_upwards [positive_moment_const (F 0) μ (F.le 0) 0] with ω h0
      rw [h0]
      exact zero_le _
end Paper002.Moment.BurstWindow
