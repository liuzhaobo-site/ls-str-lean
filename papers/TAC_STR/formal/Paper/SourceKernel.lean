import Paper.B2StableInverse

set_option autoImplicit false
namespace GramCov.SourceWeak
open Polynomial Metric Set
open scoped BigOperators Topology NNReal ENNReal

/-- A complex analytic series real on the real interval has genuinely real scalar coefficients. -/
theorem real_on_real_series_coefficients (f : ℂ → ℂ) (R : ℝ≥0)
    (p : FormalMultilinearSeries ℂ ℂ ℂ) (hR : 1<(R:ℝ))
    (hp : HasFPowerSeriesOnBall f p 0 R)
    (hf : ∀ x : ℝ,|x|<1 → (f (x:ℂ)).im=0) :
    ∀ n : ℕ,(p n (fun _=>1)).im=0 := by
  let d : ℕ → ℝ:=fun n=>(p n (fun _=>1)).im
  have hsum (x : ℝ) (hx : |x|<1) : HasSum (fun n : ℕ=>x^n*d n) 0 := by
    have hz : (x:ℂ)∈EMetric.ball (0:ℂ) (R:ℝ≥0∞) := by
      rw [Metric.emetric_ball_nnreal]
      simpa only [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hx.trans hR
    have hh:=Complex.hasSum_im (hp.hasSum hz)
    rw [zero_add,hf x hx] at hh
    convert hh using 1
    funext n
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    change x^n*d n=(((x:ℂ)^n)*(p n (fun _=>1))).im
    rw [←Complex.ofReal_pow]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,d]
  have hzero : HasFPowerSeriesAt (fun _ : ℝ=>(0:ℝ))
      (FormalMultilinearSeries.ofScalars ℝ d) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1)] with x hx
    have hx' : |x|<1 := by simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs] using hx
    simpa only [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul] using hsum x hx'
  have heq:=hzero.eq_formalMultilinearSeries (hasFPowerSeriesAt_const (c:=(0:ℝ)))
  intro n
  have he:=congrArg (fun ps : FormalMultilinearSeries ℝ ℝ ℝ=>ps.coeff n) heq
  simp only [FormalMultilinearSeries.coeff_ofScalars] at he
  cases n with
  | zero => simpa only [d] using he
  | succ n => simpa only [d] using he

/-- The actual real rational transfer has a geometric real impulse and a genuine sum identity on the full unit circle. -/
theorem minimum_phase_rational_real_kernel (P B : ℝ[X])
    (hB : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0) :
    ∃ c : ℕ → ℝ,Summable (fun n : ℕ=>|c n|) ∧
      (∃ a C : ℝ,0<a ∧ a<1 ∧ 0<C ∧ ∀ n : ℕ,|c n|≤C*a^n) ∧
      ∀ z : ℂ,‖z‖≤1 → HasSum (fun n : ℕ=>(c n:ℂ)*z^n)
        (Polynomial.aeval z P/Polynomial.aeval z B) := by
  obtain ⟨R,hR,hzero⟩:=minimum_phase_larger_disk B hB
  let Rn : ℝ≥0:=⟨R,by linarith⟩
  let f : ℂ → ℂ:=fun z=>Polynomial.aeval z P/Polynomial.aeval z B
  have hd : DifferentiableOn ℂ f (closedBall 0 (Rn:ℝ)) :=
    P.differentiableOn_aeval.div B.differentiableOn_aeval
      (fun z hz=>hzero z (by simpa only [mem_closedBall,dist_zero_right] using hz))
  let ps:=cauchyPowerSeries f 0 Rn
  have hp : HasFPowerSeriesOnBall f ps 0 Rn:=hd.hasFPowerSeriesOnBall (by exact_mod_cast (show 0<R by linarith))
  have him : ∀ n : ℕ,(ps n (fun _=>1)).im=0 := by
    apply real_on_real_series_coefficients f Rn ps hR hp
    intro x hx
    dsimp only [f]
    have hP : Polynomial.aeval (x:ℂ) P=((P.eval x:ℝ):ℂ):=
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A:=ℂ) x P
    have hB' : Polynomial.aeval (x:ℂ) B=((B.eval x:ℝ):ℂ):=
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A:=ℂ) x B
    rw [hP,hB',←Complex.ofReal_div]
    exact Complex.ofReal_im _
  let c : ℕ → ℝ:=fun n=>(ps n (fun _=>1)).re
  have hcoeff (n : ℕ) : (c n:ℂ)=ps n (fun _=>1) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using (him n).symm
  have hrad : (1:ℝ≥0∞)<ps.radius:=lt_of_lt_of_le (by exact_mod_cast hR) hp.r_le
  have hs : Summable (fun n : ℕ=>‖ps n‖) := by
    simpa only [NNReal.coe_one,one_pow,mul_one] using ps.summable_norm_mul_pow (r:=1) hrad
  have hbound (n : ℕ) : |c n|≤‖ps n‖ :=
    (Complex.abs_re_le_norm _).trans (by simpa using (ps n).le_opNorm (fun _=>(1:ℂ)))
  obtain ⟨a,ha,C,hC,hgeom⟩:=ps.norm_mul_pow_le_mul_pow_of_lt_radius (r:=1) hrad
  refine ⟨c,Summable.of_nonneg_of_le (fun n=>abs_nonneg _) hbound hs,
    ⟨a,C,ha.1,ha.2,hC,fun n=>(hbound n).trans (by simpa using hgeom n)⟩,?_⟩
  intro z hz
  have hz' : z∈EMetric.ball (0:ℂ) (Rn:ℝ≥0∞) := by
    rw [Metric.emetric_ball_nnreal]
    simpa only [mem_ball,dist_zero_right] using hz.trans_lt hR
  have hh:=hp.hasSum hz'
  rw [zero_add] at hh
  convert hh using 1
  funext n
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]
  change (c n:ℂ)*z^n=z^n*(ps n (fun _=>1))
  rw [←hcoeff]
  ring

/-- The analytic impulse solves the true denominator recurrence, rather than a postulated convolution identity. -/
theorem rational_kernel_recurrence (P B : ℝ[X]) (c : ℕ → ℝ)
    (hc : Summable (fun n : ℕ=>|c n|))
    (hB : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0)
    (hseries : ∀ z : ℂ,‖z‖≤1 → HasSum (fun n : ℕ=>(c n:ℂ)*z^n)
      (Polynomial.aeval z P/Polynomial.aeval z B)) :
    ∀ n : ℕ,(∑ k∈Finset.range (n+1),B.coeff k*c (n-k))=P.coeff n := by
  let d : ℕ → ℝ:=fun n=>∑ k∈Finset.range (n+1),B.coeff k*c (n-k)
  have hsreal (x : ℝ) (hx : |x|<1) : HasSum (fun n : ℕ=>c n*x^n) (P.eval x/B.eval x) := by
    have hz : ‖(x:ℂ)‖≤1 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hx.le
    have hh:=Complex.hasSum_re (hseries (x:ℂ) hz)
    have hP : Polynomial.aeval (x:ℂ) P=((P.eval x:ℝ):ℂ):=
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A:=ℂ) x P
    have hB' : Polynomial.aeval (x:ℂ) B=((B.eval x:ℝ):ℂ):=
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A:=ℂ) x B
    rw [hP,hB',←Complex.ofReal_div] at hh
    simpa only [←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re] using hh
  have hsum (x : ℝ) (hx : |x|<1) : HasSum (fun n : ℕ=>x^n*d n) (P.eval x) := by
    have hf : Summable (fun n : ℕ=>‖B.coeff n*x^n‖) := by
      apply summable_of_ne_finset_zero (s:=Finset.range (B.natDegree+1))
      intro n hn
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
        simp only [Finset.mem_range,not_lt] at hn; omega),zero_mul,norm_zero]
    have hg : Summable (fun n : ℕ=>‖c n*x^n‖) := by
      apply Summable.of_nonneg_of_le (fun n=>norm_nonneg _) _ hc
      intro n
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx.le)
    have hs:=hasSum_sum_range_mul_of_summable_norm hf hg
    have hb : B.eval x≠0 := by
      intro he
      apply hB (x:ℂ) (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hx.le)
      have hev : Polynomial.aeval (x:ℂ) B=((B.eval x:ℝ):ℂ):=
        Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A:=ℂ) x B
      rw [hev,he,Complex.ofReal_zero]
    rw [(polynomial_eval_hasSum B x).tsum_eq,(hsreal x hx).tsum_eq,
      mul_div_cancel₀ _ hb] at hs
    convert hs using 1
    funext n
    simp only [d,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [mul_mul_mul_comm,_root_.pow_mul_pow_sub x (by exact Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    ring
  have hd : HasFPowerSeriesAt P.eval (FormalMultilinearSeries.ofScalars ℝ d) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1)] with x hx
    have hx' : |x|<1 := by simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs] using hx
    simpa only [zero_add,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul] using hsum x hx'
  have hP : HasFPowerSeriesAt P.eval (FormalMultilinearSeries.ofScalars ℝ P.coeff) 0 := by
    rw [hasFPowerSeriesAt_iff]
    apply Filter.Eventually.of_forall
    intro x
    simpa only [zero_add,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,mul_comm] using polynomial_eval_hasSum P x
  have heq:=hd.eq_formalMultilinearSeries hP
  intro n
  have he:=congrArg (fun ps : FormalMultilinearSeries ℝ ℝ ℝ=>ps.coeff n) heq
  simpa only [FormalMultilinearSeries.coeff_ofScalars,d] using he

theorem rational_kernel_formal_series (P B : ℝ[X]) (c : ℕ → ℝ)
    (hc : Summable (fun n : ℕ=>|c n|))
    (hB : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0)
    (hseries : ∀ z : ℂ,‖z‖≤1 → HasSum (fun n : ℕ=>(c n:ℂ)*z^n)
      (Polynomial.aeval z P/Polynomial.aeval z B)) :
    (B : PowerSeries ℝ)*PowerSeries.mk c=(P : PowerSeries ℝ) := by
  ext n
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simpa only [Polynomial.coeff_coe,PowerSeries.coeff_mk] using
    rational_kernel_recurrence P B c hc hB hseries n

end GramCov.SourceWeak
