import Paper.B2Geometry
import Paper.B2StableCoordinates
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Trunc

set_option autoImplicit false
namespace GramCov.SourceWeak
open Polynomial Metric Set
open scoped BigOperators Topology NNReal ENNReal

/-- The actual minimum-phase source denominator remains nonzero on a disk strictly larger than one. -/
theorem minimum_phase_larger_disk (B : ℝ[X])
    (hB : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0) :
    ∃ R : ℝ,1<R ∧ ∀ z : ℂ,‖z‖≤R → Polynomial.aeval z B≠0 := by
  have hf : Continuous (fun z : ℂ => Polynomial.aeval z B) :=
    B.differentiable_aeval.continuous
  have ho : IsOpen {z : ℂ | Polynomial.aeval z B≠0} := isOpen_ne.preimage hf
  have hi : closedBall (0:ℂ) 1⊆{z : ℂ | Polynomial.aeval z B≠0} := by
    intro z hz
    exact hB z (by simpa only [mem_closedBall,dist_zero_right] using hz)
  obtain ⟨ε,hε,hth⟩ := (isCompact_closedBall (0:ℂ) 1).exists_cthickening_subset_open ho hi
  rw [cthickening_closedBall hε.le (by norm_num) (0:ℂ)] at hth
  refine ⟨ε+1,by linarith,?_⟩
  intro z hz
  exact hth (by simpa only [mem_closedBall,dist_zero_right] using hz)

/-- Both source factors inherit minimum phase from B=DBc; source A,B coprimeness is not required. -/
theorem factored_minimum_phase (B D Bc : ℝ[X]) (hFB : B=D*Bc)
    (hB : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0) :
    (∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z D≠0) ∧
      (∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z Bc≠0) := by
  constructor
  · intro z hz hd
    apply hB z hz
    rw [hFB,map_mul,hd,zero_mul]
  · intro z hz hd
    apply hB z hz
    rw [hFB,map_mul,hd,mul_zero]

/-- An actual analytic inverse series with geometric, hence absolute-summable, scalar coefficients. -/
theorem minimum_phase_inverse_series (B : ℝ[X])
    (hB : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0) :
    ∃ R : ℝ≥0,∃ p : FormalMultilinearSeries ℂ ℂ ℂ,
      1<(R:ℝ) ∧
      HasFPowerSeriesOnBall (fun z : ℂ => (Polynomial.aeval z B)⁻¹) p 0 R ∧
      p 0 (fun _ => 1)=((B.coeff 0:ℝ):ℂ)⁻¹ ∧
      Summable (fun n : ℕ => ‖p n (fun _ => 1)‖) ∧
      ∃ a C : ℝ,0<a ∧ a<1 ∧ 0<C ∧ ∀ n : ℕ,‖p n (fun _ => 1)‖≤C*a^n := by
  obtain ⟨R,hR,hzero⟩ := minimum_phase_larger_disk B hB
  let Rn : ℝ≥0 := ⟨R,by linarith⟩
  let f : ℂ → ℂ := fun z => (Polynomial.aeval z B)⁻¹
  have hd : DifferentiableOn ℂ f (closedBall 0 (Rn:ℝ)) := by
    apply B.differentiableOn_aeval.inv
    intro z hz
    exact hzero z (by simpa only [mem_closedBall,dist_zero_right] using hz)
  have hr : 0<Rn := by exact_mod_cast (show 0<R by linarith)
  let p := cauchyPowerSeries f 0 Rn
  have hp : HasFPowerSeriesOnBall f p 0 Rn := hd.hasFPowerSeriesOnBall hr
  have hrad : (1:ℝ≥0∞)<p.radius := lt_of_lt_of_le (by exact_mod_cast hR) hp.r_le
  have hsum : Summable (fun n : ℕ => ‖p n‖) := by
    simpa only [NNReal.coe_one,one_pow,mul_one] using p.summable_norm_mul_pow (r:=1) hrad
  have hcoeff (n : ℕ) : ‖p n (fun _ => 1)‖≤‖p n‖ := by
    simpa using (p n).le_opNorm (fun _ => (1:ℂ))
  have hs : Summable (fun n : ℕ => ‖p n (fun _ => 1)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hcoeff hsum
  obtain ⟨a,ha,C,hC,hbound⟩ := p.norm_mul_pow_le_mul_pow_of_lt_radius (r:=1) hrad
  have hbound' (n : ℕ) : ‖p n (fun _ => 1)‖≤C*a^n :=
    (hcoeff n).trans (by simpa only [NNReal.coe_one,one_pow,mul_one] using hbound n)
  refine ⟨Rn,p,hR,hp,?_,hs,a,C,ha.1,ha.2,hC,hbound'⟩
  simpa only [f,← Polynomial.coeff_zero_eq_aeval_zero'] using hp.coeff_zero (fun _ => (1:ℂ))


/-- A real causal impulse sequence for the actual inverse denominator, with a genuine sum identity. -/
theorem minimum_phase_real_inverse_series (B : ℝ[X])
    (hB : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0) :
    ∃ R : ℝ,∃ c : ℕ → ℝ,1<R ∧ c 0=(B.coeff 0)⁻¹ ∧
      Summable (fun n : ℕ => |c n|) ∧
      (∃ a C : ℝ,0<a ∧ a<1 ∧ 0<C ∧ ∀ n : ℕ,|c n|≤C*a^n) ∧
      ∀ x : ℝ,|x|<R → HasSum (fun n : ℕ => c n*x^n) (B.eval x)⁻¹ := by
  obtain ⟨R,p,hR,hp,h0,hs,a,C,ha,ha1,hC,hbound⟩ := minimum_phase_inverse_series B hB
  let c : ℕ → ℝ := fun n => (p n (fun _ => 1)).re
  have hc (n : ℕ) : |c n|≤‖p n (fun _ => 1)‖ := Complex.abs_re_le_norm _
  refine ⟨R,c,hR,?_,Summable.of_nonneg_of_le (fun n => abs_nonneg _) hc hs,
    ⟨a,C,ha,ha1,hC,fun n => (hc n).trans (hbound n)⟩,?_⟩
  · simpa only [c,← Complex.ofReal_inv,Complex.ofReal_re] using congrArg Complex.re h0
  · intro x hx
    have hz : (x:ℂ)∈EMetric.ball (0:ℂ) (R:ℝ≥0∞) := by
      rw [Metric.emetric_ball_nnreal]
      simpa only [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hx
    have hh := Complex.hasSum_re (hp.hasSum hz)
    have hev : Polynomial.aeval (x:ℂ) B=((B.eval x:ℝ):ℂ) :=
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A:=ℂ) x B
    rw [zero_add,hev,← Complex.ofReal_inv] at hh
    have hterm (n : ℕ) : (p n (fun _ => (x:ℂ))).re=c n*x^n := by
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]
      change (((x:ℂ)^n)*(p n (fun _ => 1))).re=c n*x^n
      rw [← Complex.ofReal_pow]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      dsimp only [c]
      ring
    simp_rw [hterm] at hh
    simpa only [Complex.ofReal_re] using hh

/-- Finite polynomial evaluation is its genuine coefficient series. -/
theorem polynomial_eval_hasSum (B : ℝ[X]) (x : ℝ) :
    HasSum (fun n : ℕ => B.coeff n*x^n) (B.eval x) := by
  rw [Polynomial.eval_eq_sum_range]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
    simp only [Finset.mem_range,not_lt] at hn
    omega),zero_mul]

/-- Uniqueness of the analytic inverse forces the exact finite convolution recurrence. -/
theorem real_inverse_recurrence (B : ℝ[X]) (c : ℕ → ℝ)
    (hcabs : Summable (fun n : ℕ => |c n|))
    (hB : ∀ x : ℝ,|x|<1 → B.eval x≠0)
    (hc : ∀ x : ℝ,|x|<1 → HasSum (fun n : ℕ => c n*x^n) (B.eval x)⁻¹) :
    ∀ n : ℕ,(∑ k ∈ Finset.range (n+1), B.coeff k*c (n-k)) = if n=0 then 1 else 0 := by
  let d : ℕ → ℝ := fun n => ∑ k ∈ Finset.range (n+1),B.coeff k*c (n-k)
  have hsum (x : ℝ) (hx : |x|<1) : HasSum (fun n : ℕ => x^n*d n) 1 := by
    have hf : Summable (fun n : ℕ => ‖B.coeff n*x^n‖) := by
      apply summable_of_ne_finset_zero (s:=Finset.range (B.natDegree+1))
      intro n hn
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
        simp only [Finset.mem_range,not_lt] at hn
        omega),zero_mul,norm_zero]
    have hg : Summable (fun n : ℕ => ‖c n*x^n‖) := by
      apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ hcabs
      intro n
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx.le)
    have hs := hasSum_sum_range_mul_of_summable_norm hf hg
    rw [(polynomial_eval_hasSum B x).tsum_eq,(hc x hx).tsum_eq,mul_inv_cancel₀ (hB x hx)] at hs
    convert hs using 1
    funext n
    simp only [d,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k≤n := by have := Finset.mem_range.mp hk; omega
    have hxpow : x^n=x^k*x^(n-k) := by
      rw [← pow_add,Nat.add_sub_of_le hkn]
    rw [hxpow]
    ring
  have hp : HasFPowerSeriesAt (fun _ : ℝ => (1:ℝ))
      (FormalMultilinearSeries.ofScalars ℝ d) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1)] with x hx
    have hx' : |x|<1 := by simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs] using hx
    simpa only [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul] using hsum x hx'
  have heq := hp.eq_formalMultilinearSeries (hasFPowerSeriesAt_const (c:=(1:ℝ)))
  intro n
  have he := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p.coeff n) heq
  simp only [FormalMultilinearSeries.coeff_ofScalars] at he
  cases n with
  | zero =>
    change d 0=1 at he
    change d 0=if (0:ℕ)=0 then 1 else 0
    simpa only [ite_true] using he
  | succ n =>
    change d (n+1)=0 at he
    change d (n+1)=if n+1=0 then 1 else 0
    simpa only [Nat.succ_ne_zero,ite_false] using he

/-- The coefficient recurrence is an equality in the actual ring of formal power series. -/
theorem coefficient_inverse_series (B : ℝ[X]) (c : ℕ → ℝ)
    (hrec : ∀ n : ℕ,(∑ k ∈ Finset.range (n+1),B.coeff k*c (n-k))=
      if n=0 then 1 else 0) :
    (B : PowerSeries ℝ)*PowerSeries.mk c=1 := by
  ext n
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simpa only [Polynomial.coeff_coe,PowerSeries.coeff_mk,PowerSeries.coeff_one] using hrec n

/-- Source minimum phase constructs an absolutely summable geometric causal inverse, with no inverse-law premise. -/
theorem minimum_phase_causal_inverse (B : ℝ[X])
    (hB : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0) :
    ∃ c : ℕ → ℝ,c 0=(B.coeff 0)⁻¹ ∧ Summable (fun n : ℕ => |c n|) ∧
      (∃ a C : ℝ,0<a ∧ a<1 ∧ 0<C ∧ ∀ n : ℕ,|c n|≤C*a^n) ∧
      (B : PowerSeries ℝ)*PowerSeries.mk c=1 := by
  obtain ⟨R,c,hR,hc0,hcabs,hgeom,hseries⟩ := minimum_phase_real_inverse_series B hB
  refine ⟨c,hc0,hcabs,hgeom,coefficient_inverse_series B c ?_⟩
  apply real_inverse_recurrence B c hcabs
  · intro x hx hz
    have hnon := hB (x:ℂ) (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hx.le)
    apply hnon
    have hev : Polynomial.aeval (x:ℂ) B=((B.eval x:ℝ):ℂ) :=
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A:=ℂ) x B
    rw [hev,hz]
    exact Complex.ofReal_zero
  · intro x hx
    exact hseries x (hx.trans hR)

/-- The constructed causal inverse solves every forcing sequence in formal series. -/
theorem causal_inverse_forcing (B : ℝ[X]) (c : ℕ → ℝ)
    (hinv : (B : PowerSeries ℝ)*PowerSeries.mk c=1) (F : PowerSeries ℝ) :
    (B : PowerSeries ℝ)*(PowerSeries.mk c*F)=F := by
  rw [← mul_assoc,hinv,one_mul]

/-- Every finite forcing has a geometrically decaying response under a geometrically decaying kernel. -/
theorem finite_forcing_geometric (c : ℕ → ℝ) (E : ℝ[X]) (a C : ℝ)
    (ha : 0<a) (hC : 0≤C) (hc : ∀ n : ℕ,|c n|≤C*a^n) :
    ∀ n : ℕ,|PowerSeries.coeff n ((E : PowerSeries ℝ)*PowerSeries.mk c)|≤
      (C*(∑ k ∈ Finset.range (E.natDegree+1),|E.coeff k| *(a^k)⁻¹))*a^n := by
  intro n
  have hsum : (∑ k ∈ Finset.range (n+1),|E.coeff k| *(a^k)⁻¹)≤
      ∑ k ∈ Finset.range (E.natDegree+1),|E.coeff k| *(a^k)⁻¹ := by
    by_cases hn : n≤E.natDegree
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun k _ _ => mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (pow_nonneg ha.le _)))
    · apply le_of_eq
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k hk hkt
      have hdk : E.natDegree<k := by
        simp only [Finset.mem_range,not_lt] at hkt
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdk,abs_zero,zero_mul]
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe,PowerSeries.coeff_mk]
  calc
    |∑ k ∈ Finset.range (n+1),E.coeff k*c (n-k)|≤
        ∑ k ∈ Finset.range (n+1),|E.coeff k*c (n-k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n+1),C*a^n*(|E.coeff k| *(a^k)⁻¹) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      calc
        |E.coeff k| *|c (n-k)|≤|E.coeff k| *(C*a^(n-k)) :=
          mul_le_mul_of_nonneg_left (hc _) (abs_nonneg _)
        _ = C*a^n*(|E.coeff k| *(a^k)⁻¹) := by
          rw [pow_sub₀ a ha.ne' (by have := Finset.mem_range.mp hk; omega)]
          ring
    _ = C*a^n*(∑ k ∈ Finset.range (n+1),|E.coeff k| *(a^k)⁻¹) := (Finset.mul_sum _ _ _).symm
    _ ≤ C*a^n*(∑ k ∈ Finset.range (E.natDegree+1),|E.coeff k| *(a^k)⁻¹) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hC (pow_nonneg ha.le _))
    _ = _ := by ring

/-- The actual polynomial filter is its finite coefficient convolution on integer-time signals. -/
theorem polynomial_filter_coefficients (B : ℝ[X]) (f : Signal) (n : ℤ) :
    polynomialFilter B f n=∑ k ∈ Finset.range (B.natDegree+1),B.coeff k*f (n-(k:ℤ)) := by
  conv_lhs => rw [B.as_sum_range_C_mul_X_pow]
  simp only [polynomialFilter,map_sum,map_mul,Polynomial.aeval_C,Polynomial.aeval_X_pow,
    LinearMap.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  change B.coeff k*((backwardShift^k) f n)=_
  rw [backward_shift_power]

/-- A causal formal convolution can be written over the finite support of its polynomial factor. -/
theorem finite_polynomial_series_coefficient (B : ℝ[X]) (F : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n ((B : PowerSeries ℝ)*F)=
      ∑ k ∈ Finset.range (B.natDegree+1),if k≤n then B.coeff k*PowerSeries.coeff (n-k) F else 0 := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe]
  by_cases hn : B.natDegree≤n
  · calc
      (∑ k ∈ Finset.range (n+1),B.coeff k*PowerSeries.coeff (n-k) F)=
          ∑ k ∈ Finset.range (B.natDegree+1),B.coeff k*PowerSeries.coeff (n-k) F := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro k hk hkt
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
          simp only [Finset.mem_range,not_lt] at hkt
          omega),zero_mul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [if_pos (by have := Finset.mem_range.mp hk; omega)]
  · have hle : n≤B.natDegree := by omega
    calc
      (∑ k ∈ Finset.range (n+1),B.coeff k*PowerSeries.coeff (n-k) F)=
          ∑ k ∈ Finset.range (n+1),if k≤n then B.coeff k*PowerSeries.coeff (n-k) F else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [if_pos (by have := Finset.mem_range.mp hk; omega)]
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro k hk hkt
        rw [if_neg (by simp only [Finset.mem_range,not_lt] at hkt; omega)]

noncomputable def negativeHistory (f : Signal) : Signal := fun j => if j<0 then f j else 0
noncomputable def nonnegativeHistory (f : Signal) : Signal := fun j => if 0≤j then f j else 0

/-- No values from the negative history remain beyond the finite filter order. -/
theorem negative_history_filter_zero (B : ℝ[X]) (f : Signal) (n : ℕ)
    (hn : B.natDegree≤n) : polynomialFilter B (negativeHistory f) (n:ℤ)=0 := by
  rw [polynomial_filter_coefficients]
  apply Finset.sum_eq_zero
  intro k hk
  have hk' : k≤n := by have := Finset.mem_range.mp hk; omega
  simp only [negativeHistory]
  rw [if_neg (by omega),mul_zero]

/-- Zero extension of the nonnegative signal agrees exactly with causal formal convolution. -/
theorem nonnegative_history_filter (B : ℝ[X]) (f : Signal) (n : ℕ) :
    polynomialFilter B (nonnegativeHistory f) (n:ℤ)=
      PowerSeries.coeff n ((B : PowerSeries ℝ)*PowerSeries.mk (fun j : ℕ => f (j:ℤ))) := by
  rw [polynomial_filter_coefficients,finite_polynomial_series_coefficient]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [nonnegativeHistory,PowerSeries.coeff_mk]
  by_cases hkn : k≤n
  · rw [if_pos hkn,if_pos (by omega)]
    rw [Int.ofNat_sub hkn]
  · rw [if_neg hkn,if_neg (by omega),mul_zero]

noncomputable def initialHistoryPolynomial (B : ℝ[X]) (f : Signal) : ℝ[X] :=
  PowerSeries.trunc B.natDegree
    (PowerSeries.mk (fun n : ℕ => polynomialFilter B (negativeHistory f) (n:ℤ)))

/-- The initial correction is an actual finite polynomial, retaining the entire supplied negative history. -/
theorem initial_history_polynomial_coefficient (B : ℝ[X]) (f : Signal) (n : ℕ) :
    (initialHistoryPolynomial B f).coeff n=polynomialFilter B (negativeHistory f) (n:ℤ) := by
  rw [initialHistoryPolynomial,PowerSeries.coeff_trunc,PowerSeries.coeff_mk]
  split_ifs with hn
  · rfl
  · exact (negative_history_filter_zero B f n (by omega)).symm

/-- The actual integer-time filter includes a finite initial correction beside its causal convolution. -/
theorem full_history_filter (B : ℝ[X]) (f : Signal) (n : ℕ) :
    polynomialFilter B f (n:ℤ)=
      PowerSeries.coeff n ((B : PowerSeries ℝ)*PowerSeries.mk (fun j : ℕ => f (j:ℤ)))+
      (initialHistoryPolynomial B f).coeff n := by
  have hf : f=nonnegativeHistory f+negativeHistory f := by
    funext j
    simp only [Pi.add_apply,nonnegativeHistory,negativeHistory]
    by_cases hj : 0≤j
    · rw [if_pos hj,if_neg (by omega),add_zero]
    · rw [if_neg hj,if_pos (by omega),zero_add]
  conv_lhs => rw [hf]
  rw [LinearMap.map_add,Pi.add_apply,nonnegative_history_filter,initial_history_polynomial_coefficient]

/-- Stable inversion of the actual nonnegative-time equation includes the precise history correction. -/
theorem actual_causal_inverse_with_history (B : ℝ[X]) (c : ℕ → ℝ) (f g : Signal)
    (hinv : (B : PowerSeries ℝ)*PowerSeries.mk c=1)
    (heq : ∀ n : ℕ,polynomialFilter B f (n:ℤ)=g (n:ℤ)) :
    PowerSeries.mk (fun n : ℕ => f (n:ℤ))=
      PowerSeries.mk c*(PowerSeries.mk (fun n : ℕ => g (n:ℤ))-(initialHistoryPolynomial B f : PowerSeries ℝ)) := by
  have hseries : (B : PowerSeries ℝ)*PowerSeries.mk (fun n : ℕ => f (n:ℤ))=
      PowerSeries.mk (fun n : ℕ => g (n:ℤ))-(initialHistoryPolynomial B f : PowerSeries ℝ) := by
    ext n
    have hh := full_history_filter B f n
    rw [heq n] at hh
    simp only [map_sub,PowerSeries.coeff_mk,Polynomial.coeff_coe]
    exact eq_sub_of_add_eq hh.symm
  rw [← hseries,← mul_assoc,mul_comm (PowerSeries.mk c) (B:PowerSeries ℝ),hinv,one_mul]

/-- A residual supported only in the past contributes exactly its finite history polynomial. -/
theorem past_residual_filter (N : ℝ[X]) (r : Signal)
    (hr : ∀ n : ℕ,r (n:ℤ)=0) (n : ℕ) :
    polynomialFilter N r (n:ℤ)=(initialHistoryPolynomial N r).coeff n := by
  have hz : PowerSeries.mk (fun j : ℕ => r (j:ℤ))=(0:PowerSeries ℝ) := by
    ext j
    simp only [PowerSeries.coeff_mk,map_zero,hr]
  rw [full_history_filter,hz,mul_zero,map_zero,zero_add]

/-- Real finite histories give an explicit polynomial correction to a rational signal transfer. -/
theorem rational_transfer_with_history (B P N : ℝ[X]) (c : ℕ → ℝ) (f q w r : Signal)
    (hinv : (B : PowerSeries ℝ)*PowerSeries.mk c=1)
    (hr : ∀ n : ℕ,r (n:ℤ)=0)
    (heq : ∀ n : ℕ,polynomialFilter B f (n:ℤ)=
      polynomialFilter P q (n:ℤ)-polynomialFilter N w (n:ℤ)-polynomialFilter N r (n:ℤ)) :
    ∃ E : ℝ[X],PowerSeries.mk (fun n : ℕ => f (n:ℤ))=
      PowerSeries.mk c*((P : PowerSeries ℝ)*PowerSeries.mk (fun n : ℕ => q (n:ℤ))-
        (N : PowerSeries ℝ)*PowerSeries.mk (fun n : ℕ => w (n:ℤ))+(E : PowerSeries ℝ)) := by
  let E : ℝ[X] := initialHistoryPolynomial P q-initialHistoryPolynomial N w-
    initialHistoryPolynomial N r-initialHistoryPolynomial B f
  refine ⟨E,?_⟩
  have hh : (B : PowerSeries ℝ)*PowerSeries.mk (fun n : ℕ => f (n:ℤ))=
      (P : PowerSeries ℝ)*PowerSeries.mk (fun n : ℕ => q (n:ℤ))-
        (N : PowerSeries ℝ)*PowerSeries.mk (fun n : ℕ => w (n:ℤ))+(E : PowerSeries ℝ) := by
    ext n
    have hp := full_history_filter P q n
    have hn := full_history_filter N w n
    have hb := full_history_filter B f n
    have hh := heq n
    rw [past_residual_filter N r hr n,hp,hn,hb] at hh
    simp only [map_add,map_sub,Polynomial.coeff_coe,E,Polynomial.coeff_sub]
    linarith
  rw [← hh,← mul_assoc,mul_comm (PowerSeries.mk c) (B:PowerSeries ℝ),hinv,one_mul]

/-- Minimum phase, without further stability premises, gives the actual stable transfer and an exponential finite-history term. -/
theorem minimum_phase_transfer_with_history (B P N : ℝ[X]) (f q w r : Signal)
    (hB : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0)
    (hr : ∀ n : ℕ,r (n:ℤ)=0)
    (heq : ∀ n : ℕ,polynomialFilter B f (n:ℤ)=
      polynomialFilter P q (n:ℤ)-polynomialFilter N w (n:ℤ)-polynomialFilter N r (n:ℤ)) :
    ∃ c : ℕ → ℝ,∃ E : ℝ[X],∃ a C : ℝ,0<a ∧ a<1 ∧ 0≤C ∧
      Summable (fun n : ℕ => |c n|) ∧
      (B : PowerSeries ℝ)*PowerSeries.mk c=1 ∧
      PowerSeries.mk (fun n : ℕ => f (n:ℤ))=
        PowerSeries.mk c*((P : PowerSeries ℝ)*PowerSeries.mk (fun n : ℕ => q (n:ℤ))-
          (N : PowerSeries ℝ)*PowerSeries.mk (fun n : ℕ => w (n:ℤ))+(E : PowerSeries ℝ)) ∧
      ∀ n : ℕ,|PowerSeries.coeff n (PowerSeries.mk c*(E : PowerSeries ℝ))|≤C*a^n := by
  obtain ⟨c,hc0,hcs,hgeom,hinv⟩ := minimum_phase_causal_inverse B hB
  obtain ⟨a,C,ha,ha1,hC,hc⟩ := hgeom
  obtain ⟨E,hE⟩ := rational_transfer_with_history B P N c f q w r hinv hr heq
  let K : ℝ := C*(∑ k ∈ Finset.range (E.natDegree+1),|E.coeff k| * (a^k)⁻¹)
  refine ⟨c,E,a,K,ha,ha1,?_,hcs,hinv,hE,?_⟩
  · exact mul_nonneg hC.le (Finset.sum_nonneg (fun k _ =>
      mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (pow_nonneg ha.le _))))
  · intro n
    rw [mul_comm]
    exact finite_forcing_geometric c E a C ha hC.le hc n

/-- Source strong projection has a genuine Bc-inverse transfer and exponentially decaying finite history. -/
theorem source_strong_stable_transfer (p q m k : ℕ) (D Ac Bc B : ℝ[X])
    (hFB : B=D*Bc) (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (Y U w : Signal) (β : Fin m → ℝ)
    (hplant : ∀ n : ℕ,polynomialFilter (1+D*Ac) Y (n:ℤ)=
      polynomialFilter (D*Bc) U (n:ℤ)+w (n:ℤ)) :
    ∃ c : ℕ → ℝ,∃ E : ℝ[X],∃ a C : ℝ,0<a ∧ a<1 ∧ 0≤C ∧
      Summable (fun n : ℕ => |c n|) ∧
      (Bc : PowerSeries ℝ)*PowerSeries.mk c=1 ∧
      PowerSeries.mk (fun n : ℕ => signedParameterEquiv p q (S β) ⬝ᵥsignalRegressor p q Y U (n:ℤ))=
        PowerSeries.mk c*((((Polynomial.ofFn q (S β).2-D*(X*Polynomial.ofFn m β)) : ℝ[X]) : PowerSeries ℝ)*
            PowerSeries.mk (fun n : ℕ => (polynomialFilter Bc U-polynomialFilter Ac Y) (n:ℤ))-
          ((X*Polynomial.ofFn m β : ℝ[X]) : PowerSeries ℝ)*PowerSeries.mk (fun n : ℕ => w (n:ℤ))+
            (E : PowerSeries ℝ)) ∧
      ∀ n : ℕ,|PowerSeries.coeff n (PowerSeries.mk c*(E : PowerSeries ℝ))|≤C*a^n := by
  have hBc := (factored_minimum_phase B D Bc hFB hmin).2
  apply minimum_phase_transfer_with_history Bc
    (Polynomial.ofFn q (S β).2-D*(X*Polynomial.ofFn m β)) (X*Polynomial.ofFn m β)
    (fun n => signedParameterEquiv p q (S β) ⬝ᵥsignalRegressor p q Y U n)
    (polynomialFilter Bc U-polynomialFilter Ac Y) w (plantHistoryResidual D Ac Bc Y U w) hBc
  · intro n
    exact history_residual_zero_at D Ac Bc Y U w (n:ℤ) (hplant n)
  · intro n
    exact congrFun (canonical_strong_filter_with_history p q m k D Ac Bc hAc hA hB hsize S hS Y U w β) (n:ℤ)

end GramCov.SourceWeak
