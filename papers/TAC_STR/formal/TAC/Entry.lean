import TAC.Contradiction
import LegacyPaper002.ClassicalLS
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Paper002 Filter Asymptotics
namespace TAC

-- main.tex 274. The choice of j is made only after restricting to the good time scales.
theorem quiet_index (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) (hn : 0 < n)
    (A : ℝ) (ha : 0 < A) (h : 1 + ∑ j ∈ Finset.range (4*n), f j ≤ A*n) :
    ∃ j ∈ Finset.Ico (2*n) (4*n), f j ≤ A := by
  have hsub : Finset.Ico (2*n) (4*n) ⊆ Finset.range (4*n) :=
    fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  refine Finset.exists_le_of_sum_le (g := fun _ => A)
    (Finset.nonempty_Ico.mpr (by omega)) ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hf i)).trans ?_
  rw [Finset.sum_const, Nat.card_Ico, show 4*n-2*n = 2*n by omega,nsmul_eq_mul]
  push_cast
  nlinarith [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) n)]

-- main.tex 274–281. A generic deterministic consequence of eventual entry failure.
theorem late_bounds (R r V W L H f D : ℕ → ℝ)
    (hr : Monotone r) (hL : Monotone L) (hf : ∀ i, 0 ≤ f i)
    (hs : ∀ j, r j = 1 + ∑ i ∈ Finset.range j, f i)
    (hH : ∀ i, 0 ≤ H i)
    (hR : ∀ n, R n ≤ (1+H n)*W n)
    (c : ℝ) (hc : 0 < c)
    (hfail : ∀ᶠ j in atTop, c*L j ≤ 1+V j+f j+D j)
    (hls : (V+W+D) =O[atTop] (fun n => Real.log (Real.exp 1+r n)))
    (hV : ∀ n, 0 ≤ V n) (hW : ∀ n, 0 ≤ W n) (hD : ∀ n, 0 ≤ D n)
    (A : ℝ) (ha : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, r (4*n) ≤ A*n →
      L (2*n) ≤ B*Real.log n ∧ R n ≤ (1+H n)*(B*Real.log n) := by
  obtain ⟨K,hK,hk⟩ := hls.exists_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hfail.and hk.bound)
  let C := Real.log (Real.exp 1+A)+1
  have hlog : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hC : 0 < C := by unfold C; linarith [Real.log_nonneg (show 1 ≤ Real.exp 1+A by linarith)]
  refine ⟨max ((1+A+K*C)/c) (K*C),lt_max_of_lt_right (by positivity),?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (Real.exp 1))]
    with n hn hn1 he
  intro h
  have hln : 1 ≤ Real.log (n:ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hln0 : 0 ≤ Real.log (n:ℝ) := by linarith
  have hl (j : ℕ) (hj : N ≤ j) (hj' : j ≤ 4*n) :
      V j + W j + D j ≤ K*C*Real.log n := by
    have hj0 : 0 ≤ r j := by rw [hs]; exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hf i)
    have hh := (hN j hj).2
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ Real.exp 1+r j))] at hh
    refine (le_abs_self _).trans (hh.trans ?_)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK.le
    have hbound : Real.exp 1+r j ≤ (Real.exp 1+A)*n := by
      nlinarith [(hr hj').trans h, mul_le_mul_of_nonneg_left (hlog.trans he) (Real.exp_pos 1).le]
    refine (Real.log_le_log (by positivity) hbound).trans ?_
    rw [Real.log_mul (by positivity) (by positivity)]
    unfold C
    nlinarith [mul_le_mul_of_nonneg_left hln
      (Real.log_nonneg (show 1 ≤ Real.exp 1+A by linarith))]
  obtain ⟨j,hj,hf'⟩ := quiet_index f hf n hn1 A ha (by rw [← hs]; exact h)
  obtain ⟨hlj,huj⟩ := Finset.mem_Ico.mp hj
  have hjN : N ≤ j := by omega
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hln0)
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    nlinarith [(hN j hjN).1,hl j hjN huj.le,hW j,mul_le_mul_of_nonneg_left (hL hlj) hc.le,
      mul_le_mul_of_nonneg_left hln ha.le]
  · refine (hR n).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [hH n]))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hln0)
    linarith [hl n hn (by omega),hV n,hD n]
end TAC

namespace TAC
open MeasureTheory
open scoped ProbabilityTheory
-- main.tex 261–282. Abstract probabilistic assembly, with all analytical inputs visible.
theorem ae_rate {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m)
    (R r V W L H f D : Ω → ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hmeas : MeasurableSet[⨆ n, F n] {ω | R ω =o[atTop] logSq})
    (hentry : ∀ n, ∀ᵐ ω ∂μ, 1+V ω n+f ω n+D ω n ≤ c*L ω n →
      1/2 ≤ μ[({x | R x =o[atTop] logSq}.indicator (fun _ => (1:ℝ))) | F n] ω)
    (hsmall : ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ n ≥ N, R ω n ≤ (n:ℝ)/4)
    (hno : ∀ᵐ ω ∂μ, ∀ A B C : ℝ, 0 < A → 0 < B → 0 < C →
      ∀ᶠ n : ℕ in atTop, r ω (2*n) ≤ A*n → L ω (2*n) ≤ B*Real.log n → C*H ω n < Real.log n)
    (hbasic : ∀ᵐ ω ∂μ, Monotone (R ω) ∧ (∀ n, 0 ≤ R ω n) ∧ Monotone (r ω) ∧ Monotone (L ω) ∧
      (∀ i, 0 ≤ f ω i) ∧ (∀ j, r ω j = 1 + ∑ i ∈ Finset.range j, f ω i) ∧
      (∀ n, 0 ≤ H ω n) ∧ (∀ n, R ω n ≤ (1+H ω n)*W ω n) ∧
      (∀ n, 0 ≤ V ω n) ∧ (∀ n, 0 ≤ W ω n) ∧ (∀ n, 0 ≤ D ω n))
    (hg : ∀ᵐ ω ∂μ, r ω =O[atTop] (fun n => (n:ℝ)+R ω n))
    (hls : ∀ᵐ ω ∂μ, (V ω+W ω+D ω) =O[atTop] (fun n => Real.log (Real.exp 1+r ω n))) :
    ∀ᵐ ω ∂μ, R ω =o[atTop] logSq := by
  have hlev := levy_excludes_entry μ F _ hmeas
    (fun n => {ω | 1+V ω n+f ω n+D ω n ≤ c*L ω n}) hentry
  filter_upwards [hlev,hsmall,hno,hbasic,hg,hls] with ω hl hs hn hb he hlog
  obtain ⟨hm,hR,hr,hL,hf,hf',hH,hRW,hV,hW,hD⟩ := hb
  apply path_rate (R ω) (r ω) (L ω) (H ω) hm hR hs _ hr hn
  · intro h A ha
    apply late_bounds _ _ _ _ _ _ _ _ hr hL hf hf' hH hRW c hc _ hlog hV hW hD A ha
    filter_upwards [hl h] with n h' using (not_le.mp h').le
  · obtain ⟨K,hK,h⟩ := he.exists_pos
    refine ⟨K,hK,?_⟩
    filter_upwards [h.bound] with n h'
    rw [Real.norm_of_nonneg (add_nonneg (Nat.cast_nonneg n) (hR n))] at h'
    exact (le_abs_self _).trans h'
end TAC

namespace TAC
open MeasureTheory
open scoped Topology
-- main.tex 266–272. The denominator also vanishes at n=1.
theorem rate_measurable {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration ℕ m)
    (e : ℕ → Ω → ℝ) (he : ∀ n, Measurable[F n] (e n)) :
    MeasurableSet[⨆ n, F n] {ω | (fun n => ∑ j ∈ Finset.range n, e j ω ^ 2) =o[atTop] logSq} := by
  letI : MeasurableSpace Ω := ⨆ n, F n
  have hR (n : ℕ) : Measurable (fun ω => ∑ j ∈ Finset.range n, e j ω ^ 2) :=
    Finset.measurable_fun_sum _ fun i _ =>
      ((he i).mono (le_iSup (fun n => (F n : MeasurableSpace Ω)) i) le_rfl).pow_const 2
  have hset := measurableSet_tendsto (l := atTop) (𝓝 (0:ℝ)) (fun n => (hR n).div_const (logSq n))
  convert hset using 1
  ext ω
  apply isLittleO_iff_tendsto'
  filter_upwards [logSq_diverges.eventually (eventually_ge_atTop 1)] with n hn
  intro hz
  linarith
end TAC
