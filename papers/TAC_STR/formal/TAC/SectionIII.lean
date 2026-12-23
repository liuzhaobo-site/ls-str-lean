import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace TAC
open MeasureTheory Filter Asymptotics
open scoped ProbabilityTheory Topology
noncomputable def logSq (n : ℕ) := Real.log (n:ℝ) ^ 2

-- main.tex 137–142, 281.
theorem logSq_sublinear : logSq =o[atTop] (fun n : ℕ => (n:ℝ)) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ)<1 by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def, Real.rpow_two, logSq] using h

theorem logSq_diverges : Tendsto logSq atTop atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

-- main.tex 272.
theorem levy_excludes_entry {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (E : Set Ω)
    (hE : MeasurableSet[⨆ n, F n] E) (entry : ℕ → Set Ω)
    (hloc : ∀ n, ∀ᵐ ω ∂μ, ω ∈ entry n →
      1/2 ≤ μ[E.indicator (fun _ => (1:ℝ)) | F n] ω) :
    ∀ᵐ ω ∂μ, ω ∉ E → ∀ᶠ n in atTop, ω ∉ entry n := by
  have hi := (integrable_const (μ := μ) (1:ℝ)).indicator
    ((show (⨆ n, F n) ≤ m from iSup_le fun n => F.le n) E hE)
  have ht := hi.tendsto_ae_condExp (ℱ := F) (stronglyMeasurable_const.indicator hE)
  filter_upwards [ht, ae_all_iff.mpr hloc] with ω h hω
  intro hn
  rw [Set.indicator_of_notMem hn] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn'
  exact fun he => (not_lt_of_ge (hω n he)) hn'

-- main.tex 216–222. Algebra before finite-window restriction.
theorem direction_elimination {K : Type*} [CommRing K] (A B Da Db Va Vb y u w : K)
    (h : A*y = B*u + w) :
    (A*Db-B*Da)*(Vb*u-Va*y) - (A*Vb-B*Va)*(Db*u-Da*y) =
      (Da*Vb-Db*Va)*w := by
  rw [show w = A*y-B*u by rw [h]; ring]
  ring

-- main.tex 254–258.
theorem circle_contradiction {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (f g : ℕ → ℂ → ℂ) (hf : ∀ n, Differentiable ℂ (f n))
    (h0 : ∀ n, f n 0 = 1)
    (hg : ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ = r → c ≤ ‖g n z‖)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ = r →
      ‖g n z * f n z‖ ≤ ε) : False := by
  obtain ⟨n,hg',hs'⟩ := (hg.and (hs (c/2) (by linarith))).exists
  have h : ‖f n 0‖ ≤ 1/2 := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le
      (Metric.isBounded_ball (x := (0:ℂ)) (r := r)) (hf n).diffContOnCl
    · rw [frontier_ball _ hr.ne']
      intro z hz
      have he : ‖z‖ = r := by simpa [Metric.mem_sphere] using hz
      have hh := hs' z he
      rw [norm_mul] at hh
      apply le_of_mul_le_mul_left _ hc
      nlinarith [mul_le_mul_of_nonneg_right (hg' z he) (norm_nonneg (f n z))]
    · exact subset_closure (Metric.mem_ball_self hr)
  rw [h0, norm_one] at h
  norm_num at h

-- main.tex 266–270.
theorem dilation (R : ℕ → ℝ) (hm : Monotone R)
    (hl : ∀ N : ℕ, ∃ n ≥ N, R n ≤ (n:ℝ)/4)
    (T : ℕ) (hp : 0 < T) (c : ℝ) (hb : c * logSq T ≤ R T)
    (hc : ∀ j ≥ T, c * logSq j ≤ (j:ℝ)) :
    ∃ j ≥ T, c * logSq j ≤ R j ∧ R (4*j) ≤ 4*(j:ℝ) := by
  obtain ⟨n,hn,hRn⟩ := hl (4*T)
  by_contra! bad
  have aux (k : ℕ) : ∃ j ≥ T+k, 4*j ≤ n ∧ c*logSq j ≤ R j := by
    induction k with
    | zero => exact ⟨T,le_rfl,hn,hb⟩
    | succ k ih =>
      obtain ⟨j,hj,hnj,hb'⟩ := ih
      have h := bad j (by omega) hb'
      refine ⟨4*j,by omega,?_,(hc _ (by omega)).trans (by push_cast; exact h.le)⟩
      have hl' := (hm hnj).trans hRn
      have : (4:ℝ)*(4*j) ≤ n := by linarith
      exact_mod_cast this
  obtain ⟨j,hj,hjn,_⟩ := aux n
  omega

-- main.tex 196–206, 285. Transfer using the same entry constant.
theorem radius_transfer {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (n : ℕ)
    (cost L err : Ω → ℝ) (G : Set Ω) (a b c : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hs : c ≤ a^2/16)
    (hmed : ∀ᵐ ω ∂μ, cost ω ≤ c * L ω →
      1/2 ≤ μ[({x | err x < a ∧ x ∈ G}.indicator (fun _ => (1:ℝ))) | F n] ω)
    (hma : MeasurableSet {x | err x < a ∧ x ∈ G})
    (hmb : MeasurableSet {x | err x < b ∧ x ∈ G}) :
    0 < c ∧ c ≤ b^2/16 ∧ ∀ᵐ ω ∂μ, cost ω ≤ c * L ω →
      1/2 ≤ μ[({x | err x < b ∧ x ∈ G}.indicator (fun _ => (1:ℝ))) | F n] ω := by
  refine ⟨hc, by nlinarith, ?_⟩
  have h := condExp_mono (m := F n)
    ((integrable_const (μ := μ) (1:ℝ)).indicator hma) ((integrable_const (1:ℝ)).indicator hmb)
    (ae_of_all μ fun x => by
      simp only [Set.indicator, Set.mem_setOf_eq]
      split_ifs with h k k
      · exact le_rfl
      · exact (k ⟨lt_of_lt_of_le h.1 hab,h.2⟩).elim
      · norm_num
      · exact le_rfl)
  filter_upwards [hmed,h] with ω hm hh using fun he => (hm he).trans hh

-- main.tex 274–281.
theorem leverage_lower (n : ℕ) (e h : ℕ → ℝ) (H C c l : ℝ)
    (hc : 0 < c) (hl : 0 < l) (hlarge : 2*C ≤ c*l)
    (hn : 0 ≤ H) (hh : ∀ i < n, 0 ≤ h i ∧ h i ≤ H)
    (hw : ∑ i ∈ Finset.range n, e i^2/(1+h i) ≤ C*l)
    (hr : c*l^2 ≤ ∑ i ∈ Finset.range n, e i^2) : l ≤ 2*C/c*H := by
  have he : c*l^2 ≤ (1+H)*(C*l) := by
    refine hr.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hw (by linarith)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨h₁,h₂⟩ := hh i (Finset.mem_range.mp hi)
    rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < 1+h i)]
    nlinarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (e i))]
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  apply le_of_mul_le_mul_right _ hl
  nlinarith [mul_le_mul_of_nonneg_right hlarge hl.le]
end TAC
