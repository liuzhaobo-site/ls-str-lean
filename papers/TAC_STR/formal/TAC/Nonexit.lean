import TAC.Arx
import TAC.Entry

namespace TAC.Nonexit
open Filter Asymptotics MeasureTheory
open scoped ProbabilityTheory
set_option maxHeartbeats 1200000

-- main.tex 661, using the LS estimates of Section III.
theorem log_rate (R r : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) (hr : ∀ n, 0 ≤ r n)
    (hg : r =O[atTop] (fun n => (n:ℝ)+R n))
    (hb : R =O[atTop] (fun n => Real.log (Real.exp 1 + r n))) :
    R =O[atTop] (fun n => Real.log (n:ℝ)) ∧ R =o[atTop] logSq := by
  obtain ⟨K,hK,hk⟩ := hg.exists_pos
  obtain ⟨C,hC,hc⟩ := hb.exists_pos
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (Real.isLittleO_log_id_atTop.def (show 0 < 1/(2*K*C) by positivity))
  have hl : R =O[atTop] (fun n => Real.log (n:ℝ)) := by
    apply IsBigO.of_bound (C*2)
    filter_upwards [hk.bound,hc.bound,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (max M (2*(Real.exp 1+K))))] with n h1 h2 hn
    obtain ⟨hm,hn⟩ := max_le_iff.mp hn
    have he := Real.one_le_exp (show (0:ℝ) ≤ 1 by norm_num)
    have hn1 : 1 ≤ (n:ℝ) := by linarith
    have hx : 1 ≤ Real.exp 1 + r n := by linarith [hr n]
    rw [Real.norm_of_nonneg (hr n),Real.norm_of_nonneg (add_nonneg (Nat.cast_nonneg n) (hR n))] at h1
    rw [Real.norm_of_nonneg (Real.log_nonneg hx)] at h2
    have hu : Real.exp 1 + r n ≤ (n:ℝ)^2 := by
      by_cases hh : M ≤ Real.exp 1 + r n
      · have h3 := hM _ hh
        simp only [id_eq, Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hx),
          abs_of_nonneg (show 0 ≤ Real.exp 1 + r n by linarith)] at h3
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2*K*C)] at h3
        have h4 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) hK.le
        nlinarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg n),
          mul_le_mul_of_nonneg_left hn1 (Real.exp_pos 1).le]
      · nlinarith
    refine h2.trans ?_
    rw [mul_assoc,Real.norm_of_nonneg (Real.log_nonneg hn1)]
    apply mul_le_mul_of_nonneg_left _ hC.le
    simpa [Real.log_pow] using Real.log_le_log (by linarith : 0 < Real.exp 1 + r n) hu
  refine ⟨hl, hl.trans_isLittleO ?_⟩
  rw [isLittleO_iff]
  intro c hc'
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (1/c))] with n hn
  have hp := (div_le_iff₀ hc').mp hn
  have h0 : 0 ≤ Real.log (n:ℝ) := le_trans (by positivity : 0 ≤ 1/c) hn
  unfold logSq
  rw [Real.norm_of_nonneg h0,Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [mul_le_mul_of_nonneg_right hp h0]
end TAC.Nonexit

namespace TAC.Nonexit
open Filter Asymptotics MeasureTheory
open scoped ProbabilityTheory
-- main.tex 577 and 661. A finite initial segment need not satisfy the leverage cap.
theorem bounded_leverage (r V e h : ℕ → ℝ)
    (hr : ∀ n, 0 ≤ r n) (hv : ∀ n, 0 ≤ V n) (hh : ∀ n, 0 ≤ h n)
    (hg : r =O[atTop] (fun n => (n:ℝ)+ ∑ j ∈ Finset.range n, e j^2))
    (hb : (fun n => V n + ∑ j ∈ Finset.range n, e j^2 / (1+h j)) =O[atTop]
      (fun n => Real.log (Real.exp 1+r n)))
    (H : ℝ) (hH : ∀ᶠ n in atTop, h n ≤ H) :
    ((fun n => ∑ j ∈ Finset.range n, e j^2) =O[atTop] (fun n => Real.log (n:ℝ))) ∧
    ((fun n => ∑ j ∈ Finset.range n, e j^2) =o[atTop] logSq) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hH
  let K := H + ∑ i ∈ Finset.range N, h i
  have hu (i : ℕ) : h i ≤ K := by
    unfold K
    by_cases hi : i < N
    · exact le_add_of_nonneg_of_le ((hh N).trans (hN N le_rfl))
        (Finset.single_le_sum (f := h) (fun j _ => hh j) (Finset.mem_range.mpr hi))
    exact le_add_of_le_of_nonneg (hN i (le_of_not_gt hi)) (Finset.sum_nonneg fun j _ => hh j)
  have hk := (hh 0).trans (hu 0)
  refine (log_rate _ r (fun n => Finset.sum_nonneg fun _ _ => sq_nonneg _) hr hg
    (IsBigO.trans ?_ hb))
  apply IsBigO.of_bound (1+K)
  filter_upwards with n
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (hv n)).trans (le_abs_self _)) (by linarith : 0 ≤ 1+K))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_div_assoc, le_div_iff₀ (by linarith [hh j] : 0 < 1+h j)]
  nlinarith [mul_le_mul_of_nonneg_right (hu j) (sq_nonneg (e j))]

-- main.tex 561–577. All estimates are required only up to and including first exit.
theorem arx (A h ℓ : ℕ → ℝ) (K δ : ℝ) (hδ : 0 < δ) (hℓ : ∀ n, 0 < ℓ n)
    (hh : ∀ n, 0 ≤ h n) (smallA : K*δ^2 < 1/4)
    (smallh : K*δ < 1/2) (small4 : K*δ^4 ≤ 1/2)
    (est : ∀ n, (∀ j < n, h j < δ ∧ A j < δ^2*ℓ j/4) →
      A n ≤ K*δ^4*ℓ n ∧ (δ ≤ h n → h n ≤ K*(δ^2 + δ^4*h n))) :
    ∀ n, h n < δ ∧ A n < δ^2*ℓ n/4 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨ha,hb⟩ := est n ih
    exact Arx.no_first_exit _ _ _ _ _ hδ (hℓ n) (hh n) smallA smallh small4 ha hb

-- main.tex 658–661. Absorb the perturbation term at the first FIR exit.
theorem fir (d : ℕ → ℝ) (a S δ : ℝ) (ha : a ≤ 1/2) (hs : a*S ≤ Real.sqrt δ/2)
    (est : ∀ n, (∀ j < n, d j ≤ Real.sqrt δ) → Real.sqrt δ < d n → d n ≤ a*(d n+S)) :
    ∀ n, d n ≤ Real.sqrt δ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra! h
    linarith [est n ih h,mul_le_mul_of_nonneg_right ha (show 0 ≤ d n by linarith [Real.sqrt_nonneg δ])]
end TAC.Nonexit

namespace TAC.Nonexit
open Filter Asymptotics MeasureTheory
open scoped ProbabilityTheory
-- main.tex 196–205, 261–282. The rate component needed for entry, with conditional
-- estimates on a measurable good event. This does not assert the parameter bound.
theorem transfer {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (t : ℕ) (G : Set Ω)
    (localCond : Ω → Prop) (r V h : Ω → ℕ → ℝ) (e : ℕ → Ω → ℝ)
    (he : ∀ n, Measurable[F n] (e n)) (hm : MeasurableSet G)
    (hp : ∀ᵐ ω ∂μ, localCond ω → 1/2 ≤ μ[G.indicator (fun _ => (1:ℝ)) | F t] ω)
    (hle : ∀ᵐ ω ∂μ, ω ∈ G → ∃ H, ∀ᶠ n in atTop, h ω n ≤ H)
    (hr : ∀ ω n, 0 ≤ r ω n) (hv : ∀ ω n, 0 ≤ V ω n) (hh : ∀ ω n, 0 ≤ h ω n)
    (hls : ∀ᵐ ω ∂μ, (r ω =O[atTop] (fun n => (n:ℝ)+ ∑ j ∈ Finset.range n, e j ω^2)) ∧
       ((fun n => V ω n + ∑ j ∈ Finset.range n, e j ω^2 / (1+h ω j)) =O[atTop]
        (fun n => Real.log (Real.exp 1+r ω n)))) :
    ∀ᵐ ω ∂μ, localCond ω →
      1/2 ≤ μ[({x | (fun n => ∑ j ∈ Finset.range n, e j x^2) =o[atTop] logSq}.indicator
        (fun _ => (1:ℝ))) | F t] ω := by
  have hset := (show (⨆ n, F n) ≤ m from iSup_le F.le) _ (rate_measurable F e he)
  have hb := condExp_mono (m := F t)
    ((integrable_const (μ := μ) (1:ℝ)).indicator hm) ((integrable_const (1:ℝ)).indicator hset)
    (by
      filter_upwards [hle,hls] with ω hu hs
      simp only [Set.indicator, Set.mem_setOf_eq]
      split_ifs with hg he' he'
      · exact le_rfl
      · obtain ⟨H,hH⟩ := hu hg
        exact (he' (bounded_leverage _ _ (fun j => e j ω) _ (hr ω) (hv ω) (hh ω)
          hs.1 hs.2 H hH).2).elim
      · norm_num
      · exact le_rfl)
  filter_upwards [hp,hb] with ω h1 h2 using fun hc => (h1 hc).trans h2
end TAC.Nonexit

namespace TAC.Nonexit
open Filter Asymptotics MeasureTheory
open scoped ProbabilityTheory
-- main.tex 203: measurable logarithmic rate, via a countable family of upper bounds.
theorem bigO_set {Ω : Type*} [m : MeasurableSpace Ω] (R : ℕ → Ω → ℝ)
    (hR : ∀ n, Measurable (R n)) :
    MeasurableSet {ω | (fun n => R n ω) =O[atTop] (fun n => Real.log (n:ℝ))} := by
  have he : {ω | (fun n => R n ω) =O[atTop] (fun n => Real.log (n:ℝ))} =
      {ω | ∃ K N : ℕ, ∀ n ≥ N, ‖R n ω‖ ≤ K*‖Real.log (n:ℝ)‖} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      obtain ⟨C,_,hc⟩ := h.exists_pos
      obtain ⟨K,hk⟩ := exists_nat_gt C
      obtain ⟨N,hn⟩ := eventually_atTop.mp hc.bound
      exact ⟨K,N,fun n h => (hn n h).trans (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))⟩
    · rintro ⟨K,N,h⟩
      exact IsBigO.of_bound K (eventually_atTop.mpr ⟨N,h⟩)
  rw [he]
  simp only [Set.setOf_exists,Set.setOf_forall]
  exact MeasurableSet.iUnion fun K => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le (hR n).norm measurable_const
end TAC.Nonexit

namespace TAC.Nonexit
open Filter Asymptotics MeasureTheory
open scoped ProbabilityTheory
-- main.tex 196–205. Strict supremum event represented by a common rational upper
-- bound below δ. No boundedness is required outside the good event.
theorem joint {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (t : ℕ) (G : Set Ω)
    (localCond : Ω → Prop) (r V h : Ω → ℕ → ℝ) (e err : ℕ → Ω → ℝ)
    (δ : ℝ) (hd : 0 < δ) (he : ∀ n, Measurable (e n)) (herr : ∀ n, Measurable (err n))
    (hm : MeasurableSet G)
    (hp : ∀ᵐ ω ∂μ, localCond ω → 1/2 ≤ μ[G.indicator (fun _ => (1:ℝ)) | F t] ω)
    (hle : ∀ᵐ ω ∂μ, ω ∈ G →
      (∀ n ≥ t, err n ω ≤ δ/2) ∧ ∃ H, ∀ᶠ n in atTop, h ω n ≤ H)
    (hr : ∀ ω n, 0 ≤ r ω n) (hv : ∀ ω n, 0 ≤ V ω n) (hh : ∀ ω n, 0 ≤ h ω n)
    (hls : ∀ᵐ ω ∂μ, (r ω =O[atTop] (fun n => (n:ℝ)+ ∑ j ∈ Finset.range n, e j ω^2)) ∧
       ((fun n => V ω n + ∑ j ∈ Finset.range n, e j ω^2 / (1+h ω j)) =O[atTop]
        (fun n => Real.log (Real.exp 1+r ω n)))) :
    ∀ᵐ ω ∂μ, localCond ω →
      1/2 ≤ μ[({x | (∃ b : ℚ, (b:ℝ) < δ ∧ ∀ n ≥ t, err n x ≤ b) ∧
        (fun n => ∑ j ∈ Finset.range n, e j x^2) =O[atTop] (fun n => Real.log (n:ℝ))}.indicator
        (fun _ => (1:ℝ))) | F t] ω := by
  have hset : MeasurableSet {x | (∃ b : ℚ, (b:ℝ) < δ ∧ ∀ n ≥ t, err n x ≤ b) ∧
        (fun n => ∑ j ∈ Finset.range n, e j x^2) =O[atTop] (fun n => Real.log (n:ℝ))} := by
    rw [Set.setOf_and]
    refine MeasurableSet.inter ?_ (bigO_set _ (fun n => Finset.measurable_fun_sum _ fun i _ =>
      (he i).pow_const 2))
    simp only [Set.setOf_exists,Set.setOf_and,Set.setOf_forall]
    exact MeasurableSet.iUnion fun b => MeasurableSet.inter (measurableSet_lt measurable_const measurable_const) <|
      MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
        measurableSet_le (herr n) measurable_const
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (show δ/2 < δ by linarith)
  have hu := condExp_mono (m := F t)
    ((integrable_const (μ := μ) (1:ℝ)).indicator hm) ((integrable_const (1:ℝ)).indicator hset)
    (by
      filter_upwards [hle,hls] with ω hg hs
      simp only [Set.indicator, Set.mem_setOf_eq]
      split_ifs with hG hx hx
      · exact le_rfl
      · obtain ⟨her,H,hH⟩ := hg hG
        exact (hx ⟨⟨b,hb',fun n hn => (her n hn).trans hb.le⟩,
          (bounded_leverage _ _ (fun j => e j ω) _ (hr ω) (hv ω) (hh ω)
            hs.1 hs.2 H hH).1⟩).elim
      · norm_num
      · exact le_rfl)
  filter_upwards [hp,hu] with ω h1 h2 using fun hc => (h1 hc).trans h2
end TAC.Nonexit
