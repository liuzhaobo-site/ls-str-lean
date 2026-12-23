import TAC.Finite9
import TAC.Tail9
import TAC.Minimizer9
namespace TAC.Blocks
open Real GramCov.BlockLower GramCov.AuxiliaryScore MeasureTheory ProbabilityTheory Filter Paper002 Paper002.Moment Matrix
open scoped ENNReal ProbabilityTheory
set_option maxHeartbeats 2200000

-- main.tex 400–416, 487–490. A different time-zero test direction for every horizon.
theorem physical_lower (p K σ : ℝ) (hp : 2 < p) (hK : 0 ≤ K) (hs : 0 < σ^2) :
    let b := (1/4)/Real.log 2
    let c := min (1/3) (σ^4/32*b)
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (F : Filtration ℕ m) (N : ℕ) (L : ℝ)
      (w : ℕ → Ω → ℝ) {d : ℕ} (z v : ℕ → Ω → Vec d) (a : Ω → Vec d),
      let W := fun t ω => (v t ω ⬝ᵥ a ω + ∑ i ∈ Finset.range t,
       (v t ω ⬝ᵥ z i ω + if i = 0 then 0 else w (i-1) ω)*w i ω)/(t:ℝ)
      4 ≤ N → 0 ≤ L → (N:ℝ) ≤ 2*exp L → R+1/2+b*log (1+2) ≤ b*L →
      (∀ i, Measurable[F (i+1)] (w i)) →
      (∀ i, Measurable[F 0] (z i)) → (∀ i, Measurable[F 0] (v i)) → Measurable[F 0] a →
      (∀ i, μ[w i|F i] =ᵐ[μ] fun _ => 0) →
      (∀ i, μ[fun ω => w i ω*w i ω | F i] =ᵐ[μ] fun _ => σ^2) →
      (∀ j, positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal (|w j ω|^p)) ≤ᵐ[μ]
        fun _ => ENNReal.ofReal K) →
      ∃ E : Set Ω, MeasurableSet E ∧
        (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤ 1/8) ∧
        ∀ ω ∉ E, ∀ T : ℕ,
        let ℓ := (⌊L+log (1+(T:ℝ))⌋₊:ℝ)
        let I := (Finset.range T).filter (fun i => N ≤ i)
        ∀ (Z X : ℕ → ℝ) (C D δ : ℝ), 4*δ^2*D ≤ c →
        (∀ i ∈ I, |W i ω| ≤ C*|Z i| + δ*X i) →
        (∑ i ∈ I, (X i)^2) ≤ D*ℓ →
        c/2*ℓ ≤ L + 2*C^2*∑ i ∈ Finset.range T, (Z i)^2 := by
  intro b c Ω m μ inst
  let C := maximalConstant p (σ^2) K
  let D := (2 * taylorConstant p * ((1+2*taylorConstant p) ^ (p-2)+1)) * (K*K)
  let J := 2^p*(1 + 2^p*(C*(1/σ^2)^(p/2)+D*(3/(σ^2)^2)^(p/2)))
  have hc : 0 ≤ C := (maximal_constant_pos hp hs.le hK).le
  have hd : 0 ≤ D := by have := taylor_constant_pos p hp; unfold D; positivity
  have hj : 0 ≤ J := by unfold J; positivity
  have hq : 1 < p/2 := by linarith
  obtain ⟨B,hb,hb'⟩ := exists_power_tail_cutoff (p/2) (2*J) 1 hq (by norm_num)
  have hb0 : 0 < B := by linarith
  rw [← neg_sub,Real.rpow_neg hb0.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul] at hb'
  obtain ⟨R,hR,H⟩ := pointwise_lower μ (p/2) J B σ hq hb' hb0 hj hs
  refine ⟨R,hR,?_⟩
  intro F N L w d z v a W hn hl hN hL hw hz hv ha hm hvar hhigh
  have hw2 := GramCov.innovation_memLp_of_positive_variance μ F w _ hs
    (fun i => (hw i).stronglyMeasurable) hvar
  have hs2 (i) : positiveConditionalMoment (F i) μ (fun ω => ENNReal.ofReal (w i ω^2)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2) := by
    filter_upwards [positive_conditional_ofReal (F i) (F.le _) _
      (((hw i).mono (F.le _) le_rfl).pow_const 2) (fun _ => sq_nonneg _) (hw2 i).integrable_sq,
      hvar i] with ω h1 h2
    rw [h1,show (fun x => w i x ^ 2) = (fun x => w i x * w i x) by funext; ring,h2]
  let U := fun n t ω => v t ω ⬝ᵥ a ω + ∑ i ∈ Finset.range n,
       (v t ω ⬝ᵥ z i ω + if i = 0 then 0 else w (i-1) ω)*w i ω
  let r := fun n t j ω => v t ω ⬝ᵥ z (n+j) ω + if j = 0 ∧ n ≠ 0 then w (n-1) ω else 0
  let V := fun n t ω => (U n t ω)^2 + σ^2 * ∑ i ∈ Finset.range (t-n),
    ((r n t i ω)^2 + if i = 0 then 0 else σ^2)
  let Y := fun j t ω => if dyadicTime N j + 2 ≤ t then
    ((t:ℝ)^2)⁻¹ * V (dyadicTime N j) t ω else 1
  have split' (n t) := score_split F w z (v t) a hw hz (hv t) ha n
  have hc' (n t : ℕ) (h : n+2 ≤ t) (ω : Ω) :=
    test_compare p (σ^2) C D hp hs hc hd (t-n) (by omega) (fun i => r n t i ω) (U n t ω)
  have hy (n t : ℕ) (h : n+2 ≤ t) (ω : Ω) :
      σ^4*((t:ℝ)-n-1) ≤ V n t ω := by
    have ht := (hc' n t h ω).1
    rw [Nat.cast_sub (by omega : n ≤ t),show (σ^2)^2 = σ^4 by ring] at ht
    exact ht
  refine H F N L W Y hn hl hN hL (fun t => (split' t t).1.div_const _) ?_ ?_ ?_
  · intro j t
    unfold Y
    by_cases h : dyadicTime N j + 2 ≤ t
    · simp only [if_pos h]
      refine measurable_const.mul (((split' _ t).1.pow_const 2).add (measurable_const.mul ?_))
      exact Finset.measurable_sum _ fun i _ =>
        (((split' _ t).2.1 i).pow_const 2).add measurable_const
    · simp [h]
  · intro j t ω
    unfold Y
    split
    · rename_i h
      have ht : (dyadicTime N j:ℝ)+2 ≤ t := by exact_mod_cast h
      have h0 : 0 < V (dyadicTime N j) t ω := lt_of_lt_of_le
        (mul_pos (show 0 < σ^4 by rw [show σ^4 = (σ^2)^2 by ring]; positivity) (by linarith)) (hy _ _ h ω)
      have : 0 < t := by omega
      positivity
    · norm_num
  intro j n t ht
  have hn' : 4 ≤ n := hn.trans (dyadic_time_initial_le N j)
  have hh : n+2 ≤ t := by have := (Finset.mem_Ico.mp ht).1; omega
  have ht0 : 0 < t := by omega
  let A := ((t:ℝ)^2)⁻¹
  have hA : 0 < A := by unfold A; positivity
  have hY (ω) : Y j t ω = A * V n t ω := if_pos hh
  refine ⟨fun ω => ?_,?_⟩
  · rw [hY,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    exact hy n t hh ω
  let G := GramCov.shiftedFiltration F n
  let f := fun i => w (n+i)
  have hf (i) : Measurable[G (i+1)] (f i) := by
    simpa only [G,GramCov.shiftedFiltration,f,Nat.add_assoc] using hw (n+i)
  have ht1 := test_finite μ G f (r n t) (U n t) hf (split' n t).2.1 (split' n t).1
    (fun i => hm (n+i)) _ hs (fun i => hvar (n+i)) (t-n)
  have ht2 := test_power μ G f (r n t) (U n t) hf (split' n t).2.1 (split' n t).1
    (fun i => hm (n+i)) p (σ^2) K hp hs.le hK (fun i => hs2 (n+i)) (fun i => hhigh (n+i)) (t-n)
  have he (ω) : U n t ω + ∑ i ∈ Finset.range (t-n),
      (r n t i ω + if i = 0 then 0 else f (i-1) ω)*f i ω = U t t ω := by
    have h := (split' n t).2.2 (t-n) ω
    rw [Nat.add_sub_of_le (by omega : n ≤ t)] at h
    exact h.symm
  simp_rw [he] at ht1 ht2
  have hu : Measurable (U t t) := (split' t t).1.mono (F.le _) le_rfl
  have he1 (ω) : (W t ω)^2 = A*(U t t ω)^2 := by
    change (U t t ω / (t:ℝ))^2 = _
    rw [div_pow,inv_mul_eq_div]
  simp_rw [he1,hY,ENNReal.ofReal_mul hA.le,Real.mul_rpow hA.le (sq_nonneg _),
    square_half_power,ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _)]
  constructor
  · exact (positive_moment_pullout (F n) μ (F.le n) _ _
      (hu.pow_const 2).ennreal_ofReal measurable_const).trans
        (ht1.mono fun ω h => congrArg (fun x => ENNReal.ofReal A*x) h)
  · filter_upwards [positive_moment_pullout (F n) μ (F.le n) _
      (fun _ => ENNReal.ofReal (A^(p/2)))
      ((continuous_abs.measurable.comp hu).pow_const p).ennreal_ofReal measurable_const,
      ht2] with ω h1 h2
    simp only [Function.comp_apply] at h1
    rw [h1]
    refine (mul_le_mul_left' h2 _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _)]
    apply ENNReal.ofReal_le_ofReal
    have hV : 0 ≤ V n t ω := le_trans (mul_nonneg (by positivity) (by have : (n:ℝ)+2 ≤ t := (by exact_mod_cast hh); linarith)) (hy n t hh ω)
    rw [Real.mul_rpow hA.le hV,mul_left_comm J]
    exact mul_le_mul_of_nonneg_left (hc' n t hh ω).2 (by positivity)
end TAC.Blocks
