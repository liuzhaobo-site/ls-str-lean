import TAC.Normalized9
import Paper.InnovationBlocks
namespace TAC.Blocks
open Real GramCov.BlockLower GramCov.AuxiliaryScore MeasureTheory ProbabilityTheory Filter Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory
set_option maxHeartbeats 1400000

-- main.tex 404–416, 487–490. Only individual positive conditional
-- moments are inputs. No unconditional block integrability is required.
theorem pointwise_lower {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p K B σ : ℝ) (hp : 1 < p) (hk : 2*K ≤ B^(p-1))
    (hb : 0 < B) (hK : 0 ≤ K) (hs : 0 < σ^2) :
    let a := σ^4/32
    let b := (1/4)/Real.log 2
    let c := min (1/3) (a*b)
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (F : Filtration ℕ m) (N : ℕ) (L : ℝ)
      (W : ℕ → Ω → ℝ) (V : ℕ → ℕ → Ω → ℝ),
      4 ≤ N → 0 ≤ L → (N:ℝ) ≤ 2*exp L → R+1/2+b*log (1+2) ≤ b*L →
      (∀ t, Measurable[F t] (W t)) →
      (∀ j t, Measurable[F (dyadicTime N j)] (V j t)) →
      (∀ j t ω, 0 < V j t ω) →
      (∀ j, let n := dyadicTime N j
        ∀ t ∈ Finset.Ico ((3*n+1)/2) (2*n+1),
        (∀ ω, σ^4*((t:ℝ)-n-1) ≤ (t:ℝ)^2 * V j t ω) ∧
        (positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal ((W t ω)^2))
          =ᵐ[μ] fun ω => ENNReal.ofReal (V j t ω)) ∧
        (positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (((W t ω)^2)^p))
          ≤ᵐ[μ] fun ω => ENNReal.ofReal (K*(V j t ω)^p))) →
      ∃ E : Set Ω, MeasurableSet E ∧
        (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤ 1/8) ∧
        ∀ ω ∉ E, ∀ T : ℕ,
        let ℓ := (⌊L+log (1+(T:ℝ))⌋₊:ℝ)
        let I := (Finset.range T).filter (fun i => N ≤ i)
        ∀ (Z X : ℕ → ℝ) (C D δ : ℝ), 4*δ^2*D ≤ c →
        (∀ i ∈ I, |W i ω| ≤ C*|Z i| + δ*X i) →
        (∑ i ∈ I, (X i)^2) ≤ D*ℓ →
        c/2*ℓ ≤ L + 2*C^2*∑ i ∈ Finset.range T, (Z i)^2 := by
  intro a b c
  have ha : 0 < a := by unfold a; rw [show σ^4 = (σ^2)^2 by ring]; positivity
  obtain ⟨R,hR,H⟩ := stopped_lower μ p K B a hp hk hb ha
  refine ⟨R,hR,?_⟩
  intro F N L W V hn hl hN hd hw hv hpos h
  let n := dyadicTime N
  let I := fun j => Finset.Ico ((3*n j+1)/2) (2*n j+1)
  let S := fun j ω => ∑ t ∈ I j,V j t ω
  let T := fun j ω => ∑ t ∈ I j,(W t ω)^2
  let Y := fun j ω => T j ω / S j ω
  have hN' (j) : N ≤ n j := dyadic_time_initial_le N j
  have hs' (j ω) : a ≤ S j ω := variance_sum (n j) (hn.trans (hN' j)) σ _
    (fun i hi => (h j i hi).1 ω)
  have hs0 (j ω) : 0 < S j ω := ha.trans_le (hs' j ω)
  have hu (j) := normalize_block μ (GramCov.shiftedFiltration F (n j)) (F.le (n j)) (I j)
    (fun i ω => W i ω ^ 2) (V j) p K hp hK
    (fun i => ((hw i).mono (F.le _) le_rfl).pow_const 2) (hv j) (fun _ _ => sq_nonneg _)
    (hpos j) (hs0 j) (fun i hi => (h j i hi).2.1) (fun i hi => (h j i hi).2.2)
  refine H F N L W Y (by omega) hl hN hd ?_ ?_ (fun j => (hu j).1) (fun j => (hu j).2.1)
    (fun j => (hu j).2.2.1) (fun j => (hu j).2.2.2) ?_
  · intro j
    rw [dyadic_time_succ]
    apply Measurable.div
    · apply Finset.measurable_sum
      intro t ht
      exact ((hw t).mono (F.mono (Nat.le_of_lt_succ (Finset.mem_Ico.mp ht).2)) le_rfl).pow_const 2
    · exact Finset.measurable_sum _ fun t _ => (hv j t).mono (F.mono (by omega)) le_rfl
  · exact fun j ω => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hs0 j ω).le
  · intro j ω
    have he : blockMass (fun t => if N ≤ t then (W t ω)^2 else 0) N j = T j ω := by
      rw [blockMass,dyadic_time_succ]
      refine Finset.sum_congr rfl fun t ht => if_pos ?_
      have := (Finset.mem_Ico.mp ht).1
      have := hN' j
      omega
    rw [he]
    unfold Y
    rw [← mul_div_assoc,div_le_iff₀ (hs0 j ω),mul_comm a]
    exact mul_le_mul_of_nonneg_left (hs' j ω) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
end TAC.Blocks
