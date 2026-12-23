import TAC.Score9
namespace TAC.Blocks
open Real GramCov.BlockLower GramCov.AuxiliaryScore MeasureTheory ProbabilityTheory Filter Paper002 Paper002.Moment Matrix
open scoped ENNReal ProbabilityTheory
set_option maxHeartbeats 2200000

-- main.tex 400–416, 487–490. A different time-zero test direction for every horizon.
theorem raw_lower (p K σ : ℝ) (hp : 2 < p) (hK : 0 ≤ K) (hs : 0 < σ^2) :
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
        c/4*ℓ ≤ L + ∑ i ∈ I, (W i ω)^2 := by
  intro b c Ω m μ inst
  obtain ⟨R,hr,h⟩ := physical_lower p K σ hp hK hs μ
  refine ⟨R,hr,?_⟩
  intro F N L w d z v a W hn hl hN hL hw hz hv ha hm hvar hhigh
  obtain ⟨E,he,hp',hu⟩ := h F N L w z v a hn hl hN hL hw hz hv ha hm hvar hhigh
  refine ⟨E,he,hp',?_⟩
  intro ω hω T ℓ I
  let Z := fun i => if N ≤ i then W i ω else 0
  have hc : 4*(0:ℝ)^2*0 ≤ c := by
    simp only [mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
    unfold c b
    positivity
  have ht := hu ω hω T Z (fun _ => 0) 1 0 0 hc (by
    intro i hi
    change |W i ω| ≤ 1*|Z i| + 0*0
    simp [Z,(Finset.mem_filter.mp hi).2]) (by simp)
  have heq : (∑ i ∈ Finset.range T,Z i^2) = ∑ i ∈ I,(W i ω)^2 := by
    unfold I
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by unfold Z; split <;> simp
  change c/2*ℓ ≤ L + 2*1^2*∑ i ∈ Finset.range T,Z i^2 at ht
  rw [heq] at ht
  linarith
end TAC.Blocks
