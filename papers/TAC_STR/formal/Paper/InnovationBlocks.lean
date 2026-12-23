import Paper.PredictableIsometry

set_option autoImplicit false
namespace GramCov
open MeasureTheory Filter
open scoped ProbabilityTheory BigOperators

noncomputable def shiftedFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) (s : ℕ) : Filtration ℕ mΩ where
  seq n := ℱ (s+n)
  mono' := fun i j hij => ℱ.mono (Nat.add_le_add_left hij s)
  le' := fun i => ℱ.le (s+i)

theorem innovation_block_conditional_covariance {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (variance : ℝ)
    (hw : ∀ i, StronglyMeasurable[ℱ (i+1)] (w i))
    (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hmean : ∀ i, μ[w i | ℱ i] =ᵐ[μ] fun _ => 0)
    (hvar : ∀ i, μ[fun ω => w i ω*w i ω | ℱ i] =ᵐ[μ] fun _ => variance)
    (s : ℕ) {b : ℕ} (i j : Fin b) :
    μ[fun ω => w (s+i.val) ω*w (s+j.val) ω | ℱ s] =ᵐ[μ]
      fun _ => if i=j then variance else 0 := by
  have hh := innovation_conditional_covariance μ (shiftedFiltration ℱ s)
    (fun i => w (s+i)) variance (fun i => by simpa only [shiftedFiltration,add_assoc] using hw (s+i))
    (fun i => hL2 (s+i)) (fun i => hmean (s+i)) (fun i => hvar (s+i)) i.val j.val
  simpa only [shiftedFiltration,add_zero,Fin.ext_iff] using hh

theorem innovation_block_conditional_mean {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hmean : ∀ i, μ[w i | ℱ i] =ᵐ[μ] fun _ => 0) (s : ℕ) {b : ℕ} (i : Fin b) :
    μ[w (s+i.val) | ℱ s] =ᵐ[μ] fun _ => 0 := by
  exact (condExp_condExp_of_le (ℱ.mono (Nat.le_add_right s i.val)) (ℱ.le (s+i.val))).symm.trans
    ((condExp_congr_ae (hmean (s+i.val))).trans (EventuallyEq.of_eq (condExp_const (ℱ.le s) 0)))

theorem innovation_block_endpoint_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hw : ∀ i, StronglyMeasurable[ℱ (i+1)] (w i)) (s b : ℕ) (i : Fin b) :
    StronglyMeasurable[ℱ (s+b)] (w (s+i.val)) := by
  exact (hw (s+i.val)).mono (ℱ.mono (by omega))

theorem residue_block_before_next {b r j i : ℕ} (hb : 0 < b) (hi : i < b) :
    r+j*b+i < r+(j+1)*b := by
  rw [Nat.add_mul,Nat.one_mul]
  omega

end GramCov
