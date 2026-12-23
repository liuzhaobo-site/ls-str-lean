import TAC.Radius11
import TAC.Two11
namespace TAC
open MeasureTheory Paper002 Paper002.Moment Filter Finset
open scoped ProbabilityTheory
set_option maxHeartbeats 1800000

-- main.tex 286, 305–315. Select the event on the observed integer part of the initial eigenvalue.
theorem select12 {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ m) (n : ℕ) (L : Ω → ℝ) (hl : Measurable[F n] L) (h0 : ∀ x, 0<L x)
    (E : ℕ → Set Ω) (he : ∀ j, MeasurableSet (E j)) (b : ℝ)
    (hp : ∀ j, ∀ᵐ x ∂μ, b ≤ μ[(E j).indicator (fun _ => (1:ℝ)) | F n] x) :
    ∃ S : Set Ω, MeasurableSet S ∧
      (∀ᵐ x ∂μ, b ≤ μ[S.indicator (fun _ => (1:ℝ)) | F n] x) ∧
      ∀ x ∈ S, x ∈ E ⌊L x⌋₊ := by
  let I := fun j : ℕ => {x | (j:ℝ) ≤ L x ∧ L x < (j:ℝ)+1}
  have hi (j) : MeasurableSet[F n] (I j) :=
    (measurableSet_le measurable_const hl).inter (measurableSet_lt hl measurable_const)
  let S := ⋃ j, I j ∩ E j
  have hs : MeasurableSet S := MeasurableSet.iUnion fun j => (F.le n _ (hi j)).inter (he j)
  refine ⟨S,hs,?_,?_⟩
  · have aux (j : ℕ) : ∀ᵐ x ∂μ, x ∈ I j → b ≤ μ[S.indicator (fun _ => (1:ℝ)) | F n] x := by
      have h := condExp_mono (m := F n)
        (((integrable_const (μ:=μ) (1:ℝ)).indicator (he j)).indicator (F.le n _ (hi j)))
        ((integrable_const (1:ℝ)).indicator hs) (ae_of_all μ fun x => by
          by_cases hx : x ∈ I j
          · rw [Set.indicator_of_mem hx]
            by_cases hy : x ∈ E j
            · rw [Set.indicator_of_mem hy,Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨j,hx,hy⟩ : x ∈ S)]
            rw [Set.indicator_of_notMem hy]
            exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
          rw [Set.indicator_of_notMem hx]
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      filter_upwards [h,hp j,condExp_indicator ((integrable_const (μ:=μ) (1:ℝ)).indicator (he j))
        (hi j)] with x h h1 h2
      intro hx
      rw [h2,Set.indicator_of_mem hx] at h
      exact h1.trans h
    filter_upwards [ae_all_iff.mpr aux] with x hx
    exact hx _ ⟨Nat.floor_le (h0 x).le,Nat.lt_floor_add_one _⟩
  · intro x hx
    obtain ⟨j,⟨h1,h2⟩,h3⟩ := Set.mem_iUnion.mp hx
    rwa [Nat.floor_eq_iff (h0 x).le |>.mpr ⟨h1,h2⟩]

theorem two_mono12 (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (r w c : ℕ → ℝ) (j : ℕ) (δ : ℝ) (hd : 0 < δ)
    (ht : two11 p q θ s r w c j (δ/4)) : two11 p q θ s r w c j (2*δ) := by
  unfold two11
  intro A z v t
  have hl := (Nat.cast_nonneg j : (0:ℝ) ≤ j).trans ((clock_bounds j).2 t).1
  have hh : (δ/4)^4*clock9 j t/16 ≤ (2*δ)^4*clock9 j t/16 := by
    gcongr
    linarith
  exact ⟨(ht t).1.trans hh,(ht t).2.trans hh⟩
end TAC
