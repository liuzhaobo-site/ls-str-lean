import LegacyPaper002.MatrixBounds
import TAC.Nonexit
namespace TAC
open MeasureTheory Filter
open scoped ProbabilityTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (F : Filtration ℕ m) (n : ℕ)

-- main.tex 562. Charge only failures on the preceding success event.
theorem arx_conditional_loss (E B : Set Ω) (he : MeasurableSet E) (hb : MeasurableSet B) :
    ∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F n] ω -
      μ[(E \ B).indicator (fun _ => (1:ℝ)) | F n] ω =
      μ[(E ∩ B).indicator (fun _ => (1:ℝ)) | F n] ω := by
  have h := condExp_sub ((integrable_const (μ := μ) (1:ℝ)).indicator he)
    ((integrable_const (1:ℝ)).indicator (he.diff hb)) (F n)
  have heq : E.indicator (fun _ => (1:ℝ)) - (E \ B).indicator (fun _ => (1:ℝ)) =
      (E ∩ B).indicator (fun _ => (1:ℝ)) := by
    ext ω
    by_cases a : ω ∈ E <;> by_cases b : ω ∈ B <;> simp [Set.indicator,a,b]
  rw [heq] at h
  exact h.symm

-- main.tex 196–206 and 562–577. S is the intersection of the three lemma events.
-- G is the level in Integrated.lean; I is its intersection with local entry.
theorem arx_safe_event (G I E B C : Set Ω)
    (he : MeasurableSet E) (hb : MeasurableSet B) (hc : MeasurableSet C)
    (h4 : ∀ᵐ ω ∂μ, ω ∈ I → 3/4 ≤ μ[E.indicator (fun _ => (1:ℝ)) | F n] ω)
    (h5 : ∀ᵐ ω ∂μ, ω ∈ I → μ[(E \ B).indicator (fun _ => (1:ℝ)) | F n] ω ≤ 1/8)
    (h6 : ∀ᵐ ω ∂μ, ω ∈ I → μ[((E ∩ B) \ C).indicator (fun _ => (1:ℝ)) | F n] ω ≤ 1/8)
    (A h ℓ : Ω → ℕ → ℝ) (K δ : ℝ) (hδ : 0 < δ)
    (smallA : K*δ^2 < 1/4) (smallh : K*δ < 1/2) (small4 : K*δ^4 ≤ 1/2)
    (hest : ∀ᵐ ω ∂μ, ω ∈ E → ω ∈ B → ω ∈ C → ω ∈ G →
      (∀ j, 0 < ℓ ω j) ∧ (∀ j, 0 ≤ h ω (n+j)) ∧
      ∀ t, (∀ j < t, h ω (n+j) < δ ∧ A ω j < δ^2*ℓ ω j/4) →
      A ω t ≤ K*δ^4*ℓ ω t ∧ (δ ≤ h ω (n+t) → h ω (n+t) ≤ K*(δ^2 + δ^4*h ω (n+t)))) :
    ∃ S : Set Ω, MeasurableSet S ∧
      (∀ᵐ ω ∂μ, ω ∈ S → ω ∈ G → ∃ H, ∀ᶠ i in atTop, h ω i ≤ H) ∧
      (∀ᵐ ω ∂μ, ω ∈ I → 1/2 ≤ μ[S.indicator (fun _ => (1:ℝ)) | F n] ω) := by
  refine ⟨E ∩ B ∩ C,(he.inter hb).inter hc,?_,?_⟩
  · filter_upwards [hest] with ω hw
    intro hs hg
    obtain ⟨hl,hh,hd⟩ := hw hs.1.1 hs.1.2 hs.2 hg
    have hsafe := Nonexit.arx (A ω) (fun j => h ω (n+j)) (ℓ ω) K δ hδ hl hh smallA smallh small4 hd
    refine ⟨δ,?_⟩
    filter_upwards [eventually_ge_atTop n] with i hi
    simpa [Nat.add_sub_of_le hi] using (hsafe (i-n)).1.le
  · filter_upwards [h4,h5,h6,arx_conditional_loss μ F n E B he hb,
      arx_conditional_loss μ F n (E ∩ B) C (he.inter hb) hc] with ω ha hb' hc' hd he'
    intro hi
    linarith [ha hi,hb' hi,hc' hi]

open Paper002 Matrix
-- main.tex 562–566. No commutativity of A and M is assumed.
theorem arx_comparison {d : ℕ} (A M : Mat d) (e : Vec d) (K δ L : ℝ)
    (ha : A.PosDef) (hk : 0 ≤ K)
    (hc : ∀ v : Vec d, v ⬝ᵥ (A *ᵥ v) ≤ K * (v ⬝ᵥ (M *ᵥ v)))
    (hs : (M *ᵥ e) ⬝ᵥ (A⁻¹ *ᵥ (M *ᵥ e)) ≤ δ^4 * L) :
    e ⬝ᵥ (M *ᵥ e) ≤ K * δ^4 * L ∧ e ⬝ᵥ (A *ᵥ e) ≤ K^2 * δ^4 * L := by
  have h := inverse_quadratic_cauchy A (M *ᵥ e) (A *ᵥ e) ha
  rw [show A⁻¹ *ᵥ (A *ᵥ e) = e by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul A
      (isUnit_iff_ne_zero.mpr (ne_of_gt ha.det_pos)),Matrix.one_mulVec],
    dotProduct_comm _ e,dotProduct_comm (A *ᵥ e) e] at h
  have ha' : 0 ≤ e ⬝ᵥ (A *ᵥ e) := by simpa using ha.posSemidef.2 e
  have h0 : 0 ≤ (M *ᵥ e) ⬝ᵥ (A⁻¹ *ᵥ (M *ᵥ e)) := by simpa using ha.inv.posSemidef.2 (M *ᵥ e)
  have h1 := h.trans (mul_le_mul hs (hc e) ha' (h0.trans hs))
  have h2 : e ⬝ᵥ (M *ᵥ e) ≤ K * δ^4 * L := by
    by_cases hz : 0 < e ⬝ᵥ (M *ᵥ e)
    · exact le_of_mul_le_mul_right (by linarith) hz
    · rw [mul_assoc]
      exact (not_lt.mp hz).trans (mul_nonneg hk (h0.trans hs))
  exact ⟨h2, (hc e).trans ((mul_le_mul_of_nonneg_left h2 hk).trans_eq (by ring))⟩
end TAC
