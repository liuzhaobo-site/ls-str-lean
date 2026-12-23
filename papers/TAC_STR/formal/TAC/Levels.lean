import TAC.Small
namespace TAC
open MeasureTheory Paper002
universe u
variable {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j)) (ν : ℝ)

def levels (k : ℕ) : Set Ω :=
  {ω | ∀ j, |r j ω| ≤ (k:ℝ) ∧ positiveConditionalMoment (fullReferenceFiltration r w hr hw j) μ
    (fun x => ENNReal.ofReal (|w j x|^ν)) ω ≤ ENNReal.ofReal (k:ℝ)}

theorem levels_measurable (k : ℕ) :
    MeasurableSet[⨆ n, fullReferenceFiltration r w hr hw n] (levels μ r w hr hw ν k) := by
  let F := fullReferenceFiltration r w hr hw
  unfold levels
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro j
  have ha : Measurable[⨆ n, F n] (r j) :=
    (full_reference_measurable r w hr hw j 0).mono (le_iSup F 0) le_rfl
  have hb : Measurable[⨆ n, F n] (positiveConditionalMoment (F j) μ
      (fun x => ENNReal.ofReal (|w j x|^ν))) :=
    (positive_moment_measurable _ μ _).mono (le_iSup F j) le_rfl
  exact (measurableSet_le (continuous_abs.measurable.comp ha) measurable_const).inter (measurableSet_le hb measurable_const)

theorem levels_cover
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,positiveConditionalMoment (fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (|w j ω|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y) :
    ∀ᵐ ω ∂μ, ∃ k, ω ∈ levels μ r w hr hw ν k := by
  filter_upwards [hhigh,href] with ω hω hy
  obtain ⟨K,_,hK⟩ := hω
  obtain ⟨Y,hY⟩ := hy
  obtain ⟨k,hk⟩ := exists_nat_gt (max K Y)
  exact ⟨k, fun j => ⟨(hY j).trans ((le_max_right K Y).trans hk.le),
    (hK j).trans (ENNReal.ofReal_le_ofReal ((le_max_left K Y).trans hk.le))⟩⟩
end TAC
