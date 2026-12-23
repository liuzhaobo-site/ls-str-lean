import Paper.LSProbability

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.LocalEnergy

theorem uniform_noise_energy_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v s K η : ℝ) (hv : 0<v)
    (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hη : 0<η) :
    ∃ R : ℝ,0≤R ∧ ∀ (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ),
      (∀ j,Measurable[F (j+1)] (w j)) →
      (∀ j,μ[(fun ω => w j ω^2)|F j]=ᵐ[μ] fun _ => v) →
      (∀ j,positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]
        fun _ => ENNReal.ofReal K) →
      (fun _ => 1-η)≤ᵐ[μ] μ[({ω | ∀ N : ℕ,(∑ j ∈ Finset.range N,w j ω^2)≤
        (v+1)*(N : ℝ)+R}).indicator (fun _ => (1 : ℝ))|F 0] := by
  classical
  obtain ⟨R,hR,happly⟩ := GramCov.PredictableClock.ls_centered_noise_high_probability
    μ v s K 1 η hv hs hs4 hK zero_lt_one hη
  refine ⟨2*R,by positivity,?_⟩
  intro F w hw hvar hhigh
  let E : Set Ω := {ω | ∀ N : ℕ,|∑ j ∈ Finset.range N,
    (1 : ℝ)/(1+1)*(w j ω^2-v)|≤(∑ _j ∈ Finset.range N,(1 : ℝ)/(1+1))+R}
  let G : Set Ω := {ω | ∀ N : ℕ,(∑ j ∈ Finset.range N,w j ω^2)≤(v+1)*(N : ℝ)+2*R}
  have hwm (j : ℕ) : Measurable (w j) := (hw j).mono (F.le (j+1)) le_rfl
  have hE : MeasurableSet E := by
    simp only [E,Set.setOf_forall]
    exact MeasurableSet.iInter fun N => measurableSet_le
      (continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ =>
        measurable_const.mul ((hwm j).pow_const 2 |>.sub_const v))) measurable_const
  have hG : MeasurableSet G := by
    simp only [G,Set.setOf_forall]
    exact MeasurableSet.iInter fun N => measurableSet_le
      (Finset.measurable_sum _ fun j _ => (hwm j).pow_const 2) measurable_const
  have hp := happly F (fun _ _ => 1) w (fun _ => measurable_const) (fun _ _ => zero_le_one)
    hw hvar hhigh
  have hsub : E ⊆ G := by
    intro ω hω N
    have h := (le_abs_self _).trans (hω N)
    have he : (∑ j ∈ Finset.range N,(1 : ℝ)/(1+1)*(w j ω^2-v))=
        ((∑ j ∈ Finset.range N,w j ω^2)-v*(N : ℝ))/2 := by
      rw [←Finset.mul_sum,Finset.sum_sub_distrib]
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring
    rw [he] at h
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
    nlinarith
  have hmono := condExp_mono (m := F 0) ((integrable_const (1 : ℝ)).indicator hE)
    ((integrable_const (1 : ℝ)).indicator hG) (ae_of_all μ fun ω => by
      by_cases he : ω ∈ E
      · rw [Set.indicator_of_mem he,Set.indicator_of_mem (hsub he)]
      · rw [Set.indicator_of_notMem he]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  have hpE : (fun _ => 1-η)≤ᵐ[μ] μ[E.indicator (fun _ => (1 : ℝ))|F 0] := by
    simpa only [E,one_mul] using hp
  exact hpE.trans hmono

end GramCov.LocalEnergy
