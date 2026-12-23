import Paper.SourceWeightedLS
import Paper.ConditionalNoiseEvents
import Paper.LocalNoiseEnvelope

set_option autoImplicit false
set_option maxHeartbeats 2400000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment GramCov.GrowthState
open GramCov.FrozenDerivative GramCov.FrozenTracking GramCov.SourceWeak
open scoped BigOperators ProbabilityTheory ENNReal
namespace GramCov.LocalEnergy

theorem physical_history_measurable {Ω : Type*} [MeasurableSpace Ω] (p q : ℕ)
    (s : Ω→Paper002.ClosedState p q) (hs : Measurable s) :
    Measurable (fun ω=>physicalHistory p q (s ω)) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simpa only [physicalHistory,Fin.append_left] using (measurable_pi_apply j.val).comp hs.snd.fst
  · simpa only [physicalHistory,Fin.append_right] using (measurable_pi_apply j.val).comp hs.snd.snd

theorem initial_coordinate_energy_measurable {Ω : Type*} [MeasurableSpace Ω] (p q m k : ℕ)
    (truth : Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s : Ω→Paper002.ClosedState p q) (hs : Measurable s) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let e:=fun ω=>coordinateVector (canonicalError p q m k truth (s ω).1.1 Ac Bc S W hbij)
    Measurable (fun ω=>e ω ⬝ᵥ((Γᵀ*(s ω).1.2*Γ)*ᵥe ω)) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  have he:=coordinate_vector_measurable _ (canonical_error_measurable p q m k truth _ Ac Bc S W hbij hs.fst.fst)
  have hA:=fixed_congruence_measurable Γ _ hs.fst.snd
  exact Paper002.measurable_dot_product _ _ _ he (Paper002.measurable_matrix_mulVec _ _ _ hA he)

theorem source_noise_envelope_good_event {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (ρ s γ K Aenv : ℝ) (hρ : 0≤ρ) (hρ1 : ρ<1) (hs : 2<s) (hγ : 1<γ*s/2)
    (hK : 0≤K) (hA : 0<Aenv) (b : ℕ) (w : ℕ→Ω→ℝ)
    (hw : ∀j,Measurable[F (j+1)] (w j))
    (hhigh : ∀j,positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)
    (L : Ω→ℝ) (hLm : Measurable[F 0] L) (hL : ∀ω,1≤L ω) :
    ∃G : Set Ω,MeasurableSet G ∧
      ((fun ω=>1-(K*((1-ρ)⁻¹)^s*(1+1/(γ*s/2-1)))/(Aenv^(s/2)*(L ω)^(γ*s/2-1)))≤ᵐ[μ]
        μ[G.indicator (fun _=>(1:ℝ))|F 0]) ∧
      ∀ω∈G,∀j,(noiseEnvelope ρ w (j+b) ω)^2≤Aenv*(L ω+(j:ℝ))^γ := by
  let E : Set Ω := {ω | ∃j : ℕ,Aenv*(L ω+(j:ℝ))^γ<(noiseEnvelope ρ w (j+b) ω)^2}
  have hE : MeasurableSet E:=by
    simp only [E,Set.setOf_exists]
    exact MeasurableSet.iUnion (fun j=>measurableSet_lt
      (measurable_const.mul (((hLm.mono (F.le 0) le_rfl).add_const (j:ℝ)).pow_const γ))
      (((noise_envelope_adapted F ρ w hw (j+b)).mono (F.le (j+b)) le_rfl).pow_const 2))
  have hp:=source_noise_envelope_probability μ F ρ s γ K Aenv hρ hρ1 hs hγ hK hA b w hw hhigh L hLm hL
  have hc:=@Paper002.conditional_complement Ω (F 0) mΩ μ _ (F.le 0) E hE
  refine ⟨Eᶜ,hE.compl,?_,?_⟩
  · filter_upwards [hp,hc] with ω hp hc
    rw [hc]
    linarith
  · intro ω hω j
    exact le_of_not_gt (fun hj=>hω ⟨j,hj⟩)

end GramCov.LocalEnergy
