import TAC.Uniform12
import TAC.Remark12
import TAC.Local12
namespace TAC
open Asymptotics Paper002 Paper002.Moment Paper002.Moment.BurstWindow MeasureTheory Filter Matrix Real Finset
open scoped ProbabilityTheory Topology
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000
universe u
-- main.tex 196–206. Uniform constants chosen before the probability space.
theorem lemma_two_uniform (p q : ℕ) (θ : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q θ)).map Complex.ofRealHom).eval z≠0)
    (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (k : ℕ) (Δ : ℝ) (hΔ : 0 < Δ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ Δ^2/16 ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Paper002.ClosedState p q) (hi : s.1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (hm : ∀j,μ[w j|Paper002.fullReferenceFiltration r w hr hw j]=ᵐ[μ]fun _=>0)
    (hv : ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (hlev : ∀ᵐ ω ∂μ, ω ∈ levels μ r w hr hw ν k)
    (hd : ∀ᵐ ω ∂μ, ∀ j, closedGain p q
      (closedRun p q θ s (fun l => r l ω) (fun l => w l ω) j) ≠ 0),
    let run := fun n ω => closedRun p q θ s (fun j => r j ω) (fun j => w j ω) n
    let v := fun ω => closedTrajectory p q θ s (fun j => r j ω) (fun j => w j ω)
    let V := fun ω n => energy (run n ω).1.2 ((run n ω).1.1-θ)
    let M := fun ω => information s.1.2 (v ω)
    let L := fun ω n => smallestEigenvalue (by omega) (M ω n)
      (information_positive_all _ (v ω) hi n).isHermitian
    let D := fun ω n => Real.log (1+‖GramCov.euclideanOperator (M ω n)‖ / L ω n)
    let ε := fun ω => closedResidual p q θ s (fun j => r j ω) (fun j => w j ω)
    let F := fullReferenceFiltration r w hr hw
    let err := fun n ω => ‖WithLp.toLp 2 ((run n ω).1.1-θ)‖
    ∀ n : ℕ, ∀ᵐ ω ∂μ,
      1+V ω n+GuoBursts.physicalHistorySquare p q (run n ω)+D ω n ≤ a₀*L ω n →
      1/2 ≤ μ[({x | (∃ z : ℚ, (z:ℝ) < Δ ∧ ∀ i ≥ n, err i x ≤ z) ∧
        (fun t => ∑ j ∈ range t, ε x j^2) =O[atTop] (fun t => Real.log (t:ℝ))}.indicator
        (fun _ => (1:ℝ))) | F n] ω := by
  rcases Nat.eq_zero_or_pos p with hp|hp
  · subst p
    have ht0 : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
    have ht1 : ∀ᶠ x in 𝓝[>] (0:ℝ), x < Δ := eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hΔ)
    obtain ⟨δ,hδ,hlt,h⟩ := (ht0.and (ht1.and (remark_two12.{u} q θ hB ν hν))).exists
    obtain ⟨R,c,_,hc,he⟩ := h k
    obtain ⟨a,ha,ha',hac,ht⟩ := half_threshold12 R c ν δ hc hν hδ
    refine ⟨a,ha,ha'.trans (by nlinarith),?_⟩
    intro Ω mΩ μ inst s hi r w hr hw hm hv hlev hd run v V M L D ε F err n
    let G := fun b : ℝ => {x | (∃ z : ℚ, (z:ℝ) < b ∧ ∀ i ≥ n, err i x ≤ z) ∧
        (fun t => ∑ j ∈ range t, ε x j^2) =O[atTop] (fun t => Real.log (t:ℝ))}
    have hG (b : ℝ) : MeasurableSet (G b) := by
      unfold G
      rw [Set.setOf_and]
      refine MeasurableSet.inter ?_ (Nonexit.bigO_set _ (fun t => Finset.measurable_fun_sum _ fun j _ =>
        ((closed_residual_adapted 0 q θ s r w hr hw j).mono (F.le j) le_rfl).pow_const 2))
      simp only [Set.setOf_exists,Set.setOf_and,Set.setOf_forall]
      exact MeasurableSet.iUnion fun z => MeasurableSet.inter (measurableSet_lt measurable_const measurable_const) <|
        MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
          measurableSet_le (euclidean_norm_measurable _
            (((closed_run_adapted 0 q θ s r w hr hw i).mono (F.le i) le_rfl).fst.fst.sub measurable_const))
            measurable_const
    have hu := condExp_mono (m := F n)
      ((integrable_const (μ := μ) (1:ℝ)).indicator (hG δ)) ((integrable_const (1:ℝ)).indicator (hG Δ))
      (ae_of_all μ fun ω => Set.indicator_le_indicator_of_subset (show G δ ⊆ G Δ from by
        rintro x ⟨⟨z,hz,hx⟩,he⟩
        exact ⟨⟨z,hz.trans hlt,hx⟩,he⟩) (fun _ => zero_le_one) ω)
    filter_upwards [hu,he μ s hi r w hr hw σ hσ hm hv hlev hd n] with ω hu hprob
    intro hi'
    have hl : 0 < L ω n := GramCov.FirCooling.smallest_eigenvalue_positive (by omega) _ _
      (information_positive_all _ (v ω) hi n)
    have hv' : 0 ≤ V ω n := by
      simpa [energy,V] using (closed_information_positive 0 q θ s hi (fun i => r i ω)
        (fun i => w i ω) n).posSemidef.2 ((run n ω).1.1-θ)
    have hh := GuoBursts.physical_history_square_nonneg 0 q (run n ω)
    have hD : 0 ≤ D ω n := log_nonneg (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hl.le))
    exact (ht _ (by linarith)).trans ((hprob (by linarith [mul_le_mul_of_nonneg_right hac hl.le])
      (by linarith [mul_le_mul_of_nonneg_right ha' hl.le])).trans hu)
  · exact arx_uniform12 p q θ hB σ ν hσ hν hp k Δ hΔ
end TAC
