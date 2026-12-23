import TAC.Actual9
import TAC.ArxDet
namespace TAC
open Paper002 Paper002.Moment GramCov.NoiseSquare MeasureTheory Matrix
open scoped ENNReal ProbabilityTheory
set_option maxHeartbeats 2000000
-- main.tex 342–357. Uniform over deterministic restarts and all prefixes before exit.
def logEnergy9 (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (r w : ℕ → ℝ) (t k : ℕ) (σ ν L : ℝ) : Prop :=
  let a := min (ν/2) 2
  let run := closedRun p q θ s r w
  let h := fun j => leverage (run (t+j)).1.2 (closedTrajectory p q θ s r w (t+j))
  let V := fun i => energy (run i).1.2 ((run i).1.1 - θ)
  let ε := min 1 (1/(8*(1+σ^2)))
  ∀ n, (∀ j < n, h j ≤ 1) →
    V (t+n) + (∑ j ∈ Finset.range n, closedResidual p q θ s r w (t+j)^2)/4 ≤ V t +
      3*ε^3*L + (σ^2+ε^3*(centeredMomentConstant (σ^2) a * (1+k))) *
      (2 * Real.log ((run (t+n)).1.2.det / (run t).1.2.det))

theorem energy_good9 {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (hI : s.1.2.PosDef) (r w : ℕ → Ω → ℝ) (hr : ∀ i, Measurable (r i)) (hw : ∀ i, Measurable (w i))
    (σ ν : ℝ) (hν : 2 < ν) (k : ℕ) :
    let f := fullReferenceFiltration r w hr hw
    (∀ i, μ[w i | f i] =ᵐ[μ] fun _ => 0) →
    (∀ i, positiveConditionalMoment (f i) μ (fun ω => ENNReal.ofReal (w i ω^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) →
    ∃ J : ℝ, 1 ≤ J ∧ ∀ (t : ℕ) (L : ℝ), J ≤ L →
    ∃ D : Set Ω, MeasurableSet D ∧
      (∀ᵐ ω ∂μ, μ[D.indicator (fun _ => (1:ℝ)) | f t] ω ≤ 1/12) ∧
      ∀ ω ∉ D, ω ∈ levels μ r w hr hw ν k →
       (∀ i, closedGain p q (closedRun p q θ s (fun l => r l ω) (fun l => w l ω) i) ≠ 0) →
       logEnergy9 p q θ s (fun l => r l ω) (fun l => w l ω) t k σ ν L := by
  intro f hm hv
  let ε := min 1 (1/(8*(1+σ^2)))
  have he : 0 < ε := by unfold ε; positivity
  have h1 := pow_le_of_le_one he.le (show ε ≤ 1 from min_le_left _ _) (by decide : (3:ℕ) ≠ 0)
  have hs := (le_div_iff₀ (by positivity : 0 < 8*(1+σ^2))).mp (h1.trans (min_le_right _ _))
  obtain ⟨J,hJ,hu⟩ := square_threshold 2 ε (by norm_num) he
  obtain ⟨H,_,hu'⟩ := square_threshold (min (ν/2) 2) ε (lt_min (by linarith) (by norm_num)) he
  refine ⟨max J H,hJ.trans (le_max_left _ _),?_⟩
  intro t L h
  obtain ⟨hj,hh⟩ := max_le_iff.mp h
  exact restart_energy μ t p q θ s hI r w hr hw σ ν L ε hν (by linarith) he k hm
    (by linarith [pow_pos he 3]) (hu L hj) hv (hu' L hh)
end TAC
