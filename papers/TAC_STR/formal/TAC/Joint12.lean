import TAC.Weighted11
import TAC.Sum11
import TAC.Radius11
import TAC.Stratum11
import TAC.Entry11
namespace TAC
open Asymptotics Paper002 Paper002.Moment Paper002.Moment.BurstWindow MeasureTheory Filter Matrix Real Finset
open scoped ProbabilityTheory
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
universe u
-- main.tex 196–206, 664–666. Pass from any measurable success event to the stated joint event.
theorem joint12 {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (t : ℕ) (G : Set Ω)
    (localCond : Ω → Prop) (r V h : Ω → ℕ → ℝ) (e err : ℕ → Ω → ℝ)
    (δ b₀ : ℝ) (hd : b₀ < δ) (P : Ω → ℝ) (he : ∀ n, Measurable (e n)) (herr : ∀ n, Measurable (err n))
    (hm : MeasurableSet G)
    (hp : ∀ᵐ ω ∂μ, localCond ω → P ω ≤ μ[G.indicator (fun _ => (1:ℝ)) | F t] ω)
    (hle : ∀ᵐ ω ∂μ, ω ∈ G →
      (∀ n ≥ t, err n ω ≤ b₀) ∧ ∃ H, ∀ᶠ n in atTop, h ω n ≤ H)
    (hr : ∀ ω n, 0 ≤ r ω n) (hv : ∀ ω n, 0 ≤ V ω n) (hh : ∀ ω n, 0 ≤ h ω n)
    (hls : ∀ᵐ ω ∂μ, (r ω =O[atTop] (fun n => (n:ℝ)+ ∑ j ∈ Finset.range n, e j ω^2)) ∧
       ((fun n => V ω n + ∑ j ∈ Finset.range n, e j ω^2 / (1+h ω j)) =O[atTop]
        (fun n => Real.log (Real.exp 1+r ω n)))) :
    ∀ᵐ ω ∂μ, localCond ω →
      P ω ≤ μ[({x | (∃ b : ℚ, (b:ℝ) < δ ∧ ∀ n ≥ t, err n x ≤ b) ∧
        (fun n => ∑ j ∈ Finset.range n, e j x^2) =O[atTop] (fun n => Real.log (n:ℝ))}.indicator
        (fun _ => (1:ℝ))) | F t] ω := by
  have hset : MeasurableSet {x | (∃ b : ℚ, (b:ℝ) < δ ∧ ∀ n ≥ t, err n x ≤ b) ∧
        (fun n => ∑ j ∈ Finset.range n, e j x^2) =O[atTop] (fun n => Real.log (n:ℝ))} := by
    rw [Set.setOf_and]
    refine MeasurableSet.inter ?_ (Nonexit.bigO_set _ (fun n => Finset.measurable_fun_sum _ fun i _ =>
      (he i).pow_const 2))
    simp only [Set.setOf_exists,Set.setOf_and,Set.setOf_forall]
    exact MeasurableSet.iUnion fun b => MeasurableSet.inter (measurableSet_lt measurable_const measurable_const) <|
      MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
        measurableSet_le (herr n) measurable_const
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (show b₀ < δ by exact hd)
  have hu := condExp_mono (m := F t)
    ((integrable_const (μ := μ) (1:ℝ)).indicator hm) ((integrable_const (1:ℝ)).indicator hset)
    (by
      filter_upwards [hle,hls] with ω hg hs
      simp only [Set.indicator, Set.mem_setOf_eq]
      split_ifs with hG hx hx
      · exact le_rfl
      · obtain ⟨her,H,hH⟩ := hg hG
        exact (hx ⟨⟨b,hb',fun n hn => (her n hn).trans hb.le⟩,
          (Nonexit.bounded_leverage _ _ (fun j => e j ω) _ (hr ω) (hv ω) (hh ω)
            hs.1 hs.2 H hH).1⟩).elim
      · norm_num
      · exact le_rfl)
  filter_upwards [hp,hu] with ω h1 h2 using fun hc => (h1 hc).trans h2

-- main.tex 196–206, 664–666. Apply Lemma 1 to the original path including the finite past.
theorem local_joint12
    {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q : ℕ) (truth : Vec (p+(q+1)))
    (hPlantMin : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s_init : Paper002.ClosedState p q) (hI : s_init.1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hmean : ∀j,μ[w j|Paper002.fullReferenceFiltration r w hr hw j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (|w j ω|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (hdefined : ∀ᵐω∂μ,∀j,Paper002.closedGain p q
      (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) j)≠0)

    (t : ℕ) (G : Set Ω) (hG : MeasurableSet G) (P : Ω → ℝ) (I : Ω → Prop)
    (δ b : ℝ) (hb : b < δ) :
    let run := fun n ω => closedRun p q truth s_init (fun j => r j ω) (fun j => w j ω) n
    let v := fun ω => closedTrajectory p q truth s_init (fun j => r j ω) (fun j => w j ω)
    let ε := fun ω => closedResidual p q truth s_init (fun j => r j ω) (fun j => w j ω)
    let F := fullReferenceFiltration r w hr hw
    let err := fun n ω => ‖WithLp.toLp 2 ((run n ω).1.1-truth)‖
    (∀ᵐ ω ∂μ, I ω → P ω ≤ μ[G.indicator (fun _ => (1:ℝ)) | F t] ω) →
    (∀ᵐ ω ∂μ, ω ∈ G → (∀ n ≥ t, err n ω ≤ b) ∧
      ∃ H, ∀ᶠ i in atTop, leverage (run i ω).1.2 (v ω i) ≤ H) →
    ∀ᵐ ω ∂μ, I ω →
      P ω ≤ μ[({x | (∃ z : ℚ, (z:ℝ) < δ ∧ ∀ n ≥ t, err n x ≤ z) ∧
        (fun n => ∑ j ∈ range n, ε x j^2) =O[atTop] (fun n => Real.log (n:ℝ))}.indicator
        (fun _ => (1:ℝ))) | F t] ω := by
  intro run v ε F err hp hs
  have hi ω j : (run j ω).1.2.PosDef := closed_information_positive p q truth s_init hI _ _ j
  refine joint12 μ F t G I (fun ω => regressorEnergy (v ω))
    (fun ω j => energy (run j ω).1.2 ((run j ω).1.1-truth))
    (fun ω j => leverage (run j ω).1.2 (v ω j)) (fun j ω => ε ω j) err δ b hb P
    (fun n => (closed_residual_adapted p q truth s_init r w hr hw n).mono (F.le n) le_rfl)
    (fun n => euclidean_norm_measurable _
      (((closed_run_adapted p q truth s_init r w hr hw n).mono (F.le n) le_rfl).fst.fst.sub measurable_const))
    hG hp hs (fun _ _ => add_nonneg zero_le_one (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
    (fun ω j => by simpa [energy] using (hi ω j).posSemidef.2 ((run j ω).1.1-truth))
    (fun ω j => leverage_nonnegative _ _ (hi ω j))
    (ls_rates μ p q truth hPlantMin s_init hI r w hr hw σ ν hσ hν hmean hvar hhigh href hdefined)
end TAC
