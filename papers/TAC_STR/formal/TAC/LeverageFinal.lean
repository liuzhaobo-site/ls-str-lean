import TAC.Exclusion
import TAC.Integrated
namespace TAC
open Paper002 Paper002.Moment.BurstWindow Matrix Filter MeasureTheory
open scoped ProbabilityTheory Topology
set_option maxHeartbeats 4000000
universe u

-- main.tex 223–258. Rule out unbounded bad times for arbitrary fixed constants.
theorem exclude_times (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q) (hI : s.1.2.PosDef)
    (r w : ℕ → ℝ) (W : ℝ) (hw0 : 0 ≤ W)
    (hw : ∀ᶠ t : ℕ in atTop, ∑ i ∈ Finset.range t, w i^2 ≤ W*t)
    (c : ℝ) (hc : 0 < c) (hB : impulseInputPolynomial p q θ ≠ 0) :
    let φ := closedTrajectory p q θ s r w
    let g := gain s.1.2 φ
    let L := fun i => smallestEigenvalue (by omega) (information s.1.2 φ i)
      (information_positive_all _ φ hI i).isHermitian
    let H := fun n => (Finset.range (n+1)).sup' (by simp) (fun i => if i < n then g i else 0)
    DirectionBound p q θ φ c → ∀ A B C : ℝ, 0 < A → 0 < B → 0 < C →
      ∀ᶠ n : ℕ in atTop, regressorEnergy φ (2*n) ≤ A*n → L (2*n) ≤ B*Real.log n → C*H n < Real.log n := by
  intro φ g L H hd A B C ha hb hc'
  rw [eventually_atTop]
  by_contra! h
  choose t ht he hl hh using h
  have ht' : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_id
  obtain ⟨v,u,j,hj,hv,hu,hv'⟩ := minimal_projection (by omega) _ hI φ (fun k => 2*t k)
  let T := t ∘ j
  have hT := ht'.comp hj.tendsto_atTop
  obtain ⟨n,hn,hg,hg'⟩ := maximizing_times g T hT C hc' (Eventually.of_forall fun k => hh (j k))
  refine selected_exclusion p q θ s hI r w W hw0 hw c hc hB (v ∘ j) u hv hu
    (fun k => (hv' (j k)).1) T n hT hn A B (B*C) ha hb (by positivity) hd hg ?_
  filter_upwards [hg'] with k hk
  exact ⟨hk.1,he (j k), (hv' (j k)).2.trans (hl (j k)), by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hk.2 hb.le⟩

-- main.tex 170–173, 223–258. Closed-loop consequence of the noise assumptions.
theorem leverage_final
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
      (fun ω=>ENNReal.ofReal (|w j ω|^ν)) ω≤ENNReal.ofReal K) :
    let run := fun n ω => closedRun p q truth s_init (fun j => r j ω) (fun j => w j ω) n
    let v := fun ω => closedTrajectory p q truth s_init (fun j => r j ω) (fun j => w j ω)
    let a := fun ω => regressorEnergy (v ω)
    let h := fun ω n => leverage (run n ω).1.2 (v ω n)
    let H := fun ω n => (Finset.range (n+1)).sup' (by simp) (fun i => if i < n then h ω i else 0)
    let M := fun ω => information s_init.1.2 (v ω)
    let L := fun ω n => Paper002.Moment.BurstWindow.smallestEigenvalue (by omega)
      (M ω n) (information_positive_all _ (v ω) hI n).isHermitian
    (∀ᵐ ω ∂μ, ∀ A B C : ℝ, 0 < A → 0 < B → 0 < C →
      ∀ᶠ n : ℕ in atTop, a ω (2*n) ≤ A*n → L ω (2*n) ≤ B*Real.log n → C*H ω n < Real.log n) := by
  intro run v a h H M L
  let F := fullReferenceFiltration r w hr hw
  have hw' := full_reference_innovation_measurable r w hr hw
  have hd := plant_direction_bound μ F w hw' σ ν hσ hν hvar hhigh hmean p q truth s_init r
  have hs := Paper002.Moment.GenuineNoise.genuine_noise_square_strong_law μ F w hw' σ ν hσ hν hvar hhigh
  have hB : impulseInputPolynomial p q truth ≠ 0 := by
    intro hz
    rw [input_polynomial_ofFn] at hz
    have h0 := hPlantMin 0 (by simp)
    unfold GramCov.GrowthState.trueInputCoefficients at h0
    rw [hz] at h0
    simp at h0
  filter_upwards [hd,hs] with ω h1 h2
  obtain ⟨c,hc,hc'⟩ := h1
  have hw0 : ∀ᶠ t : ℕ in atTop, ∑ i ∈ Finset.range t, w i ω ^ 2 ≤ (σ^2+1)*t := by
    filter_upwards [h2.eventually (gt_mem_nhds (by linarith : σ^2 < σ^2+1)),eventually_gt_atTop 0] with t ht ht'
    exact (div_le_iff₀ (by positivity : (0:ℝ)<t)).mp ht.le
  have hh : h ω = gain s_init.1.2 (v ω) := by
    funext i
    simp only [h,run,gain,v,closed_information]
  unfold H
  rw [hh]
  exact exclude_times p q truth s_init hI (fun j => r j ω) (fun j => w j ω) _ (by positivity)
    hw0 c hc hB hc'

-- main.tex 137–143. Only the localized safe event is left.
theorem performance_from_entry (estimates :
    ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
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
      (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) j)≠0),
    let run := fun n ω => closedRun p q truth s_init (fun j => r j ω) (fun j => w j ω) n
    let v := fun ω => closedTrajectory p q truth s_init (fun j => r j ω) (fun j => w j ω)
    let F := fullReferenceFiltration r w hr hw
    let V := fun ω n => energy (run n ω).1.2 ((run n ω).1.1-truth)
    let h := fun ω n => leverage (run n ω).1.2 (v ω n)
    let M := fun ω => information s_init.1.2 (v ω)
    let L := fun ω n => Paper002.Moment.BurstWindow.smallestEigenvalue (by omega)
      (M ω n) (information_positive_all _ (v ω) hI n).isHermitian
    let D := fun ω n => Real.log (1+‖GramCov.euclideanOperator (M ω n)‖ / L ω n)

    let G := levels μ r w hr hw ν
    (∀ k, ∃ c : ℝ, 0 < c ∧ ∀ n, ∃ S : Set Ω, MeasurableSet S ∧
      (∀ᵐ ω ∂μ, ω ∈ S → ω ∈ G k → ∃ K, ∀ᶠ i in atTop, h ω i ≤ K) ∧
      (∀ᵐ ω ∂μ, ω ∈ G k →
        1+V ω n+coordinateSquare (v ω n)+D ω n ≤ c*L ω n →
        1/2 ≤ μ[S.indicator (fun _ => (1:ℝ)) | F n] ω))) : Performance.{u} := by
  apply performance_from_two_estimates
  intro Ω m μ inst p q truth hB s hI r w hr hw σ ν hσ hν hm hv hh href hd
  exact ⟨estimates μ p q truth hB s hI r w hr hw σ ν hσ hν hm hv hh href hd,
    leverage_final μ p q truth hB s hI r w hr hw σ ν hσ hν hm hv hh⟩
end TAC
