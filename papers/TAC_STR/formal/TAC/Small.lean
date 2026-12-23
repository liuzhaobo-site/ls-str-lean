import Paper.LiteratureGuoBounds
import LegacyPaper002.EndpointFinal
import LegacyPaper002.GuoBurstsFinal
namespace TAC
open MeasureTheory Filter Asymptotics Paper002 Paper002.Moment
open scoped ProbabilityTheory ENNReal
set_option maxHeartbeats 4000000
universe u
-- main.tex 262-270. Localize at inaccurate gains using the endpoint estimates.
theorem small_subsequence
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
      (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) j)≠0) :
    ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ n ≥ N, (∑ j ∈ Finset.range n,(closedResidual p q truth s_init (fun i=>r i ω) (fun i=>w i ω) j)^2) ≤ (n:ℝ)/4 := by
  have hb : truth (Fin.natAdd p 0)≠0:=by
    have hz:=hPlantMin 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero,GramCov.GrowthState.trueInputCoefficients] using hz
  let F := fullReferenceFiltration r w hr hw
  have hr' (j) : Measurable[F 0] (r j) := full_reference_measurable r w hr hw j 0
  have hw' := full_reference_innovation_measurable r w hr hw
  have hguo := GramCov.LiteratureGuo.guo_regularized_bounds.{u}
  have ht : 2/ν < 1 := (div_lt_iff₀ (by linarith : 0<ν)).mpr (by linarith)
  obtain ⟨γ,hγ,hγ1⟩ := exists_between ht
  have hu := GuoBurstsFinal.original_bursts hguo p q truth hPlantMin μ F (fun _ => s_init) measurable_const r w hr' hw' (fun _ => hI) σ ν γ hσ hν hγ hγ1 hmean hvar hhigh href hdefined
  have hx := EndpointFinal.original_exception hguo p q truth hPlantMin μ F (fun _ => s_init) measurable_const r w hr' hw' (fun _ => hI) σ ν γ (|truth (Fin.natAdd p 0)|/2) hσ hν hγ hγ1 (by positivity) hmean hvar hhigh href hdefined
  have ho : (fun n : ℕ => (n:ℝ)^γ) =o[atTop] (fun n => (n:ℝ)) := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact fun h => absurd h (by positivity)
    · refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hγ1)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))).congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      simp only [Function.comp_apply, neg_sub, Real.rpow_sub (by positivity : (0:ℝ)<n), Real.rpow_one]
  filter_upwards [hu,hx] with ω hburst hex
  let R := fun n => ∑ j ∈ Finset.range n,(closedResidual p q truth s_init (fun i=>r i ω) (fun i=>w i ω) j)^2
  intro N
  have aux (n : ℕ) (h : ‖R n‖ ≤ (1/4:ℝ)*‖(n:ℝ)‖) : R n ≤ (n:ℝ)/4 := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg n), Real.norm_eq_abs] at h
    linarith [le_abs_self (R n)]
  by_cases hR : R =o[atTop] (fun n : ℕ => (n:ℝ))
  · obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop N).and (hR.def (by norm_num : (0:ℝ)<1/4))).exists
    exact ⟨n,hn,aux n h⟩
  · have hsmall := hex.2.1.trans_isLittleO (ho.mono inf_le_left)
    have he := eventually_inf_principal.mp (hsmall.def (by norm_num : (0:ℝ)<1/4))
    obtain ⟨n,⟨hb',_⟩,hn,h⟩ := ((hburst hR).and_eventually ((eventually_ge_atTop N).and he)).exists
    exact ⟨n,hn,aux n (h hb')⟩
end TAC
