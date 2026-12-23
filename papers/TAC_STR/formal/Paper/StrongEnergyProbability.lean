import Paper.AuxiliarySource
import Paper.ComparisonAssembly
set_option autoImplicit false
namespace GramCov.ScoreComparison
open Matrix RLS Real MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators MatrixOrder ProbabilityTheory

theorem conditional_lower_transfer {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (A B ell : ℕ → Ω → ℝ) (Remainder : Ω → ℝ) (τ : Ω → WithTop ℕ)
    (G : Set Ω) (hG : MeasurableSet G) (C0 C1 cAux Raux η0 η1 : ℝ) (hC0 : 0<C0)
    (hupper : ∀ᵐω∂μ,ω∈G→∀N : ℕ,(N:WithTop ℕ)≤τ ω→
      B N ω≤C0*A N ω+C1*ell N ω+Remainder ω)
    (hAuxMeas : MeasurableSet {ω|∃N : ℕ,B N ω<cAux*ell N ω-Raux})
    (hBadMeas : MeasurableSet {ω|∃N : ℕ,(N:WithTop ℕ)≤τ ω ∧
      A N ω<((cAux-C1)*ell N ω-Raux-Remainder ω)/C0})
    (hGprob : μ[Gᶜ.indicator (fun _=>(1:ℝ))|ℱ 0]≤ᵐ[μ]fun _=>η0)
    (hAuxProb : μ[({ω|∃N : ℕ,B N ω<cAux*ell N ω-Raux}).indicator (fun _=>(1:ℝ))|ℱ 0]≤ᵐ[μ]fun _=>η1) :
    μ[({ω|∃N : ℕ,(N:WithTop ℕ)≤τ ω ∧
      A N ω<((cAux-C1)*ell N ω-Raux-Remainder ω)/C0}).indicator (fun _=>(1:ℝ))|ℱ 0]≤ᵐ[μ]
      fun _=>η0+η1 := by
  classical
  let bad:= {ω|∃N : ℕ,(N:WithTop ℕ)≤τ ω ∧A N ω<((cAux-C1)*ell N ω-Raux-Remainder ω)/C0}
  let aux:= {ω|∃N : ℕ,B N ω<cAux*ell N ω-Raux}
  have hdom:bad.indicator (fun _=>(1:ℝ))≤ᵐ[μ]fun ω=>
      Gᶜ.indicator (fun _=>(1:ℝ)) ω+aux.indicator (fun _=>(1:ℝ)) ω:=by
    filter_upwards [hupper] with ω hu
    by_cases hb:ω∈bad
    · rw [Set.indicator_of_mem hb]
      by_cases hg:ω∈G
      · have haux:ω∈aux:=by
          obtain ⟨N,hN,hA⟩:=hb
          refine ⟨N,?_⟩
          have hup:=hu hg N hN
          have hh: A N ω*C0<(cAux-C1)*ell N ω-Raux-Remainder ω:=
            (lt_div_iff₀ hC0).mp hA
          nlinarith
        rw [Set.indicator_of_mem haux,Set.indicator_of_notMem (show ω∉Gᶜ by simpa using hg)]
        norm_num
      · rw [Set.indicator_of_mem (show ω∈Gᶜ from hg)]
        exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _=>zero_le_one) ω)
    · rw [Set.indicator_of_notMem hb]
      exact add_nonneg (Set.indicator_nonneg (fun _ _=>zero_le_one) ω)
        (Set.indicator_nonneg (fun _ _=>zero_le_one) ω)
  have hgint:= (integrable_const (μ:=μ) (1:ℝ)).indicator hG.compl
  have haint:= (integrable_const (μ:=μ) (1:ℝ)).indicator hAuxMeas
  have hm:=condExp_mono (m:=ℱ 0) ((integrable_const (μ:=μ) (1:ℝ)).indicator hBadMeas)
    (hgint.add haint) hdom
  have hs:=condExp_add hgint haint (ℱ 0)
  filter_upwards [hm,hs,hGprob,hAuxProb] with ω hm hs hg ha
  change μ[bad.indicator (fun _=>(1:ℝ))|ℱ 0] ω≤
    μ[(fun ω=>Gᶜ.indicator (fun _=>(1:ℝ)) ω+aux.indicator (fun _=>(1:ℝ)) ω)|ℱ 0] ω at hm
  change μ[(fun ω=>Gᶜ.indicator (fun _=>(1:ℝ)) ω+aux.indicator (fun _=>(1:ℝ)) ω)|ℱ 0] ω=
    μ[Gᶜ.indicator (fun _=>(1:ℝ))|ℱ 0] ω+μ[aux.indicator (fun _=>(1:ℝ))|ℱ 0] ω at hs
  rw [hs] at hm
  exact hm.trans (add_le_add hg ha)

end GramCov.ScoreComparison
