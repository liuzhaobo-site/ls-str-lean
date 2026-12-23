import LegacyPaper002.GlobalProbability
import Mathlib.Algebra.Order.Archimedean.Basic
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace GramCov.GlobalActual
open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory ENNReal Topology

-- main.tex:366: finite random positive lower and upper constants are localized by rational lower constants and integer upper constants, with one finite deterministic start time per countable member.
theorem positive_bounds_countable_localization {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (P : ℝ→ℝ→ℕ→Ω→Prop)
    (hP : ∀c C n,MeasurableSet {ω|P c C n ω})
    (hmono : ∀ω n c C d D,0<d→d≤c→C≤D→P c C n ω→P d D n ω)
    (hfinite : ∀ᵐω∂μ,∃c C : ℝ,0<c ∧ 0<C ∧ ∀ᶠn in atTop,P c C n ω) :
    let D : (ℕ×ℕ)→Set Ω:=fun i=>{ω|∀n,i.2≤n→P (1/((i.1:ℝ)+1)) ((i.1:ℝ)+1) n ω}
    (∀i,MeasurableSet (D i)) ∧ ∀ᵐω∂μ,∃i,ω∈D i := by
  dsimp only
  constructor
  · intro i
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter (fun n=>MeasurableSet.iInter (fun _=>hP _ _ n))
  · filter_upwards [hfinite] with ω hω
    obtain ⟨c,C,hc,hC,hbound⟩:=hω
    obtain ⟨n,hn⟩:=exists_nat_one_div_lt hc
    obtain ⟨r,hr⟩:=exists_nat_ge C
    obtain ⟨N,hN⟩:=eventually_atTop.mp hbound
    let j:=max n r
    have hnj : (n:ℝ)+1≤(j:ℝ)+1:=by
      have hh : n≤j:=Nat.le_max_left n r
      exact_mod_cast Nat.add_le_add_right hh 1
    have hjc : 1/((j:ℝ)+1)≤c:=
      (one_div_le_one_div_of_le (by positivity : 0<(n:ℝ)+1) hnj).trans hn.le
    have hCj : C≤(j:ℝ)+1:=by
      apply hr.trans
      have hh : r≤j:=Nat.le_max_right n r
      have hh' : (r:ℝ)≤j:=by exact_mod_cast hh
      linarith
    refine ⟨(j,N),?_⟩
    intro k hk
    exact hmono ω k c C _ _ (by positivity) hjc hCj (hN k hk)

-- Combining an additional countable family with the actual original reference/moment localization preserves the original cover and exact moment-coupling condition.
theorem source_augmented_localization {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Countable I]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r w : ℕ→Ω→ℝ)
    (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j)) (s ν : ℝ) (hs : 0≤s) (hsν : s≤ν)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,
      Paper002.positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
        (fun x=>ENNReal.ofReal (|w j x|^ν)) ω≤ENNReal.ofReal K)
    (B : I→Set Ω) (hB : ∀i,MeasurableSet[⨆n,Paper002.fullReferenceFiltration r w hr hw n] (B i))
    (hcover : ∀ᵐω∂μ,∃i,ω∈B i) :
    let D : ((ℕ×ℕ)×I)→Set Ω:=fun i=>
      Paper002.jointLocalization μ (Paper002.fullReferenceFiltration r w hr hw) r w s i.1∩B i.2
    (∀i,MeasurableSet[⨆n,Paper002.fullReferenceFiltration r w hr hw n] (D i)) ∧
    (∀i,∀ω∈D i,ω∈Paper002.momentLocalization μ (Paper002.fullReferenceFiltration r w hr hw) w s i.1.2) ∧
    ∀ᵐω∂μ,∃i,ω∈D i := by
  dsimp only
  refine ⟨fun i=>(Paper002.joint_localization_measurable μ r w hr hw s i.1).inter (hB i.2),?_,?_⟩
  · exact fun _ _ h=>h.1.2
  · filter_upwards [Paper002.joint_localization_cover μ r w hr hw s ν hs hsν href hhigh,hcover] with ω hj hb
    obtain ⟨j,hj⟩:=hj
    obtain ⟨i,hi⟩:=hb
    exact ⟨(j,i),hj,hi⟩

end GramCov.GlobalActual
