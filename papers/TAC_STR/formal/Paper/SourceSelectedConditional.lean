import Paper.AuxiliarySelection
import Paper.RecoveryEvents
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace GramCov.GlobalActual
open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory

-- main.tex:358-366. An initially known natural time selects the same conditional event version, without a bounded-time assumption.
theorem conditional_selected_event_identity {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (E : ℕ→Set Ω) (hE : ∀n,MeasurableSet (E n)) (t : Ω→ℕ) (ht : Measurable[m] t) :
    MeasurableSet {ω|ω∈E (t ω)} ∧
    μ[({ω|ω∈E (t ω)}).indicator (fun _=>(1:ℝ))|m]=ᵐ[μ]
      (fun ω=>μ[(E (t ω)).indicator (fun _=>(1:ℝ))|m] ω) := by
  classical
  let S : Set Ω:={ω|ω∈E (t ω)}
  have hS : MeasurableSet S:=by
    have heq : S=⋃n : ℕ,(t ⁻¹' {n})∩E n:=by
      ext ω
      simp only [S,Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff]
      exact ⟨fun h=>⟨t ω,rfl,h⟩,by rintro ⟨n,hn,he⟩;simpa only [hn] using he⟩
    rw [heq]
    exact MeasurableSet.iUnion (fun n=>(((ht.mono hm le_rfl) (measurableSet_singleton n))).inter (hE n))
  refine ⟨hS,?_⟩
  have hlocal (n : ℕ) : ∀ᵐω∂μ,t ω=n→
      (μ[S.indicator (fun _=>(1:ℝ))|m]) ω=(μ[(E n).indicator (fun _=>(1:ℝ))|m]) ω:=by
    let B : Set Ω:=t ⁻¹' {n}
    have hB : MeasurableSet[m] B:=ht (measurableSet_singleton n)
    have heq : B.indicator (S.indicator (fun _=>(1:ℝ)))=
        B.indicator ((E n).indicator (fun _=>(1:ℝ))):=by
      funext ω
      by_cases hb : ω∈B
      · have hn : t ω=n:=hb
        simp only [Set.indicator_of_mem hb]
        simp [S,Set.indicator_apply,hn]
      · simp only [Set.indicator_of_notMem hb]
    have hs:=condExp_indicator (μ:=μ) ((integrable_const (1:ℝ)).indicator hS) hB
    have he:=condExp_indicator (μ:=μ) ((integrable_const (1:ℝ)).indicator (hE n)) hB
    rw [heq] at hs
    filter_upwards [hs,he] with ω hs he
    intro hn
    have hb : ω∈B:=hn
    simpa only [Set.indicator_of_mem hb] using hs.symm.trans he
  filter_upwards [ae_all_iff.mpr hlocal] with ω hω
  exact hω (t ω) rfl

-- Every terminal slice uses its actual later sigma field. The selected horizon is known at the base time.
theorem conditional_random_terminal_extension {Ω : Type*} (m : MeasurableSpace Ω) (F : ℕ→MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (hF : ∀n,m≤F n) (hle : ∀n,F n≤mΩ)
    (A C : ℕ→Set Ω) (hA : ∀n,MeasurableSet[F n] (A n)) (hC : ∀n,MeasurableSet (C n))
    (t : Ω→ℕ) (ht : Measurable[m] t) (b : ℝ)
    (hp : ∀n,∀ᵐω∂μ,ω∈A n→b≤μ[(C n).indicator (fun _=>(1:ℝ))|F n] ω) :
    (fun ω=>b*μ[({x|x∈A (t x)}).indicator (fun _=>(1:ℝ))|m] ω)≤ᵐ[μ]
      μ[({x|x∈A (t x)∩C (t x)}).indicator (fun _=>(1:ℝ))|m] := by
  have ha:=conditional_selected_event_identity m μ ((hF 0).trans (hle 0)) A
    (fun n=>hle n _ (hA n)) t ht
  have hac:=conditional_selected_event_identity m μ ((hF 0).trans (hle 0))
    (fun n=>A n∩C n) (fun n=>(hle n _ (hA n)).inter (hC n)) t ht
  have hb : ∀ᵐω∂μ,∀n,b*(μ[(A n).indicator (fun _=>(1:ℝ))|m]) ω≤
      (μ[(A n∩C n).indicator (fun _=>(1:ℝ))|m]) ω:=by
    apply ae_all_iff.mpr
    intro n
    exact GramCov.conditional_event_extension_lower m (F n) μ (hF n) (hle n) (A n) (C n) (hA n) (hC n) b (hp n)
  filter_upwards [ha.2,hac.2,hb] with ω ha hac hb
  rw [ha,hac]
  exact hb (t ω)

end GramCov.GlobalActual
