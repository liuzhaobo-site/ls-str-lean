import Paper.FirCoolingEvents
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Real MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal Classical
namespace GramCov.FirCooling

theorem cooling_probability_assembly {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (err V : ℕ→Ω→ℝ) (L : Ω→ℝ) (T : Ω→ℕ) (δsmall δ : ℝ)
    (hErr : ∀n,Measurable[F n] (err n)) (hVm : ∀n,Measurable[F n] (V n))
    (hLm : Measurable[F 0] L) (hT : Measurable[F 0] T)
    (E : Set Ω) (hE : MeasurableSet[F 0] E) (A R : Ω→ℝ)
    (hRm : Measurable[F 0] R) (hRi : Integrable R μ) (hRn : ∀ω,0≤R ω) :
    let Gk:=fun k=>{ω | (∀n≤k,err n ω<δsmall) ∧ V k ω≤δsmall^2*L ω/16}
    let Badk:=fun k=>{ω | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal (err (k+n) ω)}
    let BadFuture : Set Ω:={ω | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal (err (T ω+n) ω)}
    let BadCool : Set Ω:={ω | (∃n : ℕ,n≤T ω ∧ δsmall≤err n ω) ∨ δsmall^2*L ω/16<V (T ω) ω}
    (∀ᵐω∂μ,ω∈E→μ[BadCool.indicator (fun _=>(1:ℝ))|F 0] ω≤A ω)→
    (∀k : ℕ,∀ᵐω∂μ,ω∈E→T ω=k→ω∈Gk k→
      μ[(Badk k).indicator (fun _=>(1:ℝ))|F k] ω≤R ω)→
    MeasurableSet (BadCool∪BadFuture) ∧
      ∀ᵐω∂μ,ω∈E→μ[(BadCool∪BadFuture).indicator (fun _=>(1:ℝ))|F 0] ω≤A ω+(A ω+R ω) := by
  classical
  dsimp only
  let Gk:=fun k=>{ω | (∀n≤k,err n ω<δsmall) ∧ V k ω≤δsmall^2*L ω/16}
  let G : Set Ω:={ω | ω∈Gk (T ω)}
  let Badk:=fun k=>{ω | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal (err (k+n) ω)}
  let BadFuture : Set Ω:={ω | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal (err (T ω+n) ω)}
  let BadCool : Set Ω:={ω | (∃n : ℕ,n≤T ω ∧ δsmall≤err n ω) ∨ δsmall^2*L ω/16<V (T ω) ω}
  intro hFirst hPost
  obtain ⟨hGk₀,hG₀,hBadk₀,hBadFuture₀,hGC₀,hBadCool₀⟩:=
    cooling_events_measurable F err V L T δsmall δ hErr hVm hLm hT
  have hGk (k : ℕ) : MeasurableSet[F k] (Gk k):=hGk₀ k
  have hG : MeasurableSet G:=hG₀
  have hBadk (k : ℕ) : MeasurableSet (Badk k):=hBadk₀ k
  have hBadFuture : MeasurableSet BadFuture:=hBadFuture₀
  have hGC : Gᶜ=BadCool:=hGC₀
  have hBadCool : MeasurableSet BadCool:=hBadCool₀
  have hPaste:=conditional_initial_horizon_restart μ F T hT E G BadFuture hE hG hBadFuture Gk Badk
    (fun k=>F.le k _ (hGk k)) hBadk (fun k ω ht=>by change (ω∈Gk (T ω)↔ω∈Gk k);rw [ht])
    (fun k ω ht=>by simp only [BadFuture,Badk,Set.mem_setOf_eq,ht]) R hRm hRi hRn hPost
  have iCool : Integrable (BadCool.indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator hBadCool
  have iFuture : Integrable (BadFuture.indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator hBadFuture
  have iTotal : Integrable ((BadCool∪BadFuture).indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator (hBadCool.union hBadFuture)
  have hUnion:=condExp_mono (m:=F 0) iTotal (iCool.add iFuture) (Filter.Eventually.of_forall (fun ω=>by
    by_cases hc : ω∈BadCool <;> by_cases hf : ω∈BadFuture <;> simp [hc,hf]))
  have hAdd:=condExp_add iCool iFuture (F 0)
  refine ⟨hBadCool.union hBadFuture,?_⟩
  filter_upwards [hPaste,hFirst,hUnion,hAdd] with ω hp hf hu ha
  intro he
  rw [ha] at hu
  have hb:=hp he
  rw [hGC] at hb
  have hb1:=hf he
  calc
    _ ≤ μ[BadCool.indicator (fun _=>(1:ℝ))|F 0] ω+μ[BadFuture.indicator (fun _=>(1:ℝ))|F 0] ω := by
      simpa only [Pi.add_apply] using hu
    _ ≤ A ω+(A ω+R ω) :=add_le_add hb1 (hb.trans (add_le_add_right hb1 _))
end GramCov.FirCooling
