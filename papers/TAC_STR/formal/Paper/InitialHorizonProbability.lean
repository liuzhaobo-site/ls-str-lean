import Paper.ConditionalRestartFailure
set_option autoImplicit false
set_option maxHeartbeats 7000000
open Real MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open scoped ProbabilityTheory
namespace GramCov.FirCooling

theorem conditional_indicator_initial_congr {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m≤mΩ)
    (E A B : Set Ω) (hE : MeasurableSet[m] E) (hA : MeasurableSet[mΩ] A) (hB : MeasurableSet[mΩ] B)
    (hEq : ∀ω∈E,(ω∈A↔ω∈B)) :
    ∀ᵐω∂μ,ω∈E→μ[A.indicator (fun _=>(1:ℝ))|m] ω=μ[B.indicator (fun _=>(1:ℝ))|m] ω := by
  have iA : Integrable (A.indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator hA
  have iB : Integrable (B.indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator hB
  have hId : E.indicator (A.indicator (fun _=>(1:ℝ)))=E.indicator (B.indicator (fun _=>(1:ℝ))):=by
    funext ω
    by_cases he : ω∈E
    · simp only [Set.indicator_of_mem he]
      by_cases ha : ω∈A
      · rw [Set.indicator_of_mem ha,Set.indicator_of_mem ((hEq ω he).mp ha)]
      · rw [Set.indicator_of_notMem ha,Set.indicator_of_notMem (fun hb=>ha ((hEq ω he).mpr hb))]
    · simp only [Set.indicator_of_notMem he]
  have hc:=condExp_congr_ae (μ:=μ) (m:=m) (Filter.Eventually.of_forall (congrFun hId))
  filter_upwards [hc,condExp_indicator iA hE,condExp_indicator iB hE] with ω hc ha hb
  intro he
  rw [ha,hb,Set.indicator_of_mem he,Set.indicator_of_mem he] at hc
  exact hc

theorem conditional_initial_horizon_restart {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (T : Ω→ℕ) (hT : Measurable[F 0] T) (E G Bad : Set Ω)
    (hE : MeasurableSet[F 0] E) (hG : MeasurableSet[mΩ] G) (hBad : MeasurableSet[mΩ] Bad)
    (Gk Badk : ℕ→Set Ω) (hGk : ∀k,MeasurableSet[mΩ] (Gk k)) (hBadk : ∀k,MeasurableSet[mΩ] (Badk k))
    (hGeq : ∀k ω,T ω=k→(ω∈G↔ω∈Gk k)) (hBeq : ∀k ω,T ω=k→(ω∈Bad↔ω∈Badk k))
    (R : Ω→ℝ) (hRm : Measurable[F 0] R) (hRi : Integrable R μ) (hRn : ∀ω,0≤R ω)
    (hp : ∀k,∀ᵐω∂μ,ω∈E→T ω=k→ω∈Gk k→μ[(Badk k).indicator (fun _=>(1:ℝ))|F k] ω≤R ω) :
    ∀ᵐω∂μ,ω∈E→μ[Bad.indicator (fun _=>(1:ℝ))|F 0] ω≤μ[Gᶜ.indicator (fun _=>(1:ℝ))|F 0] ω+R ω := by
  let Ek:=fun k=>E∩{ω | T ω=k}
  have hEk (k : ℕ) : MeasurableSet[F 0] (Ek k):=hE.inter (hT (measurableSet_singleton k))
  have hEach (k : ℕ) : ∀ᵐω∂μ,ω∈Ek k→μ[Bad.indicator (fun _=>(1:ℝ))|F 0] ω≤μ[Gᶜ.indicator (fun _=>(1:ℝ))|F 0] ω+R ω:=by
    have hbound:=conditional_restart_failure_union μ (F 0) (F k) (F.mono (Nat.zero_le k)) (F.le k)
      (Ek k) (Gk k) (Badk k) (hEk k) (hGk k) (hBadk k) R hRm hRi hRn (by
        filter_upwards [hp k] with ω hp
        intro he hg
        exact hp he.1 he.2 hg)
    have hb:=conditional_indicator_initial_congr μ (F 0) (F.le 0) (Ek k) Bad (Badk k) (hEk k) hBad (hBadk k)
      (fun ω he=>hBeq k ω he.2)
    have hg:=conditional_indicator_initial_congr μ (F 0) (F.le 0) (Ek k) Gᶜ (Gk k)ᶜ (hEk k) hG.compl (hGk k).compl
      (fun ω he=>not_congr (hGeq k ω he.2))
    filter_upwards [hbound,hb,hg] with ω hh hb hg
    intro he
    rw [hb he,hg he]
    exact hh he
  filter_upwards [ae_all_iff.mpr hEach] with ω hh
  intro he
  exact hh (T ω) ⟨he,rfl⟩
end GramCov.FirCooling
