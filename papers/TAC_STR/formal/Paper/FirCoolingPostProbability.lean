import Paper.InitialTimeCell
import Paper.FirCoolingMargin
import Paper.FirParameterEvents
import Paper.SourceFirCoordinates
import Paper.InitialHorizonProbability
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open GramCov.GrowthState Paper002.Moment.FirStoppedScore
open scoped BigOperators ENNReal ProbabilityTheory Classical
namespace GramCov.FirCooling

theorem cooling_post_probability {q : ℕ} (b : Vec (q+1)) (δsmall δ MY C Lbase s : ℝ)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (run : ℕ→Ω→Paper002.ClosedState 0 q)
    (V : ℕ→Ω→ℝ) (L : Ω→ℝ) (T : Ω→ℕ) (E : Set Ω)
    (hLm : Measurable[F 0] L) (hT : Measurable[F 0] T) (hE : MeasurableSet[F 0] E)
    (hsmall : 0≤δsmall) (hsmalld : δsmall≤δ/2)
    (hLone : ∀ω∈E,1≤L ω) (hLarge : ∀ω∈E,Lbase≤L ω)
    (hPrior : ∀k ω,ω∈E→∀x : Vec (q+1),L ω*coordinateSquare x≤x ⬝ᵥ(firActualInformation q (run k ω)*ᵥx))
    (hVE : ∀k ω,(firActualParameter q (run k ω)-b) ⬝ᵥ
      (firActualInformation q (run k ω)*ᵥ(firActualParameter q (run k ω)-b))=V k ω)
    (hApply : ∀(k : ℕ) (Ek : Set Ω),MeasurableSet[F k] Ek→Measurable[F k] L→
      (∀ω∈Ek,Lbase≤L ω)→
      (∀ω∈Ek,∀x : Vec (q+1),L ω*coordinateSquare x≤x ⬝ᵥ(firActualInformation q (run k ω)*ᵥx))→
      (∀ω∈Ek,∀i : Fin q,|(run k ω).2.2 i|≤MY)→
      (∀ω∈Ek,(firActualParameter q (run k ω)-b) ⬝ᵥ
        (firActualInformation q (run k ω)*ᵥ(firActualParameter q (run k ω)-b))≤L ω*δ^2/32)→
      ∀ᵐω∂μ,ω∈Ek→μ[({v | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal
        (‖WithLp.toLp 2 (firActualParameter q (run (k+n) v)-b)‖)}).indicator (fun _=>(1:ℝ))|F k] ω≤C*(L ω)^(-(s-2)/4)) :
    let truth:=Fin.append (fun i : Fin 0=>Fin.elim0 i) b
    let err:=fun n ω=>‖WithLp.toLp 2 ((run n ω).1.1-truth)‖
    let Gk:=fun k=>{ω | (∀n≤k,err n ω<δsmall) ∧ V k ω≤δsmall^2*L ω/16}
    let G : Set Ω:={ω | ω∈Gk (T ω)}
    let Badk:=fun k=>{ω | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal (err (k+n) ω)}
    (∀k,MeasurableSet[F k] (Gk k))→
    (∀ω∈G,∀i : Fin q,|(run (T ω) ω).2.2 i|≤MY)→
    ∀k : ℕ,∀ᵐω∂μ,ω∈E→T ω=k→ω∈Gk k→
      μ[(Badk k).indicator (fun _=>(1:ℝ))|F k] ω≤C*(max 1 (L ω))^(-((s-2)/4)) := by
  classical
  dsimp only
  let truth:=Fin.append (fun i : Fin 0=>Fin.elim0 i) b
  let err:=fun n ω=>‖WithLp.toLp 2 ((run n ω).1.1-truth)‖
  let Gk:=fun k=>{ω | (∀n≤k,err n ω<δsmall) ∧ V k ω≤δsmall^2*L ω/16}
  let G : Set Ω:={ω | ω∈Gk (T ω)}
  let Badk:=fun k=>{ω | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal (err (k+n) ω)}
  intro hGk hCool k
  let Ek:=(E∩{ω | T ω=k})∩Gk k
  have hEk : MeasurableSet[F k] Ek:=((F.mono (Nat.zero_le k) _ hE).inter
    ((hT.mono (F.mono (Nat.zero_le k)) le_rfl) (measurableSet_singleton k))).inter (hGk k)
  have hHistoryK : ∀ω∈Ek,∀i : Fin q,|(run k ω).2.2 i|≤MY:=by
    intro ω he i
    have ht : T ω=k:=he.1.2
    have hg : ω∈G:=time_cell_member Gk T k ω ht he.2
    exact time_cell_upper_bound (fun t v=>|(run t v).2.2 i|) T k ω MY ht (hCool ω hg i)
  have hEnergyK : ∀ω∈Ek,(firActualParameter q (run k ω)-b) ⬝ᵥ
      (firActualInformation q (run k ω)*ᵥ(firActualParameter q (run k ω)-b))≤L ω*δ^2/32:=by
    intro ω he
    rw [hVE k ω]
    exact cooling_restart_energy_margin (V k ω) (L ω) δsmall δ
      (zero_le_one.trans (hLone ω he.1.1)) hsmall hsmalld he.2.2
  have hpN:=hApply k Ek hEk (hLm.mono (F.mono (Nat.zero_le k)) le_rfl)
    (fun ω he=>hLarge ω he.1.1) (fun ω he=>hPrior k ω he.1.1) hHistoryK hEnergyK
  have hBadEq : Badk k={v | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal
      (‖WithLp.toLp 2 (firActualParameter q (run (k+n) v)-b)‖)}:=
    fir_future_exit_event_eq q b run k δ
  have hpN' : ∀ᵐω∂μ,ω∈Ek→μ[(Badk k).indicator (fun _=>(1:ℝ))|F k] ω≤C*(L ω)^(-(s-2)/4):=by
    rw [hBadEq]
    exact hpN
  filter_upwards [hpN'] with ω hp
  intro he ht hg
  have hh:=hp ⟨⟨he,ht⟩,hg⟩
  rw [max_eq_right (hLone ω he)]
  simpa only [neg_div] using hh
end GramCov.FirCooling
