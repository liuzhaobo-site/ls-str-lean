import Paper.InitialHorizonProbability
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Real MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal Classical
namespace GramCov.FirCooling

theorem cooling_events_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (err V : ℕ→Ω→ℝ) (L : Ω→ℝ) (T : Ω→ℕ) (δsmall δ : ℝ)
    (hErr : ∀n,Measurable[F n] (err n)) (hVm : ∀n,Measurable[F n] (V n))
    (hLm : Measurable[F 0] L) (hT : Measurable[F 0] T) :
    let Gk:=fun k=>{ω | (∀n≤k,err n ω<δsmall) ∧ V k ω≤δsmall^2*L ω/16}
    let G : Set Ω:={ω | ω∈Gk (T ω)}
    let Badk:=fun k=>{ω | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal (err (k+n) ω)}
    let BadFuture : Set Ω:={ω | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal (err (T ω+n) ω)}
    let BadCool : Set Ω:={ω | (∃n : ℕ,n≤T ω ∧ δsmall≤err n ω) ∨ δsmall^2*L ω/16<V (T ω) ω}
    (∀k,MeasurableSet[F k] (Gk k)) ∧ MeasurableSet G ∧ (∀k,MeasurableSet (Badk k)) ∧
      MeasurableSet BadFuture ∧ Gᶜ=BadCool ∧ MeasurableSet BadCool := by
  classical
  dsimp only
  let Gk:=fun k=>{ω | (∀n≤k,err n ω<δsmall) ∧ V k ω≤δsmall^2*L ω/16}
  let G : Set Ω:={ω | ω∈Gk (T ω)}
  let Badk:=fun k=>{ω | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal (err (k+n) ω)}
  let BadFuture : Set Ω:={ω | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal (err (T ω+n) ω)}
  let BadCool : Set Ω:={ω | (∃n : ℕ,n≤T ω ∧ δsmall≤err n ω) ∨ δsmall^2*L ω/16<V (T ω) ω}
  have hGk (k : ℕ) : MeasurableSet[F k] (Gk k):=by
    change MeasurableSet[F k] ({ω | ∀n≤k,err n ω<δsmall}∩{ω | V k ω≤δsmall^2*L ω/16})
    apply MeasurableSet.inter
    · have hm (n : ℕ) : MeasurableSet[F k] {ω | n≤k→err n ω<δsmall}:=by
        by_cases hn : n≤k
        · simpa only [hn,true_implies] using measurableSet_lt ((hErr n).mono (F.mono hn) le_rfl)
            (measurable_const : Measurable[F k] (fun _ : Ω=>δsmall))
        · simp only [hn,false_implies,Set.setOf_true,MeasurableSet.univ]
      simpa only [←Set.setOf_forall] using MeasurableSet.iInter hm
    · exact measurableSet_le (hVm k) ((measurable_const.mul (hLm.mono (F.mono (Nat.zero_le k)) le_rfl)).div_const 16)
  have hG : MeasurableSet G:=by
    have heq : G=⋃k : ℕ,{ω | T ω=k}∩Gk k:=by
      ext ω
      constructor
      · intro hh
        exact Set.mem_iUnion.mpr ⟨T ω,rfl,hh⟩
      · intro hh
        obtain ⟨k,hk,hg⟩:=Set.mem_iUnion.mp hh
        change ω∈Gk (T ω)
        change T ω=k at hk
        rw [hk]
        exact hg
    rw [heq]
    exact MeasurableSet.iUnion (fun k=>((hT.mono (F.le 0) le_rfl) (measurableSet_singleton k)).inter (F.le k _ (hGk k)))
  have hBadk (k : ℕ) : MeasurableSet (Badk k):=measurableSet_le measurable_const
    (Measurable.iSup (fun n=>((hErr (k+n)).mono (F.le (k+n)) le_rfl).ennreal_ofReal))
  have hBadFuture : MeasurableSet BadFuture:=by
    have heq : BadFuture=⋃k : ℕ,{ω | T ω=k}∩Badk k:=by
      ext ω
      constructor
      · intro hh
        exact Set.mem_iUnion.mpr ⟨T ω,rfl,hh⟩
      · intro hh
        obtain ⟨k,hk,hb⟩:=Set.mem_iUnion.mp hh
        change T ω=k at hk
        change ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal (err (T ω+n) ω)
        rw [hk]
        exact hb
    rw [heq]
    exact MeasurableSet.iUnion (fun k=>((hT.mono (F.le 0) le_rfl) (measurableSet_singleton k)).inter (hBadk k))
  have hGC : Gᶜ=BadCool:=by
    ext ω
    change ¬((∀n≤T ω,err n ω<δsmall) ∧ V (T ω) ω≤δsmall^2*L ω/16)↔_
    simp only [BadCool,Set.mem_setOf_eq,not_and_or,not_forall,not_lt,not_le,exists_prop]
  have hBadCool : MeasurableSet BadCool:=by rw [←hGC];exact hG.compl
  exact ⟨hGk,hG,hBadk,hBadFuture,hGC,hBadCool⟩
end GramCov.FirCooling
