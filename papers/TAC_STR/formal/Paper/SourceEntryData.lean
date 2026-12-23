import Paper.SourceInitialPatch

set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Matrix Polynomial Paper002 Paper002.Moment MeasureTheory
open GramCov.SourceWeak GramCov.FrozenTracking GramCov.FrozenDerivative GramCov.LocalEnergy
open scoped BigOperators Classical
namespace GramCov.Nonexit

theorem source_entry_patch_data {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q m k : ℕ) (truth : Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (K Y : ℝ) (hK : 1≤K) (hY : 0≤Y) (E : Set Ω) (hE : MeasurableSet[F 0] E)
    (s₀ : Ω→Paper002.ClosedState p q) (r : ℕ→Ω→ℝ) (H L : Ω→ℝ)
    (hs : Measurable[F 0] s₀) (hr : ∀j,Measurable[F 0] (r j))
    (hHm : Measurable[F 0] H) (hLm : Measurable[F 0] L)
    (hI : ∀ω∈E,(s₀ ω).1.2.PosDef) (hrb : ∀j ω,ω∈E→|r j ω|≤Y)
    (hKL : ∀ω∈E,K≤L ω) (hHL : ∀ω∈E,L ω≤H ω)
    (hprior : ∀ω∈E,∀x : Vec (m+(k+1)),L ω*coordinateSquare x≤
      x ⬝ᵥ(((sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*(s₀ ω).1.2*sourceCoordinateMatrix p q m k Ac Bc S W)*ᵥx)) :
    ∃dummy : Paper002.ClosedState p q,
      let sp:=E.piecewise s₀ (fun _=>dummy)
      let rp:=fun j=>E.piecewise (r j) (fun _=>0)
      let Hp:=E.piecewise H (fun _=>K)
      let Lp:=E.piecewise L (fun _=>K)
      Measurable[F 0] sp ∧ (∀j,Measurable[F 0] (rp j)) ∧
      Measurable[F 0] Hp ∧ Measurable[F 0] Lp ∧ (∀ω,(sp ω).1.2.PosDef) ∧
      (∀j ω,|rp j ω|≤Y) ∧ (∀ω,K≤Lp ω) ∧ (∀ω,Lp ω≤Hp ω) ∧
      (∀ω x,Lp ω*coordinateSquare x≤x ⬝ᵥ(((sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*(sp ω).1.2*sourceCoordinateMatrix p q m k Ac Bc S W)*ᵥx)) ∧
      ∀ω∈E,sp ω=s₀ ω ∧ (∀j,rp j ω=r j ω) ∧ Hp ω=H ω ∧ Lp ω=L ω := by
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  obtain ⟨A,hA,hAp⟩:=coordinate_dummy_prior (by omega : 0<m+(k+1)) Γ
    (source_coordinate_bijective p q m k Ac Bc S W hbij).1 K (zero_lt_one.trans_le hK)
  let dummy : Paper002.ClosedState p q:=((truth,A),(0,0))
  have hdi : dummy.1.2.PosDef:=hA
  obtain ⟨hspI,hspP⟩:=initial_patch_information p q (m+(k+1)) Γ E s₀ dummy L K hI hdi hprior hAp
  refine ⟨dummy,initial_patch_measurable F p q E hE s₀ hs dummy,
    (fun j=>(hr j).piecewise hE measurable_const),hHm.piecewise hE measurable_const,
    hLm.piecewise hE measurable_const,hspI,?_,?_,?_,hspP,?_⟩
  · intro j ω
    by_cases he : ω∈E
    · simpa only [Set.piecewise_eq_of_mem E (r j) (fun _=>0) he] using hrb j ω he
    · simpa only [Set.piecewise_eq_of_notMem E (r j) (fun _=>0) he,abs_zero] using hY
  · intro ω
    by_cases he : ω∈E
    · simpa only [Set.piecewise_eq_of_mem E L (fun _=>K) he] using hKL ω he
    · simp only [Set.piecewise_eq_of_notMem E L (fun _=>K) he,le_refl]
  · intro ω
    by_cases he : ω∈E
    · simpa only [Set.piecewise_eq_of_mem E L (fun _=>K) he,Set.piecewise_eq_of_mem E H (fun _=>K) he] using hHL ω he
    · simp only [Set.piecewise_eq_of_notMem E L (fun _=>K) he,Set.piecewise_eq_of_notMem E H (fun _=>K) he,le_refl]
  · intro ω he
    exact ⟨Set.piecewise_eq_of_mem E s₀ (fun _=>dummy) he,
      (fun j=>Set.piecewise_eq_of_mem E (r j) (fun _=>0) he),
      Set.piecewise_eq_of_mem E H (fun _=>K) he,Set.piecewise_eq_of_mem E L (fun _=>K) he⟩

end GramCov.Nonexit
