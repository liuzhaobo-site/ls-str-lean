import Paper.SourceEntryData
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Matrix MeasureTheory Polynomial
open GramCov.RLS GramCov.LocalEnergy GramCov.FrozenTracking GramCov.FrozenDerivative
open scoped BigOperators Classical
namespace GramCov.Nonexit

/-- A truthful auxiliary extension outside an initially known Entry event; the true parameter is used there, so no original initial-state moment or global entry condition is added. -/
theorem source_entry_energy_patch {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (Smap : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc Smap W))
    (Y δ : ℝ) (hY : 0≤Y) (Entry : Set Ω) (hE : MeasurableSet[F 0] Entry)
    (s₀ : Ω→Paper002.ClosedState p q) (r : ℕ→Ω→ℝ) (H L : Ω→ℝ)
    (hs : Measurable[F 0] s₀) (hr : ∀j,Measurable[F 0] (r j))
    (hHm : Measurable[F 0] H) (hLm : Measurable[F 0] L)
    (hI : ∀ω∈Entry,(s₀ ω).1.2.PosDef) (hrb : ∀j ω,ω∈Entry→|r j ω|≤Y)
    (hL : ∀ω∈Entry,1≤L ω) (hH : ∀ω∈Entry,L ω≤H ω)
    (hprior : ∀ω∈Entry,∀x : Vec (m+(k+1)),L ω*Paper002.coordinateSquare x≤
      x ⬝ᵥ(((sourceCoordinateMatrix p q m k Ac Bc Smap W)ᵀ*(s₀ ω).1.2*sourceCoordinateMatrix p q m k Ac Bc Smap W)*ᵥx))
    (henergy : ∀ω∈Entry,Paper002.energy (s₀ ω).1.2 ((s₀ ω).1.1-truth)/L ω≤δ^2/16) :
    ∃dummy : Paper002.ClosedState p q,
      let sp:=Entry.piecewise s₀ (fun _=>dummy)
      let rp:=fun j=>Entry.piecewise (r j) (fun _=>0)
      let Hp:=Entry.piecewise H (fun _=>1)
      let Lp:=Entry.piecewise L (fun _=>1)
      Measurable[F 0] sp ∧ (∀j,Measurable[F 0] (rp j)) ∧ Measurable[F 0] Hp ∧ Measurable[F 0] Lp ∧
      (∀ω,(sp ω).1.2.PosDef) ∧ (∀j ω,|rp j ω|≤Y) ∧ (∀ω,1≤Lp ω) ∧ (∀ω,Lp ω≤Hp ω) ∧
      (∀ω x,Lp ω*Paper002.coordinateSquare x≤x ⬝ᵥ(((sourceCoordinateMatrix p q m k Ac Bc Smap W)ᵀ*(sp ω).1.2*sourceCoordinateMatrix p q m k Ac Bc Smap W)*ᵥx)) ∧
      (∀ω,Paper002.energy (sp ω).1.2 ((sp ω).1.1-truth)/Lp ω≤δ^2/16) ∧
      ∀ω∈Entry,sp ω=s₀ ω ∧ (∀j,rp j ω=r j ω) ∧ Hp ω=H ω ∧ Lp ω=L ω := by
  classical
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc Smap W
  obtain ⟨A,hA,hAp⟩:=coordinate_dummy_prior (by omega : 0<m+(k+1)) Γ (source_coordinate_bijective p q m k Ac Bc Smap W hbij).1 1 zero_lt_one
  let dummy : Paper002.ClosedState p q:=((truth,A),(0,0))
  have hdi : dummy.1.2.PosDef:=hA
  obtain ⟨hspI,hspP⟩:=initial_patch_information p q (m+(k+1)) Γ Entry s₀ dummy L 1 hI hdi hprior hAp
  refine ⟨dummy,initial_patch_measurable F p q Entry hE s₀ hs dummy,
    (fun j=>(hr j).piecewise hE measurable_const),hHm.piecewise hE measurable_const,hLm.piecewise hE measurable_const,
    hspI,?_,?_,?_,hspP,?_,?_⟩
  · intro j ω
    by_cases he:ω∈Entry
    · simpa only [Set.piecewise_eq_of_mem Entry _ _ he] using hrb j ω he
    · simpa only [Set.piecewise_eq_of_notMem Entry _ _ he,abs_zero] using hY
  · intro ω
    by_cases he:ω∈Entry
    · simpa only [Set.piecewise_eq_of_mem Entry _ _ he] using hL ω he
    · simp only [Set.piecewise_eq_of_notMem Entry _ _ he,le_refl]
  · intro ω
    by_cases he:ω∈Entry
    · simpa only [Set.piecewise_eq_of_mem Entry _ _ he] using hH ω he
    · simp only [Set.piecewise_eq_of_notMem Entry _ _ he,le_refl]
  · intro ω
    by_cases he:ω∈Entry
    · simpa only [Set.piecewise_eq_of_mem Entry _ _ he] using henergy ω he
    · simp only [Set.piecewise_eq_of_notMem Entry _ _ he,dummy,sub_self,Paper002.energy,Matrix.mulVec_zero,dotProduct_zero,zero_div]
      positivity
  · intro ω he
    exact ⟨Set.piecewise_eq_of_mem Entry _ _ he,fun j=>Set.piecewise_eq_of_mem Entry _ _ he,
      Set.piecewise_eq_of_mem Entry _ _ he,Set.piecewise_eq_of_mem Entry _ _ he⟩

end GramCov.Nonexit
