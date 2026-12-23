import Paper.BurstCoordinateDeterminant
import Paper.SourceStoppedLS
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
open scoped ProbabilityTheory ENNReal BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking GramCov.FrozenDerivative GramCov.SourceWeak GramCov.RecordMeasure
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- latex/main.tex:1026-1033. Original uniform LS event in the actual source Γ coordinates, including the update which might cause first exit.
theorem source_transition_canonical_ls_event (p q m k : ℕ) (e : Fin (m+(k+1)) ≃ Fin (p+(q+1)))
    (truth : Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (v s K η : ℝ) (hv : 0<v) (hs : 2<s) (hs4 : s≤4) (hη : 0<η) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    ∃ R : ℝ,0≤R ∧ ∀ (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState p q) (r w : ℕ → Ω → ℝ),
      (∀ ω,(s₀ ω).1.2.PosDef) → Measurable[F 0] s₀ →
      (∀ n,Measurable[F 0] (r n)) → (∀ n,Measurable[F (n+1)] (w n)) →
      (∀ n,μ[w n|F n]=ᵐ[μ]fun _=>0) →
      (∀ n,μ[(fun ω=>w n ω^2)|F n]=ᵐ[μ]fun _=>v) →
      (∀ n,positiveConditionalMoment (F n) μ (fun ω=>ENNReal.ofReal (|w n ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K) →
      let run:=fun n ω=>Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
      let M:=fun n ω=>Γᵀ*(run n ω).1.2*Γ
      let ec:=fun n ω=>coordinateVector (canonicalError p q m k truth (run n ω).1.1 Ac Bc S W hbij)
      let V:=fun n ω=>ec n ω ⬝ᵥ(M n ω*ᵥec n ω)
      ∃ G : Set Ω,MeasurableSet G ∧
        ((fun _=>1-η)≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|F 0]) ∧
        ∀ ω∈G,∀ N : ℕ,(∀ j<N,Paper002.closedGain p q (run j ω)≠0) →
          V N ω≤(2*(v+1))*(V 0 ω+R+Real.log ((M N ω).det/(M 0 ω).det)) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  obtain ⟨R,hR,hraw⟩:=reused_ls_uniform_stopped_probability μ v s K η hv hs hs4 hη
  refine ⟨R,hR,?_⟩
  intro F s₀ r w hI hs₀ hr hw hmean hvar hhigh
  obtain ⟨G,hG,hGP,hGB⟩:=hraw p q truth F s₀ r w hI hs₀ hr hw hmean hvar hhigh
  refine ⟨G,hG,hGP,?_⟩
  intro ω hω N hgain
  let run:=fun n=>Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
  have hh:=hGB ω hω N hgain
  have hsum : 0≤∑ j∈Finset.range N,(Paper002.closedResidual p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) j)^2/
      (1+Paper002.leverage (run j).1.2 (Paper002.closedTrajectory p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) j)) := by
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg (sq_nonneg _)
    have hl:=Paper002.leverage_nonnegative (run j).1.2
      (Paper002.closedTrajectory p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) j)
      (Paper002.closed_information_positive p q truth (s₀ ω) (hI ω) _ _ j)
    linarith
  have hVN:=source_coordinate_energy_identity p q m k truth (run N).1.1 Ac Bc S W hbij (run N).1.2
  have hV0:=source_coordinate_energy_identity p q m k truth (s₀ ω).1.1 Ac Bc S W hbij (s₀ ω).1.2
  have hΓB : (Γᵀ*(s₀ ω).1.2*Γ).PosDef:=rectangular_congruence_positive Γ (s₀ ω).1.2 (hI ω)
    (source_coordinate_bijective p q m k Ac Bc S W hbij).1
  have hd:=rectangular_congruence_det_ratio e Γ (run N).1.2 (s₀ ω).1.2 (hI ω) hΓB
  dsimp only at hVN hV0
  change _≤(2*(v+1))*(_+R+Real.log ((Γᵀ*(run N).1.2*Γ).det/(Γᵀ*(s₀ ω).1.2*Γ).det))
  rw [hd,hVN]
  simp only [Paper002.closedRun]
  rw [hV0]
  simp only [Paper002.energy,Paper002.closedRun] at hh
  dsimp only [run] at hsum ⊢
  linarith only [hh,hsum]

end GramCov.LocalEnergy
