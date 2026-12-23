import Paper.StoppedPredictability
import Paper.SourceCoordinateRLS

set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators ENNReal ProbabilityTheory MatrixOrder
namespace GramCov.LocalEnergy

theorem source_closed_ordinary_noise {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (p q m k : ℕ) (truth : Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Ω → Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (hI : ∀ ω,(s₀ ω).1.2.PosDef) (r w : ℕ → Ω → ℝ)
    (hr : ∀ j,Measurable[F 0] (r j)) (hw : ∀ j,Measurable[F (j+1)] (w j))
    (L : Ω → ℝ) (hLm : Measurable[F 0] L) (hL : ∀ ω,1≤L ω)
    (κ : ℝ) (hκ : 0<κ)
    (hvar : ∀ j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>κ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
    let φ:=fun j ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω)
      (fun i=>r i ω) (fun i=>w i ω) j
    (∀ ω x,L ω*coordinateSquare x≤x ⬝ᵥ(A0 ω*ᵥx))→
    let f:=fun j ω=>coordinateSquare (w j ω • actualGain (A0 ω) (fun i=>φ i ω) j)
    (∀ᵐ ω∂μ,Summable (fun j=>f j ω)) ∧ Integrable (fun ω=>∑'j,f j ω) μ ∧
      (μ[(fun ω=>∑'j,f j ω)|F 0]≤ᵐ[μ]fun ω=>κ*((m+(k+1):ℕ):ℝ)/L ω) ∧
      ∀ ε : ℝ,0<ε→
        μ[({ω | ∃ N : ℕ,ε<(∑j∈Finset.range N,f j ω)}).indicator (fun _=>(1:ℝ))|F 0]≤ᵐ[μ]
          fun ω=>(κ*((m+(k+1):ℕ):ℝ)/L ω)/ε := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
  let φ:=fun j ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω)
    (fun i=>r i ω) (fun i=>w i ω) j
  intro hprior
  have hAm : Measurable[F 0] A0:=@fixed_congruence_measurable Ω (F 0) _ _ Γ _ hs.fst.snd
  have hA (ω : Ω) : (A0 ω).PosDef:=rectangular_congruence_positive Γ (s₀ ω).1.2 (hI ω)
    (source_coordinate_bijective p q m k Ac Bc S W hbij).1
  have hφ : ∀ j,Measurable[F j] (φ j):=fun j=>source_coordinate_regressor_adapted F p q _ truth Γ s₀ hs r w hr hw j
  have hseries:=actual_noise_update_series μ F A0 φ L hAm hA hφ hLm hL hprior w hw κ hκ hvar
  refine ⟨hseries.1,hseries.2.1,?_,?_⟩
  · simpa only [mul_div_assoc] using hseries.2.2
  · intro ε hε
    simpa only [mul_div_assoc] using actual_noise_update_probability μ F A0 φ L hAm hA hφ hLm hL hprior w hw κ hκ hvar ε hε

end GramCov.LocalEnergy
