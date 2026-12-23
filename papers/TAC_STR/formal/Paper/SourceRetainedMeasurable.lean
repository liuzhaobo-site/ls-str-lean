import Paper.SourceStoppedNoise

set_option autoImplicit false
set_option maxHeartbeats 2400000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators ENNReal ProbabilityTheory MatrixOrder
namespace GramCov.LocalEnergy

theorem source_retained_noise_summand_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q m k : ℕ) (truth : Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j))
    (hw : ∀j,Measurable[F (j+1)] (w j)) (H L D0 : Ω→ℝ)
    (hH : Measurable[F 0] H) (hL : Measurable[F 0] L) (hD : Measurable[F 0] D0)
    (δ c C γ : ℝ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
    let state:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
    let e:=fun j ω=>canonicalError p q m k truth (state j ω).1.1 Ac Bc S W hbij
    let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
    let M:=fun j ω=>Γᵀ*(state j ω).1.2*Γ
    let φ:=fun j ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
    let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)
    let B:=fun j ω=>referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j
    let η:=fun j ω=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j-
      Paper002.closedPhi p q (fixedStateRun p q truth (state j ω).1.1 (fun i=>r i ω) (fun i=>w i ω) j) (r j ω))
    let ψ:=fun j ω=>coordinateSquare (η j ω)
    let g:=fun j ω=>coordinateSquare (coordinateScaling (e j ω)*ᵥactualGain (A0 ω) (fun i=>φ i ω) j)
    let keep:=sourceAdmissible e (fun j ω=>Paper002.closedGain p q (state j ω)) B M D0 H δ c C
    ∀j,Measurable[F (j+1)] (fun ω=>retainedGainWeight L γ ψ g keep j ω*(w j ω)^2) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
  let state:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  let e:=fun j ω=>canonicalError p q m k truth (state j ω).1.1 Ac Bc S W hbij
  let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
  let M:=fun j ω=>Γᵀ*(state j ω).1.2*Γ
  let φ:=fun j ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)
  let B:=fun j ω=>referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j
  let η:=fun j ω=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j-
    Paper002.closedPhi p q (fixedStateRun p q truth (state j ω).1.1 (fun i=>r i ω) (fun i=>w i ω) j) (r j ω))
  let ψ:=fun j ω=>coordinateSquare (η j ω)
  let g:=fun j ω=>coordinateSquare (coordinateScaling (e j ω)*ᵥactualGain (A0 ω) (fun i=>φ i ω) j)
  let gain:=fun j ω=>Paper002.closedGain p q (state j ω)
  let keep:=sourceAdmissible e gain B M D0 H δ c C
  have hAm : Measurable[F 0] A0:=@fixed_congruence_measurable Ω (F 0) _ _ Γ _ hs.fst.snd
  have hem (j : ℕ) : Measurable[F j] (e j):=source_coordinate_error_adapted F p q m k truth Ac Bc S W hbij s₀ hs r w hr hw j
  have hηm (j : ℕ) : Measurable[F j] (η j):=source_tracking_deviation_adapted F p q _ truth Γ s₀ hs r w hr hw j
  have hψm (j : ℕ) : Measurable[F j] (ψ j):=by
    simpa only [ψ,coordinate_square_euclidean] using (@euclidean_norm_measurable Ω (F j) _ _ (hηm j)).pow_const 2
  have hgm (j : ℕ) : Measurable[F j] (g j):=source_scaled_gain_adapted F p q m k truth Ac Bc S W hbij Γ s₀ hs r w hr hw j
  have hrrm (j : ℕ) : Measurable[F 0] (rr j):=@source_true_reference_initial_measurable Ω (F 0) p q _ truth Γ r hr j
  have hBm (j : ℕ) : Measurable[F j] (B j):=
    (@reference_envelope_measurable Ω (F 0) _ A0 P rr H hAm hrrm hH j).mono (F.mono (Nat.zero_le j)) le_rfl
  have hMm (j : ℕ) : Measurable[F j] (M j):=@fixed_congruence_measurable Ω (F j) _ _ Γ _
    (source_closed_run_adapted F p q truth s₀ hs r w hr hw j).fst.snd
  have hgainm (j : ℕ) : Measurable[F j] (gain j):=
    (measurable_pi_apply (Fin.natAdd p 0)).comp (source_closed_run_adapted F p q truth s₀ hs r w hr hw j).fst.fst
  have hkeep (j : ℕ) : MeasurableSet[F j] {ω|keep j ω}:=
    source_admissible_measurable F e gain B M D0 H δ c C hem hgainm hBm hMm hD hH j
  intro j
  exact ((retained_gain_weight_predictable F L γ ψ g keep hL hψm hgm hkeep j).mono
    (F.mono (Nat.le_succ j)) le_rfl).mul ((hw j).pow_const 2)

end GramCov.LocalEnergy
