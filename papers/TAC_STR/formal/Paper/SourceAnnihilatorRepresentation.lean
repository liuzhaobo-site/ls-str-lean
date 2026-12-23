import Paper.SourceAnnihilatorCE
import Paper.StoppedPredictability
set_option autoImplicit false
set_option maxHeartbeats 7000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators ENNReal ProbabilityTheory
namespace GramCov.LocalEnergy
open Paper002.Moment.BurstWindow

theorem source_annihilator_noise_matrix_bounded (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m) (δ : ℝ) (hδ : 0≤δ) :
    let T:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
    ∃M : ℝ,0<M ∧ ∀e : Coordinates m (k+1),‖e‖≤δ→
      ‖euclideanOperator (frozenComparisonNoise p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T (coordinateVector e))‖≤M := by
  dsimp only
  let T:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
  let G:=((signedParameterEquiv p (q+1)).toLinearMap.comp T).toMatrix'
  obtain ⟨M,hM,hBound⟩:=actual_frozen_noise_uniform_bound (p+(q+1)-1) p (q+1) G (1+D*Ac) (D*Bc)
    (actualParameterMap p (q+1) m k Ac Bc S W) δ hδ
  refine ⟨M,hM,?_⟩
  intro e he
  simpa only [frozenComparisonNoise,source_annihilator_parameter_vector] using hBound e he

theorem source_annihilator_representation_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc) (hAc : Ac.coeff 0=0)
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j)) (t : ℕ)
    (ht : p+(q+1)-1≤t) :
    let T:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
    let e:=fun j ω=>canonicalError p q m k truth (Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j).1.1 Ac Bc S W hbij
    let f:=fun ω=>coordinateVector (e (t-(p+(q+1)-1)) ω)
    let C:=fun ω=>frozenComparisonNoise p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T (f ω)
    let ref:=fun ω=>frozenComparisonReference p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T (natInnovationSignal (fun i=>r i ω)) (t:ℤ)
    Measurable[F (t-(p+(q+1)-1))] (fun ω (i : Fin (m+(k+1))) (j : Fin (p+(q+1)-1))=>C ω i j) ∧ Measurable[F 0] ref ∧
      ∀ω : Ω,
      let ev:=fun j=>coordinateVector (e j ω)
      let Y:=actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)
      let U:=actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)
      let R:=natInnovationSignal (fun i=>r i ω)
      let zeta:=actualAnnihilatorRemainderPair p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T ev Y U R t
      actualFilteredCoordinate p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T ev Y U t=
        ref ω+C ω*ᵥ(fun i : Fin (p+(q+1)-1)=>w (t-(p+(q+1)-1)+i.val) ω)+zeta.1 ∧
      actualFilteredResidual p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T ev Y U R t=
        -(f ω ⬝ᵥ(ref ω+C ω*ᵥ(fun i : Fin (p+(q+1)-1)=>w (t-(p+(q+1)-1)+i.val) ω)))+zeta.2 := by
  dsimp only
  let T:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
  let G:=((signedParameterEquiv p (q+1)).toLinearMap.comp T).toMatrix'
  let e:=fun j ω=>canonicalError p q m k truth (Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j).1.1 Ac Bc S W hbij
  have he:=source_coordinate_error_adapted F p q m k truth Ac Bc S W hbij s₀ hs r w hr hw (t-(p+(q+1)-1))
  have hR (z : ℤ) : StronglyMeasurable[F 0] (fun ω=>natInnovationSignal (fun i=>r i ω) z):=by
    by_cases hz : 0≤z
    · simpa only [natInnovationSignal,if_pos hz] using (hr z.toNat).stronglyMeasurable
    · simpa only [natInnovationSignal,if_neg hz] using (stronglyMeasurable_const : StronglyMeasurable[F 0] (fun _ : Ω=>(0:ℝ)))
  refine ⟨?_,?_,?_⟩
  · letI : MeasurableSpace Ω:=F (t-(p+(q+1)-1))
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    have hh:=actual_frozen_noise_predictable (F (t-(p+(q+1)-1))) (p+(q+1)-1) p (q+1) G (1+D*Ac) (D*Bc)
      (actualParameterMap p (q+1) m k Ac Bc S W) (e (t-(p+(q+1)-1))) he.stronglyMeasurable i j
    simpa only [frozenComparisonNoise,source_annihilator_parameter_vector] using hh.measurable
  · letI : MeasurableSpace Ω:=F 0
    apply measurable_pi_lambda
    intro i
    exact (coordinate_reference_initially_known (F 0) p (q+1) G (1+D*Ac) (D*Bc) _ hR (t:ℤ) i).measurable
  · intro ω
    have hA0 : (1+D*Ac).coeff 0=1:=by simp [Polynomial.mul_coeff_zero,hAc]
    have hplant (n : ℕ) : polynomialFilter (1+D*Ac) (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) (n:ℤ)=
        polynomialFilter (D*Bc) (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) (n:ℤ)+natInnovationSignal (fun i=>w i ω) (n:ℤ):=by
      have hh:=actual_signal_plant_equation p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) n
      simpa only [hmodelA,hmodelB,nat_innovation_signal_ofNat,actualNoiseSignal] using hh
    have hh:=actual_filtered_pair_representation p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) hA0 hTrueA hTrueB T
      (fun j=>coordinateVector (e j ω)) (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
      (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) (natInnovationSignal (fun i=>w i ω)) (natInnovationSignal (fun i=>r i ω)) hplant t ht
    simpa only [nat_innovation_signal_block _ _ _ ht] using hh
end GramCov.LocalEnergy
