import Paper.SourceJointGeneralDimension
import Paper.SourceAnnihilatorCE
import Paper.StoppedPredictability
set_option autoImplicit false
set_option maxHeartbeats 8000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators ENNReal ProbabilityTheory
namespace GramCov.LocalEnergy
open Paper002.Moment.BurstWindow

theorem source_actual_annihilator_joint_probability (p q m k : ℕ) (hp : 1≤p) (truth : Vec (p+(q+1)))
    (D Ac Bc : ℝ[X]) (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc) (hAc : Ac.coeff 0=0)
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (δ Y s K κ : ℝ) (hδ : 0≤δ) (hY : 0≤Y) (hs : 2<s) (hK : 0≤K) (hκ : 0<κ) :
    let T:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
    ∃c : ℝ,0<c ∧ ∀η : ℝ,0<η→∃E : ℝ,0≤E ∧
      ∀{Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ),
      (∀a : Fin (p+(q+1)-1),NormalizedMatrixLowerBound μ (residueFiltration F ((2*(p+(q+1)))-(p+(q+1)-1)+a.val) (p+(q+1)-1)) (m+(k+1)+1))→
      ∀(s₀ : Ω→Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ),
      Measurable[F 0] s₀→(∀j,Measurable[F 0] (r j))→(∀j ω,|r j ω|≤Y)→
      (∀j,Measurable[F (j+1)] (w j))→
      (∀j,positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)→
      (∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)→(∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>κ)→
      let e:=fun j ω=>canonicalError p q m k truth (Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j).1.1 Ac Bc S W hbij
      ∃G : Set Ω,MeasurableSet G ∧ ((fun _=>1-η)≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|F 0]) ∧
        ∀ω∈G,∀N : ℕ,(∀j<N,‖e j ω‖≤δ)→
        actualJointPrincipalStatement p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T (fun j=>coordinateVector (e j ω))
          (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
          (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) (natInnovationSignal (fun i=>r i ω))
          c E (2*(p+(q+1))) N := by
  dsimp only
  let T:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
  have hA0 : (1+D*Ac).coeff 0=1:=by simp [Polynomial.mul_coeff_zero,hAc]
  obtain ⟨c,hc,hAll⟩:=source_actual_joint_principal_probability_general_dimension p (q+1) (m+(k+1)) hp (by omega)
    (1+D*Ac) (D*Bc) hA0 hTrueA hTrueB T (2*δ) Y s K κ (by positivity) hY hs hK hκ
  refine ⟨c,hc,?_⟩
  intro η hη
  obtain ⟨E,hE,hProbability⟩:=hAll η hη
  refine ⟨E,hE,?_⟩
  intro Ω mΩ μ hμ F hTropp s₀ r w hsm hr hrb hw hhigh hmean hvar
  let e:=fun j ω=>canonicalError p q m k truth (Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j).1.1 Ac Bc S W hbij
  let ee:=fun j ω=>WithLp.toLp 2 (coordinateVector (e j ω))
  let R:=fun z ω=>natInnovationSignal (fun i=>r i ω) z
  have hR (z : ℤ) : StronglyMeasurable[F 0] (R z):=by
    by_cases hz : 0≤z
    · simpa only [R,natInnovationSignal,if_pos hz] using (hr z.toNat).stronglyMeasurable
    · simpa only [R,natInnovationSignal,if_neg hz] using stronglyMeasurable_const
  have hRb (ω : Ω) (z : ℤ) : |R z ω|≤Y:=by
    by_cases hz : 0≤z
    · simpa only [R,natInnovationSignal,if_pos hz] using hrb z.toNat ω
    · simpa only [R,natInnovationSignal,if_neg hz,abs_zero] using hY
  have hee (n : ℕ) : StronglyMeasurable[F n] (ee n):=by
    have hem:=source_coordinate_error_adapted F p q m k truth Ac Bc S W hbij s₀ hsm r w hr hw n
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin (m+(k+1))=>ℝ)).measurable.comp
      (@coordinate_vector_measurable Ω (F n) _ _ _ hem)).stronglyMeasurable
  have hvariance (j : ℕ) : μ[(fun ω=>w j ω*w j ω)|F j]=ᵐ[μ]fun _=>κ:=by
    simpa only [pow_two] using hvar j
  obtain ⟨G,hG,hP,hGood⟩:=hProbability μ F hTropp w (fun j=>(hw j).stronglyMeasurable) hhigh hmean hvariance R hR hRb ee hee
    (fun z ω=>actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) z)
    (fun z ω=>actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) z)
    (fun ω n=>by
      have hh:=actual_signal_plant_equation p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) n
      simpa only [hmodelA,hmodelB,actualNoiseSignal,Int.natCast_nonneg,if_pos,Int.toNat_natCast] using hh)
  refine ⟨G,hG,hP,?_⟩
  intro ω hω N hball
  apply hGood ω hω N
  intro t ht
  exact (coordinate_vector_euclidean_bound m (k+1) (e (t-(p+(q+1)-1)) ω)).trans
    (mul_le_mul_of_nonneg_left (hball _ (by have ht':=(Finset.mem_Ico.mp ht).2;omega)) (by norm_num))
end GramCov.LocalEnergy
