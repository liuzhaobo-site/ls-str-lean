import Paper.SourceIdealApplication
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
  MeasureTheory ProbabilityTheory Filter Set Paper002.Moment.BurstWindow
open scoped BigOperators ENNReal ProbabilityTheory
/-- Actual noise and reference terms have simultaneous conditional probability control from the original raw moment model, with constants before all initial matrices and c0. -/
theorem source_actual_ideal_full_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (hmin : ∀z : ℂ,‖z‖≤1→((impulseInputPolynomial p q truth).map Complex.ofRealHom).eval z≠0)
    (Ac Bc : ℝ[X]) (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : GramCov.RLS.Mat m) (F : GramCov.RLS.Mat m) (c : Vec m)
    (hc : ∀i,Summable (fun j=>|((F^j)*ᵥc) i|))
    (Y v s K η : ℝ) (hY : 0≤Y) (hv : 0<v) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hη : 0<η) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let E:=strongEmbedding m (k+1)
    ∃Cphi Cxi Cz : ℝ,0≤Cphi ∧ 0≤Cxi ∧ 0≤Cz ∧ ∀(ℱ : Filtration ℕ mΩ) (r w : ℕ→Ω→ℝ),
    (∀j,Measurable[ℱ (j+1)] (w j))→
    (∀j,μ[(fun ω=>(w j ω)^2)|ℱ j]=ᵐ[μ]fun _=>v)→
    (∀j,positiveConditionalMoment (ℱ j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)→
    (∀j ω,|r j ω|≤Y)→
    ∃G : Set Ω,MeasurableSet G ∧
      (fun _=>1-η)≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|ℱ 0] ∧
      ∀ω∈G,∀L : ℝ,1≤L→
      let z:=fun n=>linearNoiseRun F c w n ω
      let φr:=fun n=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun j=>r j ω) 0 n) (r n ω)
      let o:=fun n=>E*ᵥz n+φr n
      (∀t : ℕ,(∑j∈Finset.range t,‖WithLp.toLp 2 (o j)‖^2)≤Cphi*(L+t)) ∧
      (∀t : ℕ,(∑j∈Finset.range t,‖WithLp.toLp 2 (z j)‖^2)≤Cz*(L+t)) ∧
      (∀t : ℕ,∀x : Vec m,
        ‖WithLp.toLp 2 ((∑j∈Finset.range t,(Matrix.vecMulVec (z j) (z j)-(1:Mat m)))*ᵥx)‖^2≤
          Cxi^2*(L+t)^2*‖WithLp.toLp 2 x‖^2) := by
  dsimp only
  obtain ⟨R,hR,hnoise⟩:=uniform_noise_energy_probability μ v s K η hv hs hs4 hK hη
  let B:=v+1+R
  have hB : 0≤B:=by dsimp only [B];positivity
  obtain ⟨Cphi,Cxi,hCphi,hCxi,hbounds⟩:=source_actual_ideal_centered_bounds p q m k truth hmin Ac Bc S W F c hc Y B hY hB
  let Kz:=∑i : Fin m,(∑'j,|((F^j)*ᵥc) i|)^2
  have hKz : 0≤Kz:=Finset.sum_nonneg (fun i hi=>sq_nonneg _)
  refine ⟨Cphi,Cxi,Kz*B,hCphi,hCxi,mul_nonneg hKz hB,?_⟩
  intro ℱ r w hw hvar hhigh hr
  let G : Set Ω:={ω|∀N : ℕ,(∑j∈Finset.range N,(w j ω)^2)≤(v+1)*(N:ℝ)+R}
  have hG : MeasurableSet G:=by
    simp only [G,Set.setOf_forall]
    exact MeasurableSet.iInter (fun N=>measurableSet_le
      (Finset.measurable_sum _ (fun j hj=>((hw j).mono (ℱ.le (j+1)) le_rfl).pow_const 2)) measurable_const)
  refine ⟨G,hG,hnoise ℱ w hw hvar hhigh,?_⟩
  intro ω hω L hL
  have he (t : ℕ) : (∑j∈Finset.range t,(w j ω)^2)≤B*(L+t):=by
    have hh:=hω t
    have hn : 0≤(t:ℝ):=Nat.cast_nonneg _
    have hh' : R≤B*L:=by
      have hbR : R≤B:=by dsimp only [B];linarith
      exact hbR.trans (le_mul_of_one_le_right hB hL)
    have ht : (v+1)*(t:ℝ)≤B*(t:ℝ):=mul_le_mul_of_nonneg_right (by dsimp only [B];linarith) hn
    nlinarith only [hh,hh',ht]
  have hh:=hbounds (fun j=>r j ω) (fun j=>w j ω) L (by linarith) (fun j=>hr j ω) he
  dsimp only at hh
  refine ⟨?_,?_,?_⟩
  · simpa only [source_noise_run_pathwise] using hh.1
  · intro t
    have hz:=actual_stable_noise_prefix_energy F c hc w t ω
    exact hz.trans ((mul_le_mul_of_nonneg_left (he t) hKz).trans_eq (by ring))
  · simpa only [source_noise_run_pathwise] using hh.2

end GramCov.RecordMeasure
