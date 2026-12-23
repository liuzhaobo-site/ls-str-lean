import Paper.ClosedLoopReuse
import Paper.LocalInformation
import Paper.LocalNoiseEnergy

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology BigOperators MatrixOrder Matrix.Norms.Operator
namespace GramCov.LocalEnergy

theorem actual_local_information_log (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ, ‖z‖≤1 →
      ((Polynomial.ofFn (q+1) (GramCov.GrowthState.trueInputCoefficients p q truth)).map
        Complex.ofRealHom).eval z≠0)
    (Y Q : ℝ) (hQ : 0≤Q) :
    ∃ M δ C : ℝ,1≤M ∧ 0<δ ∧ 0<C ∧
      ∀ (s₀ : Paper002.ClosedState p q) (r w : ℕ → ℝ) (R L H : ℝ) (N : ℕ),
      s₀.1.2.PosDef → 0≤R → 1≤L → L≤H → L • (1 : Mat (p+(q+1)))≤s₀.1.2 →
      (∀ j<N,|r j|≤Y) →
      (∀ j<N,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w j)≠0) →
      (∀ j<N,‖WithLp.toLp 2 ((Paper002.closedRun p q truth s₀ r w j).1.1-truth)‖≤δ) →
      (∑ j ∈ Finset.range N,(w j)^2)≤Q*(N : ℝ)+R →
      Real.log ((Paper002.closedRun p q truth s₀ r w N).1.2.det/s₀.1.2.det)≤
        ((p+(q+1) : ℕ) : ℝ)*(Real.log (1+C)+1+
          GramCov.GrowthState.trueplantStateEnergy p q truth hB M s₀+R+
          Real.log (H/L)+Real.log (1+(N : ℝ)/H)) := by
  obtain ⟨M,δ,K,hM,hδ,hK,hprefix⟩ := actual_local_regressor_prefix p q truth hB
  let C : ℝ := K*(1+Y^2+Q)
  have hC : 0<C := mul_pos hK (by nlinarith [sq_nonneg Y])
  have hCK : K≤C := by dsimp only [C];nlinarith [mul_nonneg hK.le (sq_nonneg Y),mul_nonneg hK.le hQ]
  have hCQ : K*(Y^2+Q)≤C := by dsimp only [C];linarith
  refine ⟨M,δ,C,hM,hδ,hC,?_⟩
  intro s₀ r w R L H N hA hR hL hH hAL hr hgain herror hnoise
  let φ := Paper002.closedTrajectory p q truth s₀ r w
  let D := 1+GramCov.GrowthState.trueplantStateEnergy p q truth hB M s₀+R
  have hD0 := GramCov.GrowthState.trueplant_energy_nonnegative p q truth hB M s₀
  have hD : 0≤D := by dsimp only [D];linarith
  have hprefix' := hprefix s₀ r w Y N hr hgain herror
  change regressorEnergy φ N≤K*(1+GramCov.GrowthState.trueplantStateEnergy p q truth hB M s₀+
    Y^2*(N : ℝ)+∑ j ∈ Finset.range N,(w j)^2) at hprefix'
  have hnoise' := mul_le_mul_of_nonneg_left hnoise hK.le
  have hconst := mul_le_mul_of_nonneg_right hCK hD
  have htime := mul_le_mul_of_nonneg_right hCQ (Nat.cast_nonneg (α := ℝ) N)
  have henergy : (∑ j ∈ Finset.range N,coordinateSquare (φ j))≤C*(D+(N : ℝ)) := by
    dsimp only [regressorEnergy,D] at hprefix' hconst ⊢
    nlinarith only [hprefix',hnoise',hconst,htime]
  have hlog := information_log_energy_bound s₀.1.2 hA φ N L (C*(D+(N : ℝ)))
    (lt_of_lt_of_le zero_lt_one hL) (by positivity) hAL henergy
  have hclock := local_information_log_clock C D L H (N : ℝ) hC.le hD hL hH (Nat.cast_nonneg N)
  have hfinal := hlog.trans (mul_le_mul_of_nonneg_left hclock (Nat.cast_nonneg (p+(q+1))))
  rw [←Paper002.closed_information p q truth s₀ r w N] at hfinal
  simpa only [D,add_assoc] using hfinal

theorem actual_local_weighted_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ, ‖z‖≤1 →
      ((Polynomial.ofFn (q+1) (GramCov.GrowthState.trueInputCoefficients p q truth)).map
        Complex.ofRealHom).eval z≠0)
    (Y v s K η : ℝ) (hv : 0<v) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hη : 0<η) :
    ∃ M δ C Cinfo Rls Rw : ℝ,1≤M ∧ 0<δ ∧ 0≤C ∧ 0<Cinfo ∧ 0≤Rls ∧ 0≤Rw ∧
      ∀ (F : Filtration ℕ mΩ) (s₀ : Ω → Paper002.ClosedState p q) (r w : ℕ → Ω → ℝ),
      (∀ ω,(s₀ ω).1.2.PosDef) → Measurable[F 0] s₀ →
      (∀ j,Measurable[F 0] (r j)) → (∀ j ω,|r j ω|≤Y) →
      (∀ j,Measurable[F (j+1)] (w j)) →
      (∀ j,μ[w j|F j]=ᵐ[μ] fun _ => 0) →
      (∀ j,μ[(fun ω => w j ω^2)|F j]=ᵐ[μ] fun _ => v) →
      (∀ j,positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]
        fun _ => ENNReal.ofReal K) →
      (∀ᵐ ω ∂μ,∀ j,Paper002.closedGain p q
        (Paper002.closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) j)≠0) →
      ∃ G : Set Ω,MeasurableSet G ∧
        (fun _ => 1-η)≤ᵐ[μ] μ[G.indicator (fun _ => (1 : ℝ))|F 0] ∧
        let run := fun n ω => Paper002.closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n;
        let φ := fun n ω => Paper002.closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n;
        let e := fun n ω => Paper002.closedResidual p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n;
        let h := fun n ω => Paper002.leverage (run n ω).1.2 (φ n ω);
        let V := fun n ω => Paper002.energy (run n ω).1.2 ((run n ω).1.1-truth);
        ∀ ω ∈ G,∀ L H : ℝ,∀ N : ℕ,
          1≤L → L≤H → L • (1 : Mat (p+(q+1)))≤(s₀ ω).1.2 →
          (∀ j<N,Paper002.closedGain p q (run j ω)≠0) →
          (∀ j<N,‖WithLp.toLp 2 ((run j ω).1.1-truth)‖≤δ) →
          V N ω+(∑ j ∈ Finset.range N,e j ω^2/(1+h j ω))≤
            C*(V 0 ω+Rls+((p+(q+1) : ℕ) : ℝ)*(Real.log (1+Cinfo)+1+
              GramCov.GrowthState.trueplantStateEnergy p q truth hB M (s₀ ω)+Rw+
              Real.log (H/L)+Real.log (1+(N : ℝ)/H))) := by
  classical
  obtain ⟨M,δ,Cinfo,hM,hδ,hCinfo,hinfo⟩ := actual_local_information_log p q truth hB Y (v+1)
    (by linarith)
  obtain ⟨C,Rls,hC,hRls,hls⟩ := reused_ls_restart_high_probability μ v s K (η/2) hv hs hs4 (by positivity)
  obtain ⟨Rw,hRw,hnoise⟩ := uniform_noise_energy_probability μ v s K (η/2) hv hs hs4 hK (by positivity)
  refine ⟨M,δ,C,Cinfo,Rls,Rw,hM,hδ,hC,hCinfo,hRls,hRw,?_⟩
  intro F s₀ r w hA hs₀ hr hrbound hw hmean hvar hhigh hdefined
  dsimp only
  let run := fun n ω => Paper002.closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let φ := fun n ω => Paper002.closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let e := fun n ω => Paper002.closedResidual p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let h := fun n ω => Paper002.leverage (run n ω).1.2 (φ n ω)
  let V := fun n ω => Paper002.energy (run n ω).1.2 ((run n ω).1.1-truth)
  let A : Set Ω := {ω | ∀ N : ℕ,V N ω+(∑ j ∈ Finset.range N,e j ω^2/(1+h j ω))≤
    C*(V 0 ω+Rls+Real.log ((run N ω).1.2.det/(s₀ ω).1.2.det))}
  let B : Set Ω := {ω | ∀ N : ℕ,(∑ j ∈ Finset.range N,w j ω^2)≤(v+1)*(N : ℝ)+Rw}
  have hrun (n : ℕ) : Measurable[F n] (run n) := by
    simpa only [run,closed_run_reuse] using GramCov.closed_run_random_initial_adapted F p q truth s₀ hs₀ r w hr hw n
  have hphi (n : ℕ) : Measurable[F n] (φ n) := by
    exact @GramCov.measurable_closed_phi Ω (F n) p q _ _ (hrun n)
      ((hr n).mono (F.mono (Nat.zero_le n)) le_rfl)
  have he (n : ℕ) : Measurable (e n) := by
    change Measurable (fun ω => φ n ω ⬝ᵥ truth-r n ω)
    exact ((@GramCov.measurable_dot_product Ω (F n) _ _ _ (hphi n) measurable_const).mono
      (F.le n) le_rfl).sub ((hr n).mono (F.le 0) le_rfl)
  have hVm (n : ℕ) : Measurable (V n) := by
    let θ := fun ω => (run n ω).1.1-truth
    have hm : Measurable (fun ω => (run n ω).1.2) := ((hrun n).mono (F.le n) le_rfl).fst.snd
    have ht : Measurable θ := ((hrun n).mono (F.le n) le_rfl).fst.fst.sub measurable_const
    exact @GramCov.measurable_dot_product Ω mΩ _ _ _ ht
      (@GramCov.measurable_matrix_mulVec Ω mΩ _ _ _ hm ht)
  have hhm (n : ℕ) : Measurable (h n) := by
    have hm : Measurable (fun ω => (run n ω).1.2) := ((hrun n).mono (F.le n) le_rfl).fst.snd
    have hp : Measurable (φ n) := (hphi n).mono (F.le n) le_rfl
    exact @GramCov.measurable_dot_product Ω mΩ _ _ _ hp
      (@GramCov.measurable_matrix_mulVec Ω mΩ _ _ _ ((GramCov.measurable_matrix_inverse _).comp hm) hp)
  have hAm : MeasurableSet A := by
    simp only [A,Set.setOf_forall]
    apply MeasurableSet.iInter
    intro N
    exact measurableSet_le ((hVm N).add (Finset.measurable_sum _ fun j _ =>
      ((he j).pow_const 2).div (measurable_const.add (hhm j))))
      (measurable_const.mul (((hVm 0).add_const Rls).add
        (((continuous_id.matrix_det.measurable.comp (((hrun N).mono (F.le N) le_rfl).fst.snd)).div
          (continuous_id.matrix_det.measurable.comp ((hs₀.mono (F.le 0) le_rfl).fst.snd))).log)))
  have hBm : MeasurableSet B := by
    simp only [B,Set.setOf_forall]
    exact MeasurableSet.iInter fun N => measurableSet_le
      (Finset.measurable_sum _ fun j _ => ((hw j).mono (F.le (j+1)) le_rfl).pow_const 2) measurable_const
  have hpA := hls p q truth F s₀ r w hA hs₀ hr hw hmean hvar hhigh hdefined
  have hpB := hnoise F w hw hvar hhigh
  have hp := GramCov.PredictableClock.conditional_intersection_lower (F 0) μ (F.le 0) A B hAm hBm
    (η/2) (η/2) hpA hpB
  refine ⟨A ∩ B,hAm.inter hBm,?_,?_⟩
  · simpa only [show η/2+η/2=η by ring] using hp
  · intro ω hω L H N hL hH hAL hgain herror
    have hi := hinfo (s₀ ω) (fun j => r j ω) (fun j => w j ω) Rw L H N (hA ω) hRw hL hH hAL
      (fun j _ => hrbound j ω) hgain herror (hω.2 N)
    have hs := hω.1 N
    have hc := mul_le_mul_of_nonneg_left hi hC
    change V N ω+(∑ j ∈ Finset.range N,e j ω^2/(1+h j ω))≤_
    change Real.log ((run N ω).1.2.det/(s₀ ω).1.2.det)≤_ at hi
    nlinarith only [hs,hc]

end GramCov.LocalEnergy
