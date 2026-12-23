import Paper.SourceWeightedLS

set_option autoImplicit false
set_option maxHeartbeats 8000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking GramCov.GrowthState
open scoped BigOperators ENNReal ProbabilityTheory Topology MatrixOrder
namespace GramCov.RLS
theorem actual_ls_uniform_coefficient {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v s K η : ℝ) (hv : 0 < v)
    (hs : 2 < s) (hs4 : s ≤ 4) (hη : 0 < η) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ (d : ℕ) (truth : GramCov.RLS.Vec d) (F : Filtration ℕ mΩ) (M₀ : Ω → GramCov.RLS.Mat d)
        (b : Ω → GramCov.RLS.Vec d) (φ : ℕ → Ω → GramCov.RLS.Vec d) (w : ℕ → Ω → ℝ),
      (∀ ω, (M₀ ω).PosDef) → Measurable[F 0] M₀ → Measurable[F 0] b →
      (∀ n, Measurable[F n] (φ n)) → (∀ n, Measurable[F (n+1)] (w n)) →
      (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
      (∀ n, μ[(fun ω => w n ω ^ 2) | F n] =ᵐ[μ] fun _ => v) →
      (∀ n, positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal (|w n ω| ^ s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K) →
      let M := fun n ω => GramCov.RLS.information (M₀ ω) (fun j => φ j ω) n
      let θ := fun n ω => GramCov.RLS.estimates (M₀ ω) (fun j => φ j ω)
        (fun j => φ j ω ⬝ᵥ truth + w j ω) (b ω) n
      let e := fun n ω => φ n ω ⬝ᵥ truth - φ n ω ⬝ᵥ θ n ω
      let h := fun n ω => GramCov.RLS.leverage (M n ω) (φ n ω)
      let V := fun n ω => GramCov.RLS.energy (M n ω) (θ n ω - truth)
      (fun _ => 1 - η) ≤ᵐ[μ]
        μ[({ω | ∀ n : ℕ, V n ω + (∑ j ∈ Finset.range n, e j ω ^ 2 / (1 + h j ω)) ≤
          (2*(v+1)) * (V 0 ω + R + Real.log ((M n ω).det / (M₀ ω).det))}).indicator
          (fun _ => (1 : ℝ)) | F 0] := by
  obtain ⟨R, hR, hprob⟩ := GramCov.PredictableClock.ls_energy_high_probability μ v s (max K 0) η
    hv hs hs4 (le_max_right _ _) hη
  refine ⟨R,hR,?_⟩
  intro d truth F M₀ b φ w hM hMm hbm hφ hw hmean hvariance hhigh
  dsimp only
  let M : ℕ → Ω → GramCov.RLS.Mat d := fun n ω => GramCov.RLS.information (M₀ ω) (fun j => φ j ω) n
  let θ : ℕ → Ω → GramCov.RLS.Vec d := fun n ω => GramCov.RLS.estimates (M₀ ω) (fun j => φ j ω)
    (fun j => φ j ω ⬝ᵥ truth + w j ω) (b ω) n
  let e : ℕ → Ω → ℝ := fun n ω => φ n ω ⬝ᵥ truth - φ n ω ⬝ᵥ θ n ω
  let h : ℕ → Ω → ℝ := fun n ω => GramCov.RLS.leverage (M n ω) (φ n ω)
  let V : ℕ → Ω → ℝ := fun n ω => GramCov.RLS.energy (M n ω) (θ n ω - truth)
  have hMp (n : ℕ) (ω : Ω) : (M n ω).PosDef := information_positive_all _ _ (hM ω) n
  have hMa (n : ℕ) : Measurable[F n] (M n) := information_adapted_initial F M₀ φ hMm hφ n
  have hya (n : ℕ) : Measurable[F (n+1)] (fun ω => φ n ω ⬝ᵥ truth + w n ω) :=
    ((@measurable_dot_product Ω (F n) d (φ n) (fun _ => truth) (hφ n) measurable_const).mono
      (F.mono (Nat.le_succ n)) le_rfl).add (hw n)
  have hθa (n : ℕ) : Measurable[F n] (θ n) := estimates_adapted_initial F M₀ φ _ b hMm hbm hφ hya n
  have hea (n : ℕ) : Measurable[F n] (e n) :=
    (@measurable_dot_product Ω (F n) d _ _ (hφ n) measurable_const).sub (@measurable_dot_product Ω (F n) d _ _ (hφ n) (hθa n))
  have hha (n : ℕ) : Measurable[F n] (h n) :=
    @measurable_dot_product Ω (F n) d _ _ (hφ n)
      (@measurable_matrix_mulVec Ω (F n) d _ _ ((measurable_matrix_inverse d).comp (hMa n)) (hφ n))
  have hh0 (n : ℕ) (ω : Ω) : 0 ≤ h n ω := leverage_nonnegative _ _ (hMp n ω)
  have hVa (n : ℕ) : Measurable[F n] (V n) :=
    @measurable_dot_product Ω (F n) d _ _ ((hθa n).sub measurable_const)
      (@measurable_matrix_mulVec Ω (F n) d _ _ (hMa n) ((hθa n).sub measurable_const))
  have hV0 (n : ℕ) (ω : Ω) : 0 ≤ V n ω := (hMp n ω).posSemidef.2 _
  have hhigh' (n : ℕ) : positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w n ω| ^ s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal (max K 0) :=
    (hhigh n).trans (ae_of_all μ fun _ => ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hid (n : ℕ) (ω : Ω) : V (n+1) ω = V n ω + w n ω ^ 2 -
      (e n ω + w n ω) ^ 2 / (1 + h n ω) :=
    actual_ls_energy_identity (M₀ ω) (fun j => φ j ω) (b ω) truth (fun j => w j ω) (hM ω) n
  have hp := hprob F V e h w (fun n => (hVa n).mono (F.le n) le_rfl) hV0 hea hha hh0 hw
    hmean hvariance hhigh' hid
  let E : Set Ω := {ω | ∀ n : ℕ, V n ω + (∑ j ∈ Finset.range n, e j ω ^ 2 / (1 + h j ω)) ≤
    2 * (V 0 ω + R + (v+1) * (∑ j ∈ Finset.range n, h j ω / (1 + h j ω)))}
  let A : Set Ω := {ω | ∀ n : ℕ, V n ω + (∑ j ∈ Finset.range n, e j ω ^ 2 / (1 + h j ω)) ≤
    2*(v+1) * (V 0 ω + R + Real.log ((M n ω).det / (M₀ ω).det))}
  have hes (n : ℕ) : Measurable (fun ω => ∑ j ∈ Finset.range n, e j ω ^ 2 / (1 + h j ω)) :=
    Finset.measurable_sum _ fun j _ =>
      ((hea j).mono (F.le j) le_rfl).pow_const 2 |>.div
        (measurable_const.add ((hha j).mono (F.le j) le_rfl))
  have hgs (n : ℕ) : Measurable (fun ω => ∑ j ∈ Finset.range n, h j ω / (1 + h j ω)) :=
    Finset.measurable_sum _ fun j _ => ((hha j).mono (F.le j) le_rfl).div
      (measurable_const.add ((hha j).mono (F.le j) le_rfl))
  have hEm : MeasurableSet E := by
    simp only [E, Set.setOf_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le
      (((hVa n).mono (F.le n) le_rfl).add (hes n))
      (measurable_const.mul ((((hVa 0).mono (F.le 0) le_rfl).add_const R).add
        (measurable_const.mul (hgs n))))
  have hAm : MeasurableSet A := by
    simp only [A, Set.setOf_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le
      (((hVa n).mono (F.le n) le_rfl).add (hes n))
      (measurable_const.mul ((((hVa 0).mono (F.le 0) le_rfl).add_const R).add
        (((continuous_id.matrix_det.measurable.comp ((hMa n).mono (F.le n) le_rfl)).div
          (continuous_id.matrix_det.measurable.comp (hMm.mono (F.le 0) le_rfl))).log)))
  have hsub : E ⊆ A := by
    intro ω hω n
    have hg := leverage_sum_log_determinant (M₀ ω) (fun j => φ j ω) (hM ω) n
    have hb := hω n
    have hinit : 0 ≤ V 0 ω + R := add_nonneg (hV0 0 ω) hR
    have hc := mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ v+1)
    have hz := mul_nonneg hv.le hinit
    dsimp only [M, h] at hb ⊢
    nlinarith
  have hmono := condExp_mono (m := F 0)
    ((integrable_const (1 : ℝ)).indicator hEm) ((integrable_const (1 : ℝ)).indicator hAm)
    (ae_of_all μ fun ω => by
      by_cases hω : ω ∈ E
      · simp only [Set.indicator_of_mem hω, Set.indicator_of_mem (hsub hω), le_refl]
      · simp only [Set.indicator_of_notMem hω]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  exact hp.trans hmono

end GramCov.RLS
namespace GramCov
open RLS
theorem source_ls_uniform_coefficient {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v s K η : ℝ) (hv : 0 < v)
    (hs : 2 < s) (hs4 : s ≤ 4) (hη : 0 < η) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ (p q : ℕ) (truth : RLS.Vec (p+(q+1))) (F : Filtration ℕ mΩ)
        (s₀ : Ω → GramCov.ClosedState p q) (r w : ℕ → Ω → ℝ),
      (∀ ω, (s₀ ω).1.2.PosDef) → Measurable[F 0] s₀ →
      (∀ n, Measurable[F 0] (r n)) → (∀ n, Measurable[F (n+1)] (w n)) →
      (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
      (∀ n, μ[(fun ω => w n ω ^ 2) | F n] =ᵐ[μ] fun _ => v) →
      (∀ n, Paper002.positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal (|w n ω| ^ s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K) →
      (∀ᵐ ω ∂μ, ∀ n, GramCov.closedGain p q
        (GramCov.closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) ≠ 0) →
      let run := fun n ω => GramCov.closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let φ := fun n ω => GramCov.closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let e := fun n ω => GramCov.closedResidual p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let h := fun n ω => RLS.leverage (run n ω).1.2 (φ n ω)
      let V := fun n ω => RLS.energy (run n ω).1.2 ((run n ω).1.1 - truth)
      (fun _ => 1 - η) ≤ᵐ[μ]
        μ[({ω | ∀ n : ℕ, V n ω + (∑ j ∈ Finset.range n, e j ω ^ 2 / (1 + h j ω)) ≤
          (2*(v+1)) * (V 0 ω + R + Real.log ((run n ω).1.2.det / (s₀ ω).1.2.det))}).indicator
          (fun _ => (1 : ℝ)) | F 0] := by
  obtain ⟨R, hR, hprob⟩ := actual_ls_uniform_coefficient μ v s K η hv hs hs4 hη
  refine ⟨R,hR,?_⟩
  intro p q truth F s₀ r w hM hs₀ hr hw hmean hvariance hhigh hdefined
  dsimp only
  let run := fun n ω => GramCov.closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let φ := fun n ω => GramCov.closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let e := fun n ω => φ n ω ⬝ᵥ truth - φ n ω ⬝ᵥ (run n ω).1.1
  let ε := fun n ω => GramCov.closedResidual p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let h := fun n ω => RLS.leverage (run n ω).1.2 (φ n ω)
  let V := fun n ω => RLS.energy (run n ω).1.2 ((run n ω).1.1 - truth)
  have hφ (n : ℕ) : Measurable[F n] (φ n) :=
    @measurable_closed_phi Ω (F n) p q _ _
      (closed_run_random_initial_adapted F p q truth s₀ hs₀ r w hr hw n)
      ((hr n).mono (F.mono (Nat.zero_le n)) le_rfl)
  have hp := hprob (p+(q+1)) truth F (fun ω => (s₀ ω).1.2) (fun ω => (s₀ ω).1.1) φ w hM
    hs₀.fst.snd hs₀.fst.fst hφ hw hmean hvariance hhigh
  dsimp only at hp
  have hi (n : ℕ) (ω : Ω) : RLS.information (s₀ ω).1.2 (fun j => φ j ω) n = (run n ω).1.2 :=
    (closed_information p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n).symm
  have ht (n : ℕ) (ω : Ω) : RLS.estimates (s₀ ω).1.2 (fun j => φ j ω)
      (fun j => φ j ω ⬝ᵥ truth + w j ω) (s₀ ω).1.1 n = (run n ω).1.1 :=
    (closed_estimates p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n).symm
  simp_rw [hi, ht] at hp
  let E : Set Ω := {ω | ∀ n : ℕ, V n ω + (∑ j ∈ Finset.range n, e j ω ^ 2 / (1 + h j ω)) ≤
    (2*(v+1)) * (V 0 ω + R + Real.log ((run n ω).1.2.det / (s₀ ω).1.2.det))}
  let A : Set Ω := {ω | ∀ n : ℕ, V n ω + (∑ j ∈ Finset.range n, ε j ω ^ 2 / (1 + h j ω)) ≤
    (2*(v+1)) * (V 0 ω + R + Real.log ((run n ω).1.2.det / (s₀ ω).1.2.det))}
  have heq : E.indicator (fun _ => (1 : ℝ)) =ᵐ[μ] A.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hdefined] with ω hgain
    have he (n : ℕ) : e n ω = ε n ω := by
      have hce := closed_ce p q (run n ω) (r n ω) (hgain n)
      change φ n ω ⬝ᵥ truth - φ n ω ⬝ᵥ (run n ω).1.1 = φ n ω ⬝ᵥ truth - r n ω
      exact congrArg (fun x => φ n ω ⬝ᵥ truth - x) hce
    have hmem : ω ∈ E ↔ ω ∈ A := by
      simp only [E, A, Set.mem_setOf_eq]
      simp_rw [he]
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hmem.mp hω)]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (not_congr hmem |>.mp hω)]
  exact hp.trans_eq (condExp_congr_ae heq)

end GramCov
namespace GramCov.LocalEnergy
theorem reused_ls_uniform_coefficient {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v s K η : ℝ) (hv : 0 < v)
    (hs : 2 < s) (hs4 : s ≤ 4) (hη : 0 < η) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ (p q : ℕ) (truth : Vec (p+(q+1))) (F : Filtration ℕ mΩ)
        (s₀ : Ω → Paper002.ClosedState p q) (r w : ℕ → Ω → ℝ),
      (∀ ω, (s₀ ω).1.2.PosDef) → Measurable[F 0] s₀ →
      (∀ n, Measurable[F 0] (r n)) → (∀ n, Measurable[F (n+1)] (w n)) →
      (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
      (∀ n, μ[(fun ω => w n ω ^ 2) | F n] =ᵐ[μ] fun _ => v) →
      (∀ n, Paper002.positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal (|w n ω| ^ s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K) →
      (∀ᵐ ω ∂μ, ∀ n, Paper002.closedGain p q
        (Paper002.closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) ≠ 0) →
      let run := fun n ω => Paper002.closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let φ := fun n ω => Paper002.closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let e := fun n ω => Paper002.closedResidual p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let h := fun n ω => Paper002.leverage (run n ω).1.2 (φ n ω)
      let V := fun n ω => Paper002.energy (run n ω).1.2 ((run n ω).1.1 - truth)
      (fun _ => 1 - η) ≤ᵐ[μ]
        μ[({ω | ∀ n : ℕ, V n ω + (∑ j ∈ Finset.range n, e j ω ^ 2 / (1 + h j ω)) ≤
          (2*(v+1)) * (V 0 ω + R + Real.log ((run n ω).1.2.det / (s₀ ω).1.2.det))}).indicator
          (fun _ => (1 : ℝ)) | F 0] := by
  obtain ⟨R,hR,happly⟩ := GramCov.source_ls_uniform_coefficient μ v s K η hv hs hs4 hη
  refine ⟨R,hR,?_⟩
  intro p q truth F s₀ r w hM hs₀ hr hw hmean hvariance hhigh hdefined
  have hdef : ∀ᵐ ω ∂μ,∀ n,GramCov.closedGain p q
      (GramCov.closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)≠0 := by
    simpa only [closed_run_reuse] using hdefined
  have h := happly p q truth F s₀ r w hM hs₀ hr hw hmean hvariance hhigh hdef
  dsimp only at h ⊢
  simpa only [closed_run_reuse,closed_trajectory_reuse,closed_residual_reuse] using h

theorem actual_local_weighted_uniform_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ, ‖z‖≤1 →
      ((Polynomial.ofFn (q+1) (GramCov.GrowthState.trueInputCoefficients p q truth)).map
        Complex.ofRealHom).eval z≠0)
    (Y v s K : ℝ) (hv : 0<v) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) :
    ∃ M δ Cinfo : ℝ,1≤M ∧ 0<δ ∧ 0<Cinfo ∧
      ∀η : ℝ,0<η→∃Rls Rw : ℝ,0≤Rls ∧ 0≤Rw ∧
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
            (2*(v+1))*(V 0 ω+Rls+((p+(q+1) : ℕ) : ℝ)*(Real.log (1+Cinfo)+1+
              GramCov.GrowthState.trueplantStateEnergy p q truth hB M (s₀ ω)+Rw+
              Real.log (H/L)+Real.log (1+(N : ℝ)/H))) := by
  classical
  obtain ⟨M,δ,Cinfo,hM,hδ,hCinfo,hinfo⟩ := actual_local_information_log p q truth hB Y (v+1)
    (by linarith)
  refine ⟨M,δ,Cinfo,hM,hδ,hCinfo,?_⟩
  intro η hη
  obtain ⟨Rls,hRls,hls⟩ := reused_ls_uniform_coefficient μ v s K (η/2) hv hs hs4 (by positivity)
  obtain ⟨Rw,hRw,hnoise⟩ := uniform_noise_energy_probability μ v s K (η/2) hv hs hs4 hK (by positivity)
  refine ⟨Rls,Rw,hRls,hRw,?_⟩
  intro F s₀ r w hA hs₀ hr hrbound hw hmean hvar hhigh hdefined
  dsimp only
  let run := fun n ω => Paper002.closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let φ := fun n ω => Paper002.closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let e := fun n ω => Paper002.closedResidual p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let h := fun n ω => Paper002.leverage (run n ω).1.2 (φ n ω)
  let V := fun n ω => Paper002.energy (run n ω).1.2 ((run n ω).1.1-truth)
  let A : Set Ω := {ω | ∀ N : ℕ,V N ω+(∑ j ∈ Finset.range N,e j ω^2/(1+h j ω))≤
    (2*(v+1))*(V 0 ω+Rls+Real.log ((run N ω).1.2.det/(s₀ ω).1.2.det))}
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
    have hc := mul_le_mul_of_nonneg_left hi (by positivity : 0≤2*(v+1))
    change V N ω+(∑ j ∈ Finset.range N,e j ω^2/(1+h j ω))≤_
    change Real.log ((run N ω).1.2.det/(s₀ ω).1.2.det)≤_ at hi
    nlinarith only [hs,hc]

theorem source_coordinate_weighted_uniform_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q m k : ℕ) (truth : Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Y v s K : ℝ) (hv : 0<v) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    ∃Kprior δ C : ℝ,1≤Kprior ∧ 0<δ ∧ 0≤C ∧
      ∀ηprob : ℝ,0<ηprob→∃R : ℝ,0≤R ∧
      ∀(F : Filtration ℕ mΩ) (s₀ : Ω→Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ),
      (∀ω,(s₀ ω).1.2.PosDef)→Measurable[F 0] s₀→
      (∀j,Measurable[F 0] (r j))→(∀j ω,|r j ω|≤Y)→
      (∀j,Measurable[F (j+1)] (w j))→(∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)→
      (∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>v)→
      (∀j,positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)→
      (∀ᵐω∂μ,∀j,Paper002.closedGain p q (Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j)≠0)→
      let run:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let e:=fun j ω=>canonicalError p q m k truth (run j ω).1.1 Ac Bc S W hbij
      let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
      let φ:=fun j ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let hh:=fun j ω=>Paper002.leverage (Paper002.information (A0 ω) (fun i=>φ i ω) j) (φ j ω)
      let ε:=fun j ω=>Paper002.closedResidual p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let V:=fun j ω=>coordinateVector (e j ω) ⬝ᵥ((Γᵀ*(run j ω).1.2*Γ)*ᵥcoordinateVector (e j ω))
      ∃G : Set Ω,MeasurableSet G ∧ ((fun _=>1-ηprob)≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|F 0]) ∧
        ∀ω∈G,∀(L H : ℝ) (N : ℕ),Kprior≤L→L≤H→
          (∀x : Vec (m+(k+1)),L*coordinateSquare x≤x ⬝ᵥ(A0 ω*ᵥx))→
          (∀j<N,Paper002.closedGain p q (run j ω)≠0)→(∀j<N,‖e j ω‖≤δ)→
          V N ω+(∑j∈Finset.range N,(ε j ω)^2/(1+hh j ω))≤
            C*(1+V 0 ω+‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2+R+
              Real.log (H/L)+Real.log (1+(N:ℝ)/H)) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  obtain ⟨M,δp,Cinfo,hM,hδp,hCinfo,hprob⟩:=
    actual_local_weighted_uniform_probability μ p q truth hB Y v s K hv hs hs4 hK
  let Cp:=2*(v+1)
  have hCp : 0≤Cp:=by dsimp only [Cp];positivity
  obtain ⟨Kprior,hKprior,hscale⟩:=source_physical_prior_scale p q m k Ac Bc S W hbij
  obtain ⟨Cinit,hCinit,hinit⟩:=observed_initial_state_energy_bound p q truth hB M hM
  let d:=((p+(q+1):ℕ):ℝ)
  let A:=1+d+d*Cinit
  have hd : 0≤d:=Nat.cast_nonneg _
  have hA1 : 1≤A:=by dsimp only [A];nlinarith only [hd,mul_nonneg hd hCinit]
  let δ:=δp/(1+‖parameterErrorEmbedding p q m k Ac Bc S W‖)
  have hδ : 0<δ:=div_pos hδp (by positivity)
  refine ⟨Kprior,δ,Cp*A,hKprior,hδ,mul_nonneg hCp (zero_le_one.trans hA1),?_⟩
  intro ηprob hη
  obtain ⟨Rls,Rw,hRls,hRw,hprobApply⟩:=hprob ηprob hη
  let R:=Rls+d*(Real.log (1+Cinfo)+1+Rw+Real.log Kprior)
  have hAd : d≤A:=by dsimp only [A];nlinarith only [mul_nonneg hd hCinit]
  have hAC : d*Cinit≤A:=by dsimp only [A];nlinarith only [hd]
  have hKp : 0<Kprior:=zero_lt_one.trans_le hKprior
  have hR : 0≤R:=by
    have hlogC : 0≤Real.log (1+Cinfo):=Real.log_nonneg (by linarith)
    have hlogK : 0≤Real.log Kprior:=Real.log_nonneg hKprior
    dsimp only [R]
    positivity
  refine ⟨R,hR,?_⟩
  intro F s₀ r w hI hs₀ hr hrb hw hmean hvar hhigh hdefined
  let trim:=fun ω=>observedInitialState p q (s₀ ω)
  have htm : Measurable[F 0] trim:=@observed_initial_state_measurable Ω (F 0) p q s₀ hs₀
  have hti (ω : Ω) : (trim ω).1.2.PosDef:=hI ω
  have hobs (j : ℕ) (ω : Ω):=observed_initial_run_same p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  have hgainEq (j : ℕ) (ω : Ω) :
      Paper002.closedGain p q (Paper002.closedRun p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j)=
      Paper002.closedGain p q (Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j):=by
    dsimp only [Paper002.closedGain]
    rw [(hobs j ω).1]
  have hdefinedTrim : ∀ᵐω∂μ,∀j,Paper002.closedGain p q
      (Paper002.closedRun p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j)≠0:=by
    filter_upwards [hdefined] with ω hω
    intro j
    rw [hgainEq]
    exact hω j
  obtain ⟨G,hG,hp,hGbound⟩:=hprobApply F trim r w hti htm hr hrb hw hmean hvar hhigh hdefinedTrim
  refine ⟨G,hG,hp,?_⟩
  intro ω hω L H N hLK hLH hprior hgain hsmall
  let run:=fun j=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  let trun:=fun j=>Paper002.closedRun p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j
  let e:=fun j=>canonicalError p q m k truth (run j).1.1 Ac Bc S W hbij
  let phi:=Paper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)
  let cphi:=fun j=>Γᵀ*ᵥphi j
  let A0:=Γᵀ*(s₀ ω).1.2*Γ
  let V:=fun j=>coordinateVector (e j) ⬝ᵥ((Γᵀ*(run j).1.2*Γ)*ᵥcoordinateVector (e j))
  let hh:=fun j=>Paper002.leverage (Paper002.information A0 cphi j) (cphi j)
  let eps:=Paper002.closedResidual p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)
  have hL0 : 0<L:=hKp.trans_le hLK
  have hH0 : 0<H:=hL0.trans_le hLH
  obtain ⟨hLp,hLpL,hAL⟩:=hscale (s₀ ω).1.2 L (hI ω) hLK hprior
  have hsmallp (j : ℕ) (hj : j<N) : ‖WithLp.toLp 2 ((trun j).1.1-truth)‖≤δp:=by
    rw [congrArg Prod.fst (hobs j ω).1]
    exact source_canonical_ball_physical p q m k truth (run j).1.1 Ac Bc S W hbij δp (hsmall j hj)
  have hraw:=hGbound ω hω (L/Kprior) H N hLp (hLpL.trans hLH) hAL
    (fun j hj=>by rw [hgainEq];exact hgain j hj) hsmallp
  have hphiEq (j : ℕ) :
      Paper002.closedTrajectory p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j=phi j:=
    observed_initial_trajectory p q truth (s₀ ω) _ _ j
  have hepsEq (j : ℕ) : Paper002.closedResidual p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j=eps j:=by
    unfold Paper002.closedResidual
    rw [hphiEq]
    rfl
  have hlevEq (j : ℕ) : Paper002.leverage (trun j).1.2
      (Paper002.closedTrajectory p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j)=hh j:=by
    rw [hphiEq,congrArg Prod.snd (hobs j ω).1]
    have hi:=source_closed_coordinate_information p q m k truth Ac Bc S W (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
    dsimp only at hi
    dsimp only [hh,cphi,A0]
    rw [←hi]
    exact (rectangular_leverage_identity Γ (run j).1.2
      (Paper002.closed_information_positive p q truth (s₀ ω) (hI ω) _ _ j)
      (source_coordinate_bijective p q m k Ac Bc S W hbij) (phi j)).symm
  have hVEq (j : ℕ) : Paper002.energy (trun j).1.2 ((trun j).1.1-truth)=V j:=by
    rw [(hobs j ω).1]
    exact (source_coordinate_energy_identity p q m k truth (run j).1.1 Ac Bc S W hbij (run j).1.2).symm
  change Paper002.energy (trun N).1.2 ((trun N).1.1-truth)+
    (∑j∈Finset.range N,(Paper002.closedResidual p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j)^2/
      (1+Paper002.leverage (trun j).1.2 (Paper002.closedTrajectory p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j)))≤
    Cp*(Paper002.energy (trun 0).1.2 ((trun 0).1.1-truth)+Rls+d*(Real.log (1+Cinfo)+1+
      trueplantStateEnergy p q truth hB M (trim ω)+Rw+Real.log (H/(L/Kprior))+Real.log (1+(N:ℝ)/H))) at hraw
  simp_rw [hVEq,hepsEq,hlevEq] at hraw
  rw [prior_scale_log_clock L H Kprior hL0 hH0 hKp] at hraw
  have hVp : 0≤V 0:=by
    rw [←hVEq]
    simpa only [Paper002.energy,star_trivial] using (hI ω).posSemidef.2 ((s₀ ω).1.1-truth)
  have hMs : 0≤‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2:=sq_nonneg _
  have hlogHL : 0≤Real.log (H/L):=Real.log_nonneg ((le_div_iff₀ hL0).mpr (by simpa using hLH))
  have hell : 0≤Real.log (1+(N:ℝ)/H):=Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hH0.le))
  have hstate:=hinit (s₀ ω)
  have hVscale:=mul_le_mul_of_nonneg_right hA1 hVp
  have hRscale:=mul_le_mul_of_nonneg_right hA1 hR
  have hMscale:=mul_le_mul_of_nonneg_right hAC hMs
  have hHLscale:=mul_le_mul_of_nonneg_right hAd hlogHL
  have hellscale:=mul_le_mul_of_nonneg_right hAd hell
  have hstateScale:=mul_le_mul_of_nonneg_left hstate hd
  have hinner : V 0+Rls+d*(Real.log (1+Cinfo)+1+trueplantStateEnergy p q truth hB M (trim ω)+Rw+
      (Real.log (H/L)+Real.log Kprior)+Real.log (1+(N:ℝ)/H))≤
      A*(1+V 0+‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2+R+Real.log (H/L)+Real.log (1+(N:ℝ)/H)):=by
    dsimp only [R] at hRscale ⊢
    nlinarith only [hVscale,hRscale,hMscale,hHLscale,hellscale,hstateScale,zero_le_one.trans hA1]
  exact hraw.trans ((mul_le_mul_of_nonneg_left hinner hCp).trans_eq (by ring))

end GramCov.LocalEnergy
