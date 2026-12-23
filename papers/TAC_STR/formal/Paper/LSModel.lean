import Paper.LSProbability
import Paper.RLSDeterminant
import Paper.ClosedLoop

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.RLS

theorem information_adapted_initial {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (F : Filtration ℕ mΩ) (M : Ω → Mat d) (φ : ℕ → Ω → Vec d)
    (hM : Measurable[F 0] M) (hφ : ∀ n, Measurable[F n] (φ n)) (n : ℕ) :
    Measurable[F n] (fun ω => information (M ω) (fun j => φ j ω) n) := by
  induction n with
  | zero => simpa only [information, Finset.sum_range_zero, add_zero] using hM
  | succ n ih =>
    have he : (fun ω => information (M ω) (fun j => φ j ω) (n+1)) =
        fun ω => informationNext (information (M ω) (fun j => φ j ω) n) (φ n ω) := by
      funext ω
      exact information_successor _ _ _
    rw [he]
    exact @measurable_information_next Ω (F (n+1)) d _ _
      (ih.mono (F.mono (Nat.le_succ n)) le_rfl)
      ((hφ n).mono (F.mono (Nat.le_succ n)) le_rfl)

theorem estimates_adapted_initial {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (F : Filtration ℕ mΩ) (M : Ω → Mat d) (φ : ℕ → Ω → Vec d)
    (y : ℕ → Ω → ℝ) (b : Ω → Vec d)
    (hM : Measurable[F 0] M) (hb : Measurable[F 0] b)
    (hφ : ∀ n, Measurable[F n] (φ n)) (hy : ∀ n, Measurable[F (n+1)] (y n)) (n : ℕ) :
    Measurable[F n] (fun ω => estimates (M ω) (fun j => φ j ω) (fun j => y j ω) (b ω) n) := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    exact @measurable_rls_update Ω (F (n+1)) d _ _ _ _
      ((information_adapted_initial F M φ hM hφ n).mono (F.mono (Nat.le_succ n)) le_rfl)
      (ih.mono (F.mono (Nat.le_succ n)) le_rfl)
      ((hφ n).mono (F.mono (Nat.le_succ n)) le_rfl) (hy n)

theorem actual_ls_energy_identity {d : ℕ} (M : Mat d) (φ : ℕ → Vec d)
    (b truth : Vec d) (w : ℕ → ℝ) (hM : M.PosDef) (n : ℕ) :
    let θ := estimates M φ (fun j => φ j ⬝ᵥ truth + w j) b
    energy (information M φ (n+1)) (θ (n+1) - truth) =
      energy (information M φ n) (θ n - truth) + w n ^ 2 -
        ((φ n ⬝ᵥ truth - φ n ⬝ᵥ θ n) + w n) ^ 2 / (1 + leverage (information M φ n) (φ n)) := by
  dsimp only
  rw [information_successor, estimates]
  exact rls_energy_identity _ _ _ _ _ _ (information_positive_all _ _ hM n) rfl

theorem actual_ls_high_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v s K η : ℝ) (hv : 0 < v)
    (hs : 2 < s) (hs4 : s ≤ 4) (hη : 0 < η) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      ∀ (d : ℕ) (truth : Vec d) (F : Filtration ℕ mΩ) (M₀ : Ω → Mat d)
        (b : Ω → Vec d) (φ : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ),
      (∀ ω, (M₀ ω).PosDef) → Measurable[F 0] M₀ → Measurable[F 0] b →
      (∀ n, Measurable[F n] (φ n)) → (∀ n, Measurable[F (n+1)] (w n)) →
      (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
      (∀ n, μ[(fun ω => w n ω ^ 2) | F n] =ᵐ[μ] fun _ => v) →
      (∀ n, positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal (|w n ω| ^ s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K) →
      let M := fun n ω => information (M₀ ω) (fun j => φ j ω) n
      let θ := fun n ω => estimates (M₀ ω) (fun j => φ j ω)
        (fun j => φ j ω ⬝ᵥ truth + w j ω) (b ω) n
      let e := fun n ω => φ n ω ⬝ᵥ truth - φ n ω ⬝ᵥ θ n ω
      let h := fun n ω => leverage (M n ω) (φ n ω)
      let V := fun n ω => energy (M n ω) (θ n ω - truth)
      (fun _ => 1 - η) ≤ᵐ[μ]
        μ[({ω | ∀ n : ℕ, V n ω + (∑ j ∈ Finset.range n, e j ω ^ 2 / (1 + h j ω)) ≤
          C * (V 0 ω + R + Real.log ((M n ω).det / (M₀ ω).det))}).indicator
          (fun _ => (1 : ℝ)) | F 0] := by
  obtain ⟨R, hR, hprob⟩ := GramCov.PredictableClock.ls_energy_high_probability μ v s (max K 0) η
    hv hs hs4 (le_max_right _ _) hη
  refine ⟨2*(v+1), R, by positivity, hR, ?_⟩
  intro d truth F M₀ b φ w hM hMm hbm hφ hw hmean hvariance hhigh
  dsimp only
  let M : ℕ → Ω → Mat d := fun n ω => information (M₀ ω) (fun j => φ j ω) n
  let θ : ℕ → Ω → Vec d := fun n ω => estimates (M₀ ω) (fun j => φ j ω)
    (fun j => φ j ω ⬝ᵥ truth + w j ω) (b ω) n
  let e : ℕ → Ω → ℝ := fun n ω => φ n ω ⬝ᵥ truth - φ n ω ⬝ᵥ θ n ω
  let h : ℕ → Ω → ℝ := fun n ω => leverage (M n ω) (φ n ω)
  let V : ℕ → Ω → ℝ := fun n ω => energy (M n ω) (θ n ω - truth)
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
