import LegacyPaper002.FirUniformComparison

set_option autoImplicit false
open Matrix Polynomial Set MeasureTheory ProbabilityTheory
namespace Paper002.Moment

theorem closed_run_initial_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω → ClosedState p q) (hs₀ : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable[F 0] (r j))
    (hw : ∀ j, Measurable[F (j+1)] (w j)) (n : ℕ) :
    Measurable[F n] (fun ω => closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) := by
  induction n with
  | zero => exact hs₀
  | succ n ih =>
    exact @measurable_closed_step Ω (F (n+1)) p q truth _ _ _
      (ih.mono (F.mono (Nat.le_succ n)) le_rfl) ((hr n).mono (F.mono (Nat.zero_le _)) le_rfl) (hw n)

theorem fir_actual_information_measurable {Ω : Type*} [MeasurableSpace Ω] (q : ℕ)
    (s : Ω → ClosedState 0 q) (hs : Measurable s) : Measurable (fun ω => firActualInformation q (s ω)) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact (measurable_pi_apply (Fin.natAdd 0 j)).comp ((measurable_pi_apply (Fin.natAdd 0 i)).comp hs.fst.snd)

theorem known_majorant_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (H : ℕ → Ω → Mat d) (ζ : ℕ → Ω → ℝ)
    (hH : ∀ n, Measurable (H n)) (hζ : ∀ n, Measurable (ζ n)) (n : ℕ) :
    Measurable (fun ω => knownMajorant (fun j => H j ω) (fun j => ζ j ω) n) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hH n))).add
    (((hζ n).pow_const 2).mul measurable_const))

theorem parameter_time_measurable_prefix {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) {q : ℕ} (b : Vec (q+1)) (δ : ℝ) (s : ℕ → Ω → ClosedState 0 q)
    (hs : ∀ n, Measurable[F n] (s n)) (n : ℕ) :
    MeasurableSet[F n] {ω | parameterTime b δ (fun j => s j ω) ≤ (n:WithTop ℕ)} := by
  have hd (j : ℕ) (hj : j ≤ n) : Measurable[F n] (fun ω => ‖WithLp.toLp 2 (firActualParameter q (s j ω)-b)‖) := by
    have hm : Measurable[F n] (fun ω => firActualParameter q (s j ω)) := by
      letI : MeasurableSpace Ω := F n
      apply measurable_pi_lambda
      intro i
      exact (measurable_pi_apply (Fin.natAdd 0 i)).comp (((hs j).mono (F.mono hj) le_rfl).fst.fst)
    exact euclidean_norm_measurable (mΩ:=F n) _ (hm.sub measurable_const)
  have heq : {ω | parameterTime b δ (fun j => s j ω) ≤ (n:WithTop ℕ)}=
      ⋃ j : ℕ, ⋃ (_h : j ≤ n), {ω | δ ≤ ‖WithLp.toLp 2 (firActualParameter q (s j ω)-b)‖} := by
    ext ω
    simp only [Set.mem_setOf_eq,parameterTime,first_failure_le_iff,Set.mem_iUnion,exists_prop]
  rw [heq]
  exact MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun hj => measurableSet_le measurable_const (hd j hj)))

theorem initial_parameter_distance {q : ℕ} (b : Vec (q+1)) (δ L : ℝ) (hδ : 0 ≤ δ) (hL : 0 < L)
    (s : ClosedState 0 q)
    (hlower : ∀ x : Vec (q+1), L*coordinateSquare x ≤ x ⬝ᵥ(firActualInformation q s*ᵥx))
    (henergy : (firActualParameter q s-b) ⬝ᵥ(firActualInformation q s*ᵥ(firActualParameter q s-b)) ≤ L*δ^2/16) :
    ‖WithLp.toLp 2 (firActualParameter q s-b)‖ ≤ δ := by
  have hh := (hlower (firActualParameter q s-b)).trans henergy
  rw [coordinate_square_euclidean] at hh
  apply le_of_sq_le_sq _ hδ
  nlinarith [norm_nonneg (WithLp.toLp 2 (firActualParameter q s-b))]

end Paper002.Moment
