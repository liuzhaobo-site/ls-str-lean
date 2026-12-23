import Paper.FrozenHistorySeries

set_option autoImplicit false
open Real Matrix Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.FrozenTracking

noncomputable def trimHistory (p q : ℕ) (h : FiniteHistory p q) : FiniteHistory p q:=
  (h.1,Fin.snoc (Fin.init h.2) 0)

theorem finite_input_trim (p q : ℕ) (θ : Vec (p+(q+1))) (h : FiniteHistory p q) (r : ℝ) :
    finiteInput p q θ (trimHistory p q h) r=finiteInput p q θ h r := by
  simp [finiteInput,trimHistory,Fin.init]

theorem finite_phi_trim (p q : ℕ) (θ : Vec (p+(q+1))) (h : FiniteHistory p q) (r : ℝ) :
    finitePhi p q θ (trimHistory p q h) r=finitePhi p q θ h r := by
  unfold finitePhi
  rw [finite_input_trim]
  simp only [trimHistory,Fin.init_snoc]

theorem finite_step_trim (p q : ℕ) (truth θ : Vec (p+(q+1))) (h : FiniteHistory p q) (r w : ℝ) :
    finiteHistoryStep p q truth θ (trimHistory p q h) r w=finiteHistoryStep p q truth θ h r w := by
  rw [finite_step_actual,finite_step_actual,finite_phi_trim,finite_input_trim]
  simp only [trimHistory,Fin.init_snoc]

theorem history_run_trim_succ (p q : ℕ) (truth : Vec (p+(q+1))) (θ : ℕ → Vec (p+(q+1)))
    (h₀ : FiniteHistory p q) (r w : ℕ→ℝ) (n : ℕ) :
    historyRun p q truth θ (trimHistory p q h₀) r w (n+1)=historyRun p q truth θ h₀ r w (n+1) := by
  induction n with
  | zero => exact finite_step_trim p q truth (θ 0) h₀ (r 0) (w 0)
  | succ n ih =>
    change finiteHistoryStep p q truth (θ (n+1)) (historyRun p q truth θ (trimHistory p q h₀) r w (n+1)) (r (n+1)) (w (n+1))=
      finiteHistoryStep p q truth (θ (n+1)) (historyRun p q truth θ h₀ r w (n+1)) (r (n+1)) (w (n+1))
    rw [ih]

theorem history_run_regressor_trim (p q : ℕ) (truth : Vec (p+(q+1))) (θ : ℕ → Vec (p+(q+1)))
    (h₀ : FiniteHistory p q) (r w : ℕ→ℝ) (n : ℕ) :
    finitePhi p q (θ n) (historyRun p q truth θ (trimHistory p q h₀) r w n) (r n)=
      finitePhi p q (θ n) (historyRun p q truth θ h₀ r w n) (r n) := by
  cases n with
  | zero => exact finite_phi_trim p q (θ 0) h₀ (r 0)
  | succ n => rw [history_run_trim_succ]

theorem trimmed_history_energy (p q : ℕ) (h : FiniteHistory p q) :
    ‖WithLp.toLp 2 (historyVector p q (trimHistory p q h))‖^2=
      ‖WithLp.toLp 2 (Fin.append h.1 (Fin.init h.2))‖^2 := by
  rw [←coordinate_square_euclidean,←coordinate_square_euclidean]
  simp only [coordinateSquare,historyVector,trimHistory,Fin.sum_univ_add,
    Fin.append_left,Fin.append_right,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,
    zero_pow (by norm_num : (2:ℕ)≠0),add_zero,Fin.init]

end GramCov.FrozenTracking
