import Paper.BurstHistoryDecomposition
import Paper.TrimHistory
import Paper.BurstKernelApplication
import Paper.ClosedHistory
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Real Matrix Paper002 Paper002.Moment GramCov.GrowthState
open scoped BigOperators
namespace GramCov.FrozenTracking
open Paper002.Moment.BurstWindow

-- latex/main.tex:325-329,1009-1016. The unused extra companion coordinate cannot inflate the original physical history.
theorem actual_varying_history_regressor_energy_trimmed (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ (θ : ℕ → Vec (p+(q+1))) (h₀ : FiniteHistory p q)
      (r w : ℕ → ℝ) (T : ℕ),
      (∀ j<T,θ j (Fin.natAdd p 0)≠0) →
      (∀ j<T,‖WithLp.toLp 2 (θ j-truth)‖≤δ) →
      (∑ j∈Finset.range T,coordinateSquare (finitePhi p q (θ j)
        (historyRun p q truth θ h₀ r w j) (r j)))≤
        C*(‖WithLp.toLp 2 (Fin.append h₀.1 (Fin.init h₀.2))‖^2+
          ∑ j∈Finset.range T,((r j)^2+(w j)^2)) := by
  obtain ⟨δ,C,hδ,hC,he⟩:=actual_varying_history_regressor_energy p q truth hB
  refine ⟨δ,C,hδ,hC,?_⟩
  intro θ h₀ r w T hgain hclose
  have hh:=he θ (trimHistory p q h₀) r w T hgain hclose
  simp_rw [history_run_regressor_trim] at hh
  rw [trimmed_history_energy] at hh
  exact hh

theorem physical_history_closed_norm (p q : ℕ) (s₀ : ClosedState p q) :
    ‖WithLp.toLp 2 (Fin.append (closedHistory p q s₀).1 (Fin.init (closedHistory p q s₀).2))‖^2=
      GuoBursts.physicalHistorySquare p q s₀ := by
  rw [←coordinate_square_euclidean]
  simp only [coordinateSquare,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    closedHistory,Fin.init,GuoBursts.physicalHistorySquare,Fin.coe_castSucc]

-- First and third energies in (C.4), with the actual fixed Γ from (B.1).
theorem varying_transformed_homogeneous_forced_energy (p q m : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Γ : Matrix (Fin (p+(q+1))) (Fin m) ℝ) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ (θ : ℕ → Vec (p+(q+1))) (s₀ : ClosedState p q)
      (r w : ℕ → ℝ) (T : ℕ),
      (∀ j<T,θ j (Fin.natAdd p 0)≠0) →
      (∀ j<T,‖WithLp.toLp 2 (θ j-truth)‖≤δ) →
      (∑ j∈Finset.range T,‖WithLp.toLp 2 (Γᵀ*ᵥfinitePhi p q (θ j)
        (historyRun p q truth θ (closedHistory p q s₀) 0 0 j) 0)‖^2)≤
        C*GuoBursts.physicalHistorySquare p q s₀ ∧
      (∑ j∈Finset.range T,‖WithLp.toLp 2 (Γᵀ*ᵥfinitePhi p q (θ j)
        (historyRun p q truth θ 0 r w j) (r j))‖^2)≤
        C*∑ j∈Finset.range T,((r j)^2+(w j)^2) := by
  obtain ⟨δ,C₀,hδ,hC₀,he⟩:=actual_varying_history_regressor_energy_trimmed p q truth hB
  let B:=(1+‖GramCov.euclideanOperator Γᵀ‖)^2
  have hB0 : 0<B := by dsimp [B];positivity
  refine ⟨δ,B*C₀,hδ,mul_pos hB0 hC₀,?_⟩
  intro θ s₀ r w T hgain hclose
  have hhom:=he θ (closedHistory p q s₀) 0 0 T hgain hclose
  simp only [Pi.zero_apply,zero_pow (by norm_num : 2≠0),zero_add,Finset.sum_const_zero,add_zero,
    physical_history_closed_norm] at hhom
  have hforced:=he θ 0 r w T hgain hclose
  have hz : Fin.append (0:FiniteHistory p q).1 (Fin.init (0:FiniteHistory p q).2)=0 := by
    ext i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;> simp [Fin.init]
  simp only [hz,WithLp.toLp_zero,norm_zero,zero_pow (by norm_num : 2≠0),zero_add] at hforced
  have hbound (φ : ℕ → Vec (p+(q+1))) :
      (∑ j∈Finset.range T,‖WithLp.toLp 2 (Γᵀ*ᵥφ j)‖^2)≤
        B*∑ j∈Finset.range T,coordinateSquare (φ j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [coordinate_square_euclidean]
    exact finite_matrix_squared_norm_bound Γᵀ (φ j)
  constructor
  · exact (hbound _).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hhom hB0.le)
  · exact (hbound _).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hforced hB0.le)

end GramCov.FrozenTracking
