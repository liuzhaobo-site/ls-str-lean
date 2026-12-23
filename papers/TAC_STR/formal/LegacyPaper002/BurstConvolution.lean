import LegacyPaper002.BurstPlant
import LegacyPaper002.BurstResponse
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

noncomputable def actualPlantMatrix (p q : ℕ) (truth : Vec (p+(q+1))) : Mat (p+(q+1)) :=
  LinearMap.toMatrix' (plantHistoryMap p q truth)

noncomputable def actualInputImpulse (p q : ℕ) (truth : Vec (p+(q+1))) : ℕ → Vec (p+(q+1)) :=
  inputImpulse (actualPlantMatrix p q truth) (plantInputVector p q truth) (plantDirectVector p q)

noncomputable def actualBurstError (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n j : ℕ) : Vec (p+(q+1)) :=
  (actualPlantMatrix p q truth)^j*ᵥ(closedRegressor p q (closedRun p q truth s₀ r w n) 0)+
    ∑ i∈Finset.range j,(actualPlantMatrix p q truth)^(j-1-i)*ᵥ(w (n+i) • plantNoiseVector p q)

theorem actual_finite_plant_convolution (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n j : ℕ) :
    closedTrajectory p q truth s₀ r w (n+j)=
      (∑ i∈Finset.range (j+1),(closedInput p q (closedRun p q truth s₀ r w (n+i)) (r (n+i))) •
        actualInputImpulse p q truth (j-i))+actualBurstError p q truth s₀ r w n j := by
  have hh := finite_input_response (actualPlantMatrix p q truth) (plantInputVector p q truth) (plantDirectVector p q)
    (fun k => closedRegressor p q (closedRun p q truth s₀ r w (n+k)) 0)
    (fun k => closedInput p q (closedRun p q truth s₀ r w (n+k)) (r (n+k)))
    (fun k => w (n+k) • plantNoiseVector p q)
    (fun k => actual_plant_history_recursion p q truth s₀ r w n k) j
  simpa only [Nat.add_zero,←regressor_history_decomposition] using hh

theorem actual_input_ratio_bound (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n d : ℕ) (κ C : ℝ)
    (hU : closedInput p q (closedRun p q truth s₀ r w n) (r n)≠0)
    (hrows : ∀ j<d,coordinateSquare (closedTrajectory p q truth s₀ r w (n+j))≤
      C*(closedInput p q (closedRun p q truth s₀ r w n) (r n))^2*κ^j) :
    ∀ k<d,(closedInput p q (closedRun p q truth s₀ r w (n+k)) (r (n+k))/
      closedInput p q (closedRun p q truth s₀ r w n) (r n))^2≤C*κ^k := by
  intro k hk
  have hc : (closedInput p q (closedRun p q truth s₀ r w (n+k)) (r (n+k)))^2≤
      coordinateSquare (closedTrajectory p q truth s₀ r w (n+k)) := by
    have hs := Finset.single_le_sum (fun i _ => sq_nonneg (closedTrajectory p q truth s₀ r w (n+k) i))
      (Finset.mem_univ (Fin.natAdd p 0))
    simpa only [closedTrajectory,closedPhi,closedRegressor,Fin.append_right,Fin.cons_zero] using hs
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_ne_zero hU)).2
  nlinarith only [hc,hrows k hk]

theorem actual_triangular_convolution (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n j : ℕ)
    (hU : closedInput p q (closedRun p q truth s₀ r w n) (r n)≠0) :
    (closedInput p q (closedRun p q truth s₀ r w n) (r n)) • actualInputImpulse p q truth j=
      (closedTrajectory p q truth s₀ r w (n+j)-actualBurstError p q truth s₀ r w n j)-
        ∑ i∈Finset.range j,
          (closedInput p q (closedRun p q truth s₀ r w (n+(j-i))) (r (n+(j-i)))/
            closedInput p q (closedRun p q truth s₀ r w n) (r n)) •
          ((closedInput p q (closedRun p q truth s₀ r w n) (r n)) • actualInputImpulse p q truth i) := by
  have hh := actual_finite_plant_convolution p q truth s₀ r w n j
  have he : (∑ i∈Finset.range (j+1),(closedInput p q (closedRun p q truth s₀ r w (n+i)) (r (n+i))) •
      actualInputImpulse p q truth (j-i))=
    (∑ i∈Finset.range j,(closedInput p q (closedRun p q truth s₀ r w (n+(j-i))) (r (n+(j-i)))) •
      actualInputImpulse p q truth i)+
      (closedInput p q (closedRun p q truth s₀ r w n) (r n)) • actualInputImpulse p q truth j := by
    rw [←Finset.sum_range_reflect]
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self,Nat.add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    congr 2
    have hh := Finset.mem_range.mp hi
    omega
  rw [he] at hh
  simp only [smul_smul,div_mul_cancel₀ _ hU]
  rw [hh]
  abel

end Paper002.Moment.BurstWindow
