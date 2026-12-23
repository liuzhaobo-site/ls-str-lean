import Paper.FrozenRegressor
import Paper.HistorySeminorm
import Paper.TrimHistory
import Paper.EuclideanOperator
set_option autoImplicit false
namespace GramCov.FrozenTracking
open Real Matrix Paper002 Paper002.Moment GramCov.GrowthState
open scoped BigOperators

theorem finite_input_forcing_difference (p q : ℕ) (θ : Vec (p+(q+1)))
    (h f : FiniteHistory p q) (r s : ℝ) :
    finiteInput p q θ h r-finiteInput p q θ f s=finiteInput p q θ (h-f) (r-s) := by
  simp only [finiteInput,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  ring

theorem finite_phi_forcing_difference (p q : ℕ) (θ : Vec (p+(q+1)))
    (h f : FiniteHistory p q) (r s : ℝ) :
    finitePhi p q θ h r-finitePhi p q θ f s=finitePhi p q θ (h-f) (r-s) := by
  ext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp [finitePhi]
  · refine Fin.cases ?_ (fun k=>?_) j
    · simpa only [finitePhi,Fin.append_right,Fin.cons_zero,Pi.sub_apply] using
        finite_input_forcing_difference p q θ h f r s
    · simp [finitePhi,Fin.init]

theorem finite_step_forcing_difference (p q : ℕ) (truth θ : Vec (p+(q+1)))
    (h f : FiniteHistory p q) (r s w : ℝ) :
    finiteHistoryStep p q truth θ h r w-finiteHistoryStep p q truth θ f s w=
      finiteHistoryStep p q truth θ (h-f) (r-s) 0 := by
  rw [finite_step_actual,finite_step_actual,finite_step_actual]
  apply Prod.ext
  · ext i
    dsimp only [Prod.fst_sub,Pi.sub_apply,historyNext]
    split_ifs with hi
    · rw [add_zero]
      have hh:=congrArg (fun x : Vec (p+(q+1))=>x ⬝ᵥtruth) (finite_phi_forcing_difference p q θ h f r s)
      dsimp only at hh
      rw [sub_dotProduct] at hh
      linarith
    · rfl
  · ext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa only [Prod.snd_sub,Pi.sub_apply,Fin.cons_zero] using finite_input_forcing_difference p q θ h f r s
    · simp [Fin.init]

theorem finite_true_feedback_input (p q : ℕ) (truth θ : Vec (p+(q+1)))
    (h : FiniteHistory p q) (r : ℝ) (hb : truth (Fin.natAdd p 0)≠0) :
    finiteInput p q truth h (finitePhi p q θ h r ⬝ᵥtruth)=finiteInput p q θ h r := by
  simp only [finiteInput,finitePhi,dotProduct,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Fin.init]
  field_simp [hb]
  ring

theorem finite_true_feedback_phi (p q : ℕ) (truth θ : Vec (p+(q+1)))
    (h : FiniteHistory p q) (r : ℝ) (hb : truth (Fin.natAdd p 0)≠0) :
    finitePhi p q truth h (finitePhi p q θ h r ⬝ᵥtruth)=finitePhi p q θ h r := by
  exact congrArg (fun u : ℝ=>Fin.append h.1 (Fin.cons u (Fin.init h.2)))
    (finite_true_feedback_input p q truth θ h r hb)

theorem finite_true_feedback_step (p q : ℕ) (truth θ : Vec (p+(q+1)))
    (h : FiniteHistory p q) (r w : ℝ) (hb : truth (Fin.natAdd p 0)≠0) :
    finiteHistoryStep p q truth θ h r w=
      finiteHistoryStep p q truth truth h (finitePhi p q θ h r ⬝ᵥtruth) w := by
  rw [finite_step_actual,finite_step_actual,finite_true_feedback_phi p q truth θ h r hb,
    finite_true_feedback_input p q truth θ h r hb]


theorem true_regressor_error_step (p q : ℕ) (truth : Vec (p+(q+1)))
    (hb : truth (Fin.natAdd p 0)≠0) (θ : ℕ → Vec (p+(q+1)))
    (h₀ : FiniteHistory p q) (r w : ℕ → ℝ) (n : ℕ) :
    let h:=historyRun p q truth θ h₀ r w
    let f:=frozenHistory p q truth truth r w
    let ε:=finitePhi p q (θ n) (h n) (r n) ⬝ᵥtruth-r n
    h (n+1)-f (n+1)=finiteHistoryStep p q truth truth (h n-f n) ε 0 := by
  dsimp only
  rw [historyRun,frozen_history_step,finite_true_feedback_step p q truth (θ n) _ (r n) (w n) hb]
  exact finite_step_forcing_difference p q truth truth _ _ _ _ _

theorem true_regressor_error_row (p q : ℕ) (truth : Vec (p+(q+1)))
    (hb : truth (Fin.natAdd p 0)≠0) (θ : ℕ → Vec (p+(q+1)))
    (h₀ : FiniteHistory p q) (r w : ℕ → ℝ) (n : ℕ) :
    let h:=historyRun p q truth θ h₀ r w
    let f:=frozenHistory p q truth truth r w
    let ε:=finitePhi p q (θ n) (h n) (r n) ⬝ᵥtruth-r n
    finitePhi p q (θ n) (h n) (r n)-finitePhi p q truth (f n) (r n)=
      finitePhi p q truth (h n-f n) ε := by
  dsimp only
  calc
    _ = finitePhi p q truth (historyRun p q truth θ h₀ r w n)
        (finitePhi p q (θ n) (historyRun p q truth θ h₀ r w n) (r n) ⬝ᵥtruth)-
        finitePhi p q truth (frozenHistory p q truth truth r w n) (r n) := by
      rw [finite_true_feedback_phi p q truth (θ n) _ (r n) hb]
    _ = _ := finite_phi_forcing_difference p q truth _ _ _ _

/-- The actual regressor error is controlled by the real CE residual and initial history, without a premise about parameter variation. -/
theorem actual_regressor_error_energy (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (hb : truth (Fin.natAdd p 0)≠0) :
    ∃ C : ℝ,0≤C ∧ ∀ (θ : ℕ → Vec (p+(q+1))) (h₀ : FiniteHistory p q)
      (r w : ℕ → ℝ) (T : ℕ),
      let h:=historyRun p q truth θ h₀ r w
      let f:=frozenHistory p q truth truth r w
      let ε:=fun n=>finitePhi p q (θ n) (h n) (r n) ⬝ᵥtruth-r n
      (∑ n∈Finset.range T,coordinateSquare
        (finitePhi p q (θ n) (h n) (r n)-finitePhi p q truth (f n) (r n)))≤
        C*(‖WithLp.toLp 2 (historyVector p q h₀)‖^2+∑ n∈Finset.range T,(ε n)^2) := by
  obtain ⟨M,δ,C₀,κ,hM,hδ,hC₀,hκ,hκ1,hstep⟩:=GramCov.LocalEnergy.actual_common_stable_energy p q truth hB
  have hM0 : 0≤M:=by linarith
  let S:=historySeminorm p q truth hB M hM0
  obtain ⟨Cs,hCs,hS⟩:=finite_history_seminorm_bound p q S
  let B : ℝ:=((2:ℝ)^p)^2
  let K : ℝ:=2*B/(1-κ)
  let C : ℝ:=K*(Cs^2+C₀)
  have hB0 : 0≤B:=sq_nonneg _
  have hK : 0≤K:=div_nonneg (mul_nonneg (by norm_num) hB0) (by linarith)
  have hC : 0≤C:=mul_nonneg hK (by positivity)
  refine ⟨C,hC,?_⟩
  intro θ h₀ r w T
  dsimp only
  let h:=historyRun p q truth θ h₀ r w
  let f:=frozenHistory p q truth truth r w
  let ε:=fun n=>finitePhi p q (θ n) (h n) (r n) ⬝ᵥtruth-r n
  let d:=fun n=>h n-f n
  let φ:=fun n=>finitePhi p q (θ n) (h n) (r n)-finitePhi p q truth (f n) (r n)
  let E:=fun n=>(S (d n))^2
  have hE (n : ℕ) : 0≤E n:=sq_nonneg _
  have hinc (n : ℕ) : E (n+1)≤κ*E n+C₀*(ε n)^2 := by
    have hh:=hstep (stateWithHistory p q truth (d n)) (ε n) 0 hb (by simpa only [stateWithHistory,sub_self,WithLp.toLp_zero,norm_zero] using hδ.le)
    rw [←history_seminorm_energy p q truth truth hB M hM0,
      ←history_step_energy p q truth truth hB M hM0] at hh
    rw [←true_regressor_error_step p q truth hb θ h₀ r w n] at hh
    simpa only [zero_pow (by norm_num : (2:ℕ)≠0),add_zero] using hh
  have hreg (n : ℕ) : coordinateSquare (φ n)≤B*(E n+E (n+1)) := by
    have hh:=finite_phi_energy_bound p q truth truth hB M hM hM0 (d n) (ε n) 0
    rw [←true_regressor_error_step p q truth hb θ h₀ r w n] at hh
    change coordinateSquare
      (finitePhi p q (θ n) (historyRun p q truth θ h₀ r w n) (r n)-
        finitePhi p q truth (frozenHistory p q truth truth r w n) (r n))≤B*(E n+E (n+1))
    rw [true_regressor_error_row p q truth hb θ h₀ r w n]
    exact hh
  have he:=GramCov.LocalEnergy.finite_regressor_energy φ E (fun n=>(ε n)^2) κ C₀ B hκ.le hκ1 hB0 hE T
    (fun n _=>hinc n) (fun n _=>hreg n)
  have hi : E 0≤Cs^2*‖WithLp.toLp 2 (historyVector p q h₀)‖^2 := by
    have hh:=pow_le_pow_left₀ (apply_nonneg S h₀) (hS h₀) 2
    simpa only [E,d,h,f,historyRun,frozenHistory,sub_zero,mul_pow] using hh
  have hs : 0≤∑ n∈Finset.range T,(ε n)^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have h1:=mul_le_mul_of_nonneg_left hi hK
  have h2:=mul_nonneg (sq_nonneg Cs) hs
  have h3:=mul_nonneg hC₀.le (sq_nonneg ‖WithLp.toLp 2 (historyVector p q h₀)‖)
  change 1+(∑ n∈Finset.range T,coordinateSquare (φ n))≤1+K*(E 0+C₀*(∑ n∈Finset.range T,(ε n)^2)) at he
  change (∑ n∈Finset.range T,coordinateSquare (φ n))≤C*(‖WithLp.toLp 2 (historyVector p q h₀)‖^2+∑ n∈Finset.range T,(ε n)^2)
  dsimp only [C]
  nlinarith only [he,h1,mul_nonneg hK (add_nonneg h2 h3)]


/-- The unused last companion coordinate is removed, so the initial norm is exactly the original physical history norm. -/
theorem actual_regressor_error_energy_trimmed (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (hb : truth (Fin.natAdd p 0)≠0) :
    ∃ C : ℝ,0≤C ∧ ∀ (θ : ℕ → Vec (p+(q+1))) (h₀ : FiniteHistory p q)
      (r w : ℕ → ℝ) (T : ℕ),
      let h:=historyRun p q truth θ h₀ r w
      let f:=frozenHistory p q truth truth r w
      let ε:=fun n=>finitePhi p q (θ n) (h n) (r n) ⬝ᵥtruth-r n
      (∑ n∈Finset.range T,coordinateSquare
        (finitePhi p q (θ n) (h n) (r n)-finitePhi p q truth (f n) (r n)))≤
        C*(‖WithLp.toLp 2 (Fin.append h₀.1 (Fin.init h₀.2))‖^2+∑ n∈Finset.range T,(ε n)^2) := by
  obtain ⟨C,hC,hbound⟩:=actual_regressor_error_energy p q truth hB hb
  refine ⟨C,hC,?_⟩
  intro θ h₀ r w T
  have hh:=hbound θ (trimHistory p q h₀) r w T
  dsimp only at hh ⊢
  simp_rw [history_run_regressor_trim] at hh
  rw [trimmed_history_energy] at hh
  exact hh

theorem source_closed_regressor_error_energy (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (hb : truth (Fin.natAdd p 0)≠0) :
    ∃ C : ℝ,0≤C ∧ ∀ (s₀ : Paper002.ClosedState p q) (r w : ℕ → ℝ) (T : ℕ),
      (∑ n∈Finset.range T,coordinateSquare
        (Paper002.closedTrajectory p q truth s₀ r w n-
          Paper002.closedPhi p q (fixedStateRun p q truth truth r w n) (r n)))≤
        C*(‖WithLp.toLp 2 (Fin.append (fun i : Fin p=>s₀.2.1 i)
          (fun j : Fin q=>s₀.2.2 j))‖^2+
          ∑ n∈Finset.range T,(Paper002.closedResidual p q truth s₀ r w n)^2) := by
  obtain ⟨C,hC,hbound⟩:=actual_regressor_error_energy_trimmed p q truth hB hb
  refine ⟨C,hC,?_⟩
  intro s₀ r w T
  have hh:=hbound (fun n=>(Paper002.closedRun p q truth s₀ r w n).1.1) (closedHistory p q s₀) r w T
  dsimp only at hh
  have hphi (n : ℕ) : finitePhi p q (Paper002.closedRun p q truth s₀ r w n).1.1
      (historyRun p q truth (fun j=>(Paper002.closedRun p q truth s₀ r w j).1.1) (closedHistory p q s₀) r w n) (r n)=
        Paper002.closedTrajectory p q truth s₀ r w n := by
    rw [←actual_closed_history_run,←closed_history_phi]
    rfl
  have hfixed (n : ℕ) : finitePhi p q truth (frozenHistory p q truth truth r w n) (r n)=
      Paper002.closedPhi p q (fixedStateRun p q truth truth r w n) (r n) := by
    rw [closed_history_phi,fixed_state_estimate,fixed_state_frozen_history]
  simp_rw [hphi,hfixed] at hh
  exact hh


theorem source_closed_projected_error_energy (p q d : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (hb : truth (Fin.natAdd p 0)≠0) (Γ : Matrix (Fin (p+(q+1))) (Fin d) ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀ (s₀ : Paper002.ClosedState p q) (r w : ℕ → ℝ) (T : ℕ),
      let drow:=fun n=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth s₀ r w n-
        Paper002.closedPhi p q (fixedStateRun p q truth truth r 0 n) (r n)-
        Paper002.closedPhi p q (fixedStateRun p q truth truth 0 w n) 0)
      (∑ n∈Finset.range T,coordinateSquare (drow n))≤
        C*(‖WithLp.toLp 2 (Fin.append (fun i : Fin p=>s₀.2.1 i)
          (fun j : Fin q=>s₀.2.2 j))‖^2+
          ∑ n∈Finset.range T,(Paper002.closedResidual p q truth s₀ r w n)^2) := by
  obtain ⟨C₀,hC₀,hbound⟩:=source_closed_regressor_error_energy p q truth hB hb
  let K:=‖GramCov.euclideanOperator Γᵀ‖^2
  refine ⟨K*C₀,mul_nonneg (sq_nonneg _) hC₀,?_⟩
  intro s₀ r w T
  dsimp only
  let v:=fun n=>Paper002.closedTrajectory p q truth s₀ r w n-
    Paper002.closedPhi p q (fixedStateRun p q truth truth r w n) (r n)
  have hv (n : ℕ) : Paper002.closedTrajectory p q truth s₀ r w n-
      Paper002.closedPhi p q (fixedStateRun p q truth truth r 0 n) (r n)-
      Paper002.closedPhi p q (fixedStateRun p q truth truth 0 w n) 0=v n := by
    dsimp only [v]
    rw [frozen_regressor_additive_split p q truth truth r w hb]
    abel
  simp_rw [hv]
  have hp (n : ℕ) : coordinateSquare (Γᵀ*ᵥv n)≤K*coordinateSquare (v n) := by
    have hn:=(GramCov.euclideanOperator Γᵀ).le_opNorm (WithLp.toLp 2 (v n))
    rw [GramCov.euclidean_operator_apply] at hn
    simpa only [K,coordinate_square_euclidean,mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hs : (∑ n∈Finset.range T,coordinateSquare (Γᵀ*ᵥv n))≤K*∑ n∈Finset.range T,coordinateSquare (v n) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun n _=>hp n)
  exact hs.trans ((mul_le_mul_of_nonneg_left (hbound s₀ r w T) (sq_nonneg _)).trans_eq (by ring))

end GramCov.FrozenTracking
