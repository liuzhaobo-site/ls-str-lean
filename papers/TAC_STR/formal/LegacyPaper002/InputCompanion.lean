import LegacyPaper002.FrozenEstimates
import LegacyPaper002.ClosedLoop

set_option autoImplicit false
open Matrix Polynomial
namespace Paper002.Moment

noncomputable def inputCompanion {q : ℕ} (θ : Vec (q+1)) (x : Vec (q+1)) : Vec (q+1) :=
  Fin.cons (-(θ 0)⁻¹*(Fin.tail θ ⬝ᵥFin.init x)) (Fin.init x)

noncomputable def inputNext {q : ℕ} (θ : Vec (q+1)) (r : ℝ) (x : Vec (q+1)) : Vec (q+1) :=
  Fin.cons ((r-Fin.tail θ ⬝ᵥFin.init x)/θ 0) (Fin.init x)

theorem input_next_difference {q : ℕ} (θ x y : Vec (q+1)) (r : ℝ) :
    inputNext θ r x-inputNext θ r y=inputCompanion θ (x-y) := by
  have he : Fin.init (x-y)=Fin.init x-Fin.init y := rfl
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [inputNext,inputCompanion,Pi.sub_apply,Fin.cons_zero,he,dotProduct_sub]
    ring
  · simp only [inputNext,inputCompanion,Pi.sub_apply,Fin.cons_succ,he]

theorem frozen_regressor_shift {q : ℕ} (B : Polynomial ℝ) (r : ℕ → ℝ) (n : ℕ) :
    Fin.tail (firKnownRegressor B r (q+1) (n+1))=Fin.init (firKnownRegressor B r (q+1) n) := by
  ext i
  simp only [Fin.tail,Fin.init,firKnownRegressor,Fin.val_succ,Fin.coe_castSucc]
  have he : n+1-(i.val+1)=n-i.val := by omega
  simp only [Nat.add_le_add_iff_right,he]

theorem frozen_regressor_constraint {q : ℕ} (θ : Vec (q+1))
    (hθ : θ 0 ≠ 0) (r : ℕ → ℝ) (n : ℕ) :
    firKnownRegressor (Polynomial.ofFn (q+1) θ) r (q+1) n ⬝ᵥθ=r n := by
  have hc : PowerSeries.constantCoeff (Polynomial.ofFn (q+1) θ : PowerSeries ℝ) ≠ 0 := by
    simpa only [Polynomial.constantCoeff_coe,Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.zero_lt_succ q)] using hθ
  have he := congrArg (PowerSeries.coeff n) (inverse_forcing_power_series
    (Polynomial.ofFn (q+1) θ : PowerSeries ℝ) hc r)
  rw [polynomial_signal_coefficient,PowerSeries.coeff_mk] at he
  exact he

theorem frozen_regressor_recursion {q : ℕ} (θ : Vec (q+1))
    (hθ : θ 0 ≠ 0) (r : ℕ → ℝ) (n : ℕ) :
    firKnownRegressor (Polynomial.ofFn (q+1) θ) r (q+1) (n+1)=
      inputNext θ (r (n+1)) (firKnownRegressor (Polynomial.ofFn (q+1) θ) r (q+1) n) := by
  have hc := frozen_regressor_constraint θ hθ r (n+1)
  have hs := frozen_regressor_shift (q := q) (Polynomial.ofFn (q+1) θ) r n
  have hd (x : Vec (q+1)) : x ⬝ᵥθ=x 0*θ 0+Fin.tail θ ⬝ᵥFin.tail x := by
    simp only [dotProduct,Fin.sum_univ_succ,Fin.tail]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hd,hs] at hc
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change _=(r (n+1)-_)/θ 0
    apply (eq_div_iff hθ).mpr
    linarith
  · exact congrFun hs j

noncomputable def firActualParameter (q : ℕ) (s : ClosedState 0 q) : Vec (q+1) :=
  fun i => s.1.1 (Fin.natAdd 0 i)

noncomputable def firActualRegressor (q : ℕ) (s : ClosedState 0 q) (r : ℝ) : Vec (q+1) :=
  fun i => closedPhi 0 q s r (Fin.natAdd 0 i)

theorem actual_fir_regressor_cons (q : ℕ) (s : ClosedState 0 q) (r : ℝ) :
    firActualRegressor q s r=Fin.cons (closedInput 0 q s r) (fun i : Fin q => s.2.2 i) := by
  ext i
  simp only [firActualRegressor,closedPhi,closedRegressor,Fin.append_right]

theorem actual_fir_input (q : ℕ) (s : ClosedState 0 q) (r : ℝ) :
    closedInput 0 q s r=(r-(fun i : Fin q => s.2.2 i) ⬝ᵥFin.tail (firActualParameter q s))/firActualParameter q s 0 := by
  rw [closedInput,closed_regressor_dot]
  simp only [Fin.sum_univ_zero,zero_add,zero_mul,firActualParameter,closedGain,Fin.tail,dotProduct]

theorem actual_fir_regressor_recursion (q : ℕ) (b : Vec (0+(q+1)))
    (s : ClosedState 0 q) (r w rnext : ℝ) :
    firActualRegressor q (closedStep 0 q b s r w) rnext=
      inputNext (firActualParameter q (closedStep 0 q b s r w)) rnext (firActualRegressor q s r) := by
  rw [actual_fir_regressor_cons,actual_fir_input]
  have hh : (fun i : Fin q => (closedStep 0 q b s r w).2.2 i)=Fin.init (firActualRegressor q s r) := by
    rw [actual_fir_regressor_cons]
    ext i
    rcases i with ⟨i,hi⟩
    cases i <;> rfl
  rw [hh,dotProduct_comm]
  rfl

theorem actual_frozen_exchange (q : ℕ) (b : Vec (0+(q+1)))
    (s : ClosedState 0 q) (r : ℕ → ℝ) (w : ℝ) (n : ℕ)
    (hθ : firActualParameter q (closedStep 0 q b s (r n) w) 0 ≠ 0) :
    firActualRegressor q (closedStep 0 q b s (r n) w) (r (n+1))-
        firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q (closedStep 0 q b s (r n) w))) r (q+1) (n+1)=
      inputCompanion (firActualParameter q (closedStep 0 q b s (r n) w))
        ((firActualRegressor q s (r n)-firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q s)) r (q+1) n)+
          (firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q s)) r (q+1) n-
            firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q (closedStep 0 q b s (r n) w))) r (q+1) n)) := by
  rw [actual_fir_regressor_recursion,frozen_regressor_recursion _ hθ]
  rw [input_next_difference]
  congr 1
  abel

end Paper002.Moment
