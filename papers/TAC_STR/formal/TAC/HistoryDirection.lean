import Paper.BurstSignalInformation
import Paper.B2Annihilator
namespace TAC
open Polynomial GramCov.SourceWeak
-- main.tex 216–222. Y n denotes y_{n+1}. No negative-time plant equation is used.
theorem history_direction (A B Da Db Va Vb : ℝ[X]) (Y U W : Signal)
    (hp : ∀ n : ℕ, polynomialFilter A Y (n:ℤ) = polynomialFilter B U (n:ℤ) + W (n:ℤ))
    (n : ℕ) (hn : (Da*Vb-Db*Va).natDegree ≤ n) :
    polynomialFilter (A*Db-B*Da) (polynomialFilter Vb U-polynomialFilter Va Y) (n:ℤ) -
    polynomialFilter (A*Vb-B*Va) (polynomialFilter Db U-polynomialFilter Da Y) (n:ℤ) =
    polynomialFilter (Da*Vb-Db*Va) W (n:ℤ) := by
  letI := signalPolynomialModule
  have h : (A*Db-B*Da) • (Vb • U-Va • Y) - (A*Vb-B*Va) • (Db • U-Da • Y) =
      (Da*Vb-Db*Va) • (A • Y-B • U) := by
    simp only [smul_sub,smul_smul]
    rw [show (A*Db-B*Da)*Vb = (A*Vb-B*Va)*Db - (Da*Vb-Db*Va)*B by ring,
      show (A*Db-B*Da)*Va = (A*Vb-B*Va)*Da - (Da*Vb-Db*Va)*A by ring,sub_smul,sub_smul]
    abel
  have hzero := past_supported_filter_zero _ _ (original_plant_residual_past A B Y U W hp) n hn
  unfold originalPlantResidual at hzero
  rw [map_sub,Pi.sub_apply,sub_eq_zero] at hzero
  rw [← hzero]
  exact congrFun h (n:ℤ)
open Paper002 Paper002.Moment.BurstWindow Matrix
-- main.tex 210–222. The Lean input order is q+1.
theorem lag_degrees (p q : ℕ) (v : Vec (p+(q+1))) :
    (-impulseOutputPolynomial p q v).natDegree ≤ p ∧
    (impulseInputPolynomial p q v).natDegree ≤ q := by
  rw [natDegree_neg,output_polynomial_ofFn,input_polynomial_ofFn]
  constructor
  · by_cases h : p = 0
    · subst p
      simp [ofFn_eq_sum_monomial]
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_X]
      have hx := ofFn_natDegree_lt (by omega : 1 ≤ p) (fun i => v (Fin.castAdd (q+1) i))
      omega
  · exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega : 1 ≤ q+1) _)

noncomputable def extendZero (x : ℕ → ℝ) : Signal := fun i => if i < 0 then 0 else x i.toNat

theorem filter_agree (P : ℝ[X]) (x y : Signal) (he : ∀ j : ℕ, x j = y j)
    (n : ℕ) (hn : P.natDegree ≤ n) : polynomialFilter P x n = polynomialFilter P y n := by
  have hz := past_supported_filter_zero P (x-y) (fun j => sub_eq_zero.mpr (he j)) n hn
  rw [map_sub,Pi.sub_apply] at hz
  exact sub_eq_zero.mp hz

-- main.tex 216–222. Both directional signals come from closedTrajectory.
theorem trajectory_direction (p q : ℕ) (truth a v : Vec (p+(q+1))) (s : ClosedState p q)
    (r w : ℕ → ℝ) (n : ℕ) (hn : p+q ≤ n) :
    let A := 1-impulseOutputPolynomial p q truth
    let B := impulseInputPolynomial p q truth
    let D := fun x => -impulseOutputPolynomial p q x
    let J := impulseInputPolynomial p q
    let T := fun x => A*J x-B*D x
    let f := fun x => extendZero (fun i => closedTrajectory p q truth s r w i ⬝ᵥ x)
    polynomialFilter (T a) (f v) n - polynomialFilter (T v) (f a) n =
      polynomialFilter (D a*J v-J a*D v) (extendZero w) n := by
  intro A B D J T f
  let Y := observedOutputSignal p q truth s r w
  let U := observedInputSignal p q truth s r w
  have hd (x y) : (D x*J y).natDegree ≤ n :=
    natDegree_mul_le.trans ((Nat.add_le_add (lag_degrees p q x).1 (lag_degrees p q y).2).trans hn)
  have ht (x) : (T x).natDegree ≤ n := by
    have hA : A.natDegree ≤ p := by
      have h := (lag_degrees p q truth).1
      rw [natDegree_neg] at h
      exact (natDegree_sub_le _ _).trans (max_le (by simp) h)
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add hA (lag_degrees p q x).2).trans hn))
      (by rw [mul_comm]; exact hd x truth))
  have hf (x) (j : ℕ) : f x j = (polynomialFilter (J x) U - polynomialFilter (D x) Y) j := by
    have h := plant_regressor_filter_pairing p q x Y U j
    rw [show physicalSignalRegressor p q Y U = _ from actual_observed_signal_regressor p q truth s r w] at h
    simp [f,extendZero,h,D,J,sub_eq_add_neg,add_comm]
  rw [filter_agree _ _ _ (hf v) n (ht a), filter_agree _ _ _ (hf a) n (ht v)]
  apply history_direction A B _ _ _ _ Y U _ _ n
  · exact (natDegree_sub_le _ _).trans (max_le (hd a v) (by rw [mul_comm]; exact hd v a))
  · intro j
    simpa [A,B,Y,U,extendZero,not_lt.mpr (Int.natCast_nonneg j)] using actual_observed_plant_equation p q truth s r w j
end TAC
