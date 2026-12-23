import Paper.GrowthState
set_option autoImplicit false
namespace GramCov.GrowthState
open Real Matrix Paper002 Paper002.Moment
open scoped BigOperators

theorem input_history_square_le_energy (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (M : ℝ) (hM : 0≤M) (s : ClosedState p q) :
    (s.2.2 0)^2≤trueplantStateEnergy p q truth hB M s := by
  have hx : |s.2.2 0|≤companionNorm (trueInputCoefficients p q truth) hB (fun i : Fin (q+1) => s.2.2 i) := by
    apply le_trans _ (companion_norm_lower _ hB _)
    exact Finset.single_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin (q+1)))) => abs_nonneg (s.2.2 i)) (Finset.mem_univ 0)
  have hy := mul_nonneg hM (weighted_history_nonnegative (fun i : Fin p => s.2.1 i))
  have hb : |s.2.2 0|≤plantStateSize (trueInputCoefficients p q truth) hB M
      (fun i : Fin p => s.2.1 i) (fun i : Fin (q+1) => s.2.2 i) := by
    dsimp only [plantStateSize]
    linarith
  have hs := mul_self_le_mul_self (abs_nonneg (s.2.2 0)) hb
  simpa only [← pow_two,sq_abs,trueplantStateEnergy] using hs

theorem current_input_square_le_next_energy (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (M : ℝ) (hM : 0≤M) (s : ClosedState p q) (r w : ℝ) :
    (closedInput p q s r)^2≤trueplantStateEnergy p q truth hB M (closedStep p q truth s r w) := by
  exact input_history_square_le_energy p q truth hB M hM (closedStep p q truth s r w)

theorem regressor_physical_input_square (p q : ℕ) (s : ClosedState p q) (r : ℝ) :
    coordinateSquare (closedPhi p q s r)=coordinateSquare (physicalHistory p q s)+(closedInput p q s r)^2 := by
  simp only [coordinateSquare,closedPhi,closedRegressor,physicalHistory,Fin.sum_univ_add,
    Fin.append_left,Fin.append_right,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring

theorem actual_regressor_two_energy_bound (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (M : ℝ) (hM : 1≤M) (s : ClosedState p q) (r w : ℝ) :
    coordinateSquare (closedPhi p q s r)≤((2:ℝ)^p)^2*
      (trueplantStateEnergy p q truth hB M s+trueplantStateEnergy p q truth hB M (closedStep p q truth s r w)) := by
  have hphys : coordinateSquare (physicalHistory p q s)≤((2:ℝ)^p)^2*trueplantStateEnergy p q truth hB M s := by
    rw [coordinate_square_euclidean]
    exact physical_history_state_bound (p := p) (q := q) (trueInputCoefficients p q truth) hB M hM
      (fun i : Fin p => s.2.1 i) (fun i : Fin (q+1) => s.2.2 i)
  have hin := current_input_square_le_next_energy p q truth hB M (zero_le_one.trans hM) s r w
  have hnext := trueplant_energy_nonnegative p q truth hB M (closedStep p q truth s r w)
  have hpow : (1:ℝ)≤((2:ℝ)^p)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hscale := mul_le_mul_of_nonneg_right hpow hnext
  rw [regressor_physical_input_square]
  nlinarith

theorem closed_regressor_two_energy_bound (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (M : ℝ) (hM : 1≤M) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ) :
    coordinateSquare (closedTrajectory p q truth s₀ r w n)≤((2:ℝ)^p)^2*
      (trueplantStateEnergy p q truth hB M (closedRun p q truth s₀ r w n)+
        trueplantStateEnergy p q truth hB M (closedRun p q truth s₀ r w (n+1))) := by
  exact actual_regressor_two_energy_bound p q truth hB M hM _ (r n) (w n)

theorem energy_prefix_telescope (E f : ℕ → ℝ) (ρ C : ℝ)
    (hstep : ∀ n,E (n+1)≤ρ*E n+C*f n) (n : ℕ) :
    E n+(1-ρ)*(∑ j ∈ Finset.range n,E j)≤E 0+C*∑ j ∈ Finset.range n,f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    nlinarith [hstep n]

theorem shifted_energy_sum (E : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n,E (j+1))=(∑ j ∈ Finset.range n,E j)+E n-E 0 := by
  have h := Finset.sum_range_succ' E n
  rw [Finset.sum_range_succ] at h
  linarith

theorem regressor_prefix_from_stable_energy {d : ℕ} (φ : ℕ → Vec d) (E f : ℕ → ℝ)
    (ρ C B : ℝ) (hρ : 0≤ρ) (hρ1 : ρ<1) (hB : 0≤B) (hE : ∀ n,0≤E n)
    (hstep : ∀ n,E (n+1)≤ρ*E n+C*f n)
    (hreg : ∀ n,coordinateSquare (φ n)≤B*(E n+E (n+1))) (n : ℕ) :
    regressorEnergy φ n≤1+(2*B/(1-ρ))*(E 0+C*∑ j ∈ Finset.range n,f j) := by
  have hg : 0<1-ρ := by linarith
  have ht := energy_prefix_telescope E f ρ C hstep n
  have hs := shifted_energy_sum E n
  have hraw : (1-ρ)*((∑ j ∈ Finset.range n,E j)+(∑ j ∈ Finset.range n,E (j+1)))≤
      2*(E 0+C*∑ j ∈ Finset.range n,f j) := by
    nlinarith [mul_nonneg (show 0≤1+ρ by linarith) (hE n),mul_nonneg hg.le (hE 0)]
  have hbound : (∑ j ∈ Finset.range n,E j)+(∑ j ∈ Finset.range n,E (j+1))≤
      (2/(1-ρ))*(E 0+C*∑ j ∈ Finset.range n,f j) := by
    rw [show (2/(1-ρ))*(E 0+C*∑ j ∈ Finset.range n,f j)=
      (2*(E 0+C*∑ j ∈ Finset.range n,f j))/(1-ρ) by ring]
    apply (le_div_iff₀ hg).mpr
    nlinarith only [hraw]
  have hr := Finset.sum_le_sum (fun j (_ : j∈Finset.range n) => hreg j)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at hr
  have hmul := mul_le_mul_of_nonneg_left hbound hB
  dsimp only [regressorEnergy]
  calc
    _ ≤ 1+B*((2/(1-ρ))*(E 0+C*∑ j ∈ Finset.range n,f j)) := add_le_add_left (hr.trans hmul) 1
    _ = _ := by ring

end GramCov.GrowthState
namespace GramCov.GrowthState
open Real Matrix Paper002 Paper002.Moment
open scoped BigOperators

theorem closed_regressor_energy_control (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (Y : ℝ) (hr : ∀ n,|r n|≤Y) :
    ∃ K : ℝ,0<K ∧ ∀ n,regressorEnergy (closedTrajectory p q truth s₀ r w) n≤
      K*(1+(n:ℝ)+(∑ j ∈ Finset.range n,(closedResidual p q truth s₀ r w j)^2)+
        ∑ j ∈ Finset.range n,(w j)^2) := by
  obtain ⟨M,C,ρ,hM,hC,hρ,hρ1,hmodel⟩ := trueplant_closed_run_energy p q truth hB
  obtain ⟨hE,hHE,hstep⟩ := hmodel s₀ r w
  let E : ℕ → ℝ := fun n => trueplantStateEnergy p q truth hB M (closedRun p q truth s₀ r w n)
  let φ := closedTrajectory p q truth s₀ r w
  let f : ℕ → ℝ := fun j => (closedResidual p q truth s₀ r w j)^2+(r j)^2+(w j)^2
  let B : ℝ := ((2:ℝ)^p)^2
  let D : ℝ := 2*B/(1-ρ)
  let A : ℝ := 1+D*E 0
  let G : ℝ := D*C
  let K : ℝ := A+G+G*Y^2+1
  have hB0 : 0<B := by dsimp only [B];positivity
  have hg : 0<1-ρ := by linarith
  have hD : 0<D := div_pos (mul_pos (by norm_num) hB0) hg
  have hE0 : 0≤E 0 := hE 0
  have hA : 0<A := by dsimp only [A];positivity
  have hG : 0<G := mul_pos hD hC
  have hK : 0<K := by dsimp only [K];positivity
  have hKA : A≤K := by dsimp only [K];nlinarith [mul_nonneg hG.le (sq_nonneg Y)]
  have hKG : G≤K := by dsimp only [K];nlinarith [mul_nonneg hG.le (sq_nonneg Y)]
  have hKGY : G*Y^2≤K := by dsimp only [K];linarith
  refine ⟨K,hK,?_⟩
  intro n
  have hreg (j : ℕ) : coordinateSquare (φ j)≤B*(E j+E (j+1)) :=
    closed_regressor_two_energy_bound p q truth hB M hM s₀ r w j
  have hrate := regressor_prefix_from_stable_energy φ E f ρ C B hρ.le hρ1 hB0.le hE hstep hreg n
  change regressorEnergy φ n≤1+D*(E 0+C*∑ j ∈ Finset.range n,f j) at hrate
  have hRef : (∑ j ∈ Finset.range n,(r j)^2)≤Y^2*(n:ℝ) := by
    calc
      _ ≤ ∑ j ∈ Finset.range n,Y^2 := by
        apply Finset.sum_le_sum
        intro j hj
        have h := mul_self_le_mul_self (abs_nonneg (r j)) (hr j)
        simpa only [← pow_two,sq_abs] using h
      _ = _ := by simp [mul_comm]
  have hRefScaled := mul_le_mul_of_nonneg_left hRef hG.le
  have hraw : regressorEnergy φ n≤A+G*(∑ j ∈ Finset.range n,(closedResidual p q truth s₀ r w j)^2)+
      G*Y^2*(n:ℝ)+G*(∑ j ∈ Finset.range n,(w j)^2) := by
    simp only [f,Finset.sum_add_distrib] at hrate
    dsimp only [A,G] at hRefScaled ⊢
    nlinarith only [hrate,hRefScaled]
  have hR := mul_le_mul_of_nonneg_right hKG
    (Finset.sum_nonneg (fun j (_ : j∈Finset.range n) => sq_nonneg (closedResidual p q truth s₀ r w j)))
  have hW := mul_le_mul_of_nonneg_right hKG
    (Finset.sum_nonneg (fun j (_ : j∈Finset.range n) => sq_nonneg (w j)))
  have hN := mul_le_mul_of_nonneg_right hKGY (Nat.cast_nonneg (α := ℝ) n)
  nlinarith only [hraw,hKA,hR,hW,hN]

end GramCov.GrowthState
