import Paper.HistorySeminorm
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Real Matrix Paper002 Paper002.Moment GramCov.GrowthState
open scoped BigOperators
namespace GramCov.FrozenTracking

-- latex/main.tex:1009-1016, (C.4). Both parts use the very same realized coefficient trajectory.
theorem history_run_homogeneous_difference (p q : ℕ) (truth : Vec (p+(q+1)))
    (θ : ℕ → Vec (p+(q+1))) (h₀ : FiniteHistory p q) (r w : ℕ → ℝ) (n : ℕ) :
    historyRun p q truth θ h₀ r w n-historyRun p q truth θ 0 r w n=
      historyRun p q truth θ h₀ 0 0 n := by
  induction n with
  | zero => simp only [historyRun,sub_zero]
  | succ n ih =>
    rw [historyRun,historyRun,finite_step_difference,ih]
    rfl

theorem regressor_run_homogeneous_decomposition (p q : ℕ) (truth : Vec (p+(q+1)))
    (θ : ℕ → Vec (p+(q+1))) (h₀ : FiniteHistory p q) (r w : ℕ → ℝ) (n : ℕ) :
    finitePhi p q (θ n) (historyRun p q truth θ h₀ r w n) (r n)=
      finitePhi p q (θ n) (historyRun p q truth θ h₀ 0 0 n) 0+
      finitePhi p q (θ n) (historyRun p q truth θ 0 r w n) (r n) := by
  have hh:=finite_phi_difference p q (θ n)
    (historyRun p q truth θ h₀ r w n) (historyRun p q truth θ 0 r w n) (r n)
  rw [history_run_homogeneous_difference] at hh
  exact sub_eq_iff_eq_add.mp hh

-- The initial history is arbitrary finite data; no expectation or moment is imposed on it.
theorem actual_varying_history_regressor_energy (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ (θ : ℕ → Vec (p+(q+1))) (h₀ : FiniteHistory p q)
      (r w : ℕ → ℝ) (T : ℕ),
      (∀ j<T,θ j (Fin.natAdd p 0)≠0) →
      (∀ j<T,‖WithLp.toLp 2 (θ j-truth)‖≤δ) →
      (∑ j∈Finset.range T,coordinateSquare (finitePhi p q (θ j)
        (historyRun p q truth θ h₀ r w j) (r j)))≤
        C*(‖WithLp.toLp 2 (historyVector p q h₀)‖^2+
          ∑ j∈Finset.range T,((r j)^2+(w j)^2)) := by
  obtain ⟨M,δ,C₀,κ,hM,hδ,hC₀,hκ,hκ1,hstep⟩:=
    GramCov.LocalEnergy.actual_common_stable_energy p q truth hB
  have hM0 : 0≤M := le_trans (by norm_num) hM
  let Sh:=historySeminorm p q truth hB M hM0
  obtain ⟨Cₕ,hCₕ,hsize⟩:=finite_history_seminorm_bound p q Sh
  let B:=((2:ℝ)^p)^2
  let D:=2*B/(1-κ)
  let C:=1+D*(Cₕ^2+C₀)
  have hB0 : 0<B := by dsimp [B];positivity
  have hg : 0<1-κ := sub_pos.mpr hκ1
  have hD : 0<D := by dsimp [D];positivity
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨δ,C,hδ,hC,?_⟩
  intro θ h₀ r w T hgain hclose
  let h:=historyRun p q truth θ h₀ r w
  let E : ℕ → ℝ := fun j=>(Sh (h j))^2
  let f : ℕ → ℝ := fun j=>(r j)^2+(w j)^2
  let φ : ℕ → Vec (p+(q+1)):=fun j=>finitePhi p q (θ j) (h j) (r j)
  have hE (j : ℕ) : 0≤E j := sq_nonneg _
  have hfinite:=GramCov.LocalEnergy.finite_regressor_energy φ E f κ C₀ B
    hκ.le hκ1 hB0.le hE T (fun j hj=>by
      have hs:=hstep (stateWithHistory p q (θ j) (h j)) (r j) (w j)
        (hgain j hj) (hclose j hj)
      rw [←history_seminorm_energy p q truth (θ j) hB M hM0 (h j),
        ←history_step_energy p q truth (θ j) hB M hM0 (h j) (r j) (w j)] at hs
      exact hs)
    (fun j hj=>finite_phi_energy_bound p q truth (θ j) hB M hM hM0 (h j) (r j) (w j))
  have hstart : E 0≤Cₕ^2*‖WithLp.toLp 2 (historyVector p q h₀)‖^2 := by
    have hs:=pow_le_pow_left₀ (apply_nonneg Sh h₀) (hsize h₀) 2
    simpa only [E,h,historyRun,mul_pow] using hs
  have hforce : 0≤∑ j∈Finset.range T,f j := Finset.sum_nonneg (fun j _=>
    add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsize0 : 0≤‖WithLp.toLp 2 (historyVector p q h₀)‖^2 := sq_nonneg _
  have hDstart:=mul_le_mul_of_nonneg_left hstart hD.le
  have hDCₕ : D*Cₕ^2≤C := by dsimp [C];nlinarith [mul_nonneg hD.le hC₀.le]
  have hDC₀ : D*C₀≤C := by dsimp [C];nlinarith [mul_nonneg hD.le (sq_nonneg Cₕ)]
  have hb₀:=mul_le_mul_of_nonneg_right hDCₕ hsize0
  have hbw:=mul_le_mul_of_nonneg_right hDC₀ hforce
  change 1+(∑ j∈Finset.range T,coordinateSquare (φ j))≤1+D*(E 0+C₀*∑ j∈Finset.range T,f j) at hfinite
  change (∑ j∈Finset.range T,coordinateSquare (φ j))≤
    C*(‖WithLp.toLp 2 (historyVector p q h₀)‖^2+∑ j∈Finset.range T,f j)
  nlinarith only [hfinite,hDstart,hb₀,hbw]

theorem actual_varying_homogeneous_and_forced_energy (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ (θ : ℕ → Vec (p+(q+1))) (h₀ : FiniteHistory p q)
      (r w : ℕ → ℝ) (T : ℕ),
      (∀ j<T,θ j (Fin.natAdd p 0)≠0) →
      (∀ j<T,‖WithLp.toLp 2 (θ j-truth)‖≤δ) →
      (∑ j∈Finset.range T,coordinateSquare (finitePhi p q (θ j)
        (historyRun p q truth θ h₀ 0 0 j) 0))≤C*‖WithLp.toLp 2 (historyVector p q h₀)‖^2 ∧
      (∑ j∈Finset.range T,coordinateSquare (finitePhi p q (θ j)
        (historyRun p q truth θ 0 r w j) (r j)))≤
        C*∑ j∈Finset.range T,((r j)^2+(w j)^2) := by
  obtain ⟨δ,C,hδ,hC,he⟩:=actual_varying_history_regressor_energy p q truth hB
  refine ⟨δ,C,hδ,hC,?_⟩
  intro θ h₀ r w T hgain hclose
  constructor
  · simpa only [Pi.zero_apply,zero_pow (by norm_num : 2≠0),zero_add,
      Finset.sum_const_zero,add_zero] using he θ h₀ 0 0 T hgain hclose
  · have hz : historyVector p q (0:FiniteHistory p q)=0 := by
      ext i
      refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;> simp [historyVector]
    simpa only [hz,WithLp.toLp_zero,norm_zero,zero_pow (by norm_num : 2≠0),zero_add]
      using he θ 0 r w T hgain hclose

end GramCov.FrozenTracking
