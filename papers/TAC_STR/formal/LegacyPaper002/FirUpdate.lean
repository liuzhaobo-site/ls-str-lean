import LegacyPaper002.InputCompanion

set_option autoImplicit false
open Matrix Polynomial
namespace Paper002.Moment

theorem information_next_gain {d : ℕ} (S : Mat d) (φ : Vec d) (hS : S.PosDef) :
    (informationNext S φ)⁻¹*ᵥφ=(1+leverage S φ)⁻¹ • (S⁻¹*ᵥφ) := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr (information_positive S φ hS).isUnit
  rw [inverse_action _ _ (information_positive S φ hS)]
  simp only [informationNext,Matrix.add_mulVec,Matrix.mulVec_smul,inverse_action S φ hS,outer_action]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,leverage]
  have hd := (denominator_positive S φ hS).ne'
  dsimp only [leverage] at hd
  field_simp

theorem actual_ls_increment {d : ℕ} (S : Mat d) (θ b φ : Vec d) (r w : ℝ)
    (hS : S.PosDef) (hCE : φ ⬝ᵥθ=r) :
    update S θ φ (φ ⬝ᵥb+w)-θ=(w+(φ ⬝ᵥb-r)) • ((informationNext S φ)⁻¹*ᵥφ) := by
  rw [information_next_gain S φ hS]
  unfold update
  rw [hCE]
  ext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem actual_closed_increment (p q : ℕ) (b : Vec (p+(q+1))) (s : ClosedState p q)
    (r w : ℝ) (hS : s.1.2.PosDef) (hgain : closedGain p q s ≠ 0) :
    (closedStep p q b s r w).1.1-s.1.1=
      (w+(closedPhi p q s r ⬝ᵥb-r)) • ((closedStep p q b s r w).1.2⁻¹*ᵥclosedPhi p q s r) := by
  exact actual_ls_increment s.1.2 s.1.1 b (closedPhi p q s r) r w hS (closed_ce p q s r hgain)

theorem initial_frozen_difference (q : ℕ) (s : ClosedState 0 q) (r : ℕ → ℝ)
    (hθ : firActualParameter q s 0 ≠ 0) :
    firActualRegressor q s (r 0)-
      firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q s)) r (q+1) 0=
      inputCompanion (firActualParameter q s) (Fin.snoc (fun i : Fin q => s.2.2 i) 0) := by
  have hc := frozen_regressor_constraint (firActualParameter q s) hθ r 0
  have hz : Fin.tail (firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q s)) r (q+1) 0)=0 := by
    ext i
    simp [Fin.tail,firKnownRegressor]
  have hfirst : firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q s)) r (q+1) 0 0=
      r 0/firActualParameter q s 0 := by
    have hd : firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q s)) r (q+1) 0 ⬝ᵥfirActualParameter q s=
        firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q s)) r (q+1) 0 0*firActualParameter q s 0+
          Fin.tail (firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q s)) r (q+1) 0) ⬝ᵥFin.tail (firActualParameter q s) := by
      exact Fin.sum_univ_succ _
    rw [hd,hz,zero_dotProduct,add_zero] at hc
    exact (eq_div_iff hθ).mpr hc
  rw [actual_fir_regressor_cons]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Pi.sub_apply,Fin.cons_zero,hfirst,inputCompanion,Fin.cons_zero,Fin.init_snoc]
    rw [actual_fir_input,dotProduct_comm]
    ring
  · have he := congrFun hz j
    change s.2.2 j-_=_
    rw [show firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q s)) r (q+1) 0 j.succ=0 from he]
    simp only [sub_zero,inputCompanion,Fin.cons_succ,Fin.init_snoc]

end Paper002.Moment
