import Paper.SourceRegressorApplication
set_option autoImplicit false
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking GramCov.GrowthState
open scoped BigOperators
open Paper002.Moment.BurstWindow

theorem actual_zero_strong_noise_regressor (p q k : ℕ) (truth : Vec (p+(q+1)))
    (D Ac Bc B : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc) (hFB : B=D*Bc)
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0)
    (hb : truth (Fin.natAdd p 0)≠0) (hAc : Ac.coeff 0=0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (S : (Fin 0 → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : GramCov.RLS.Mat 0) (w : ℕ → ℝ) (n : ℕ) :
    (GramCov.LocalEnergy.sourceCoordinateMatrix p q 0 k Ac Bc S W)ᵀ*ᵥ
      Paper002.closedPhi p q (fixedStateRun p q truth truth 0 w n) 0=0 := by
  have hq:=true_noise_weak_signal_zero p q truth D Ac Bc hmodelA hmodelB
    (factored_minimum_phase B D Bc hFB hmin).1 hb w
  have hr:=source_fixed_regressor_coordinate_reindex p q 0 k truth truth Ac Bc S W 0 w n
  dsimp only at hr
  simp only [Pi.zero_apply] at hr
  rw [hr]
  ext i
  refine Fin.addCases (fun a : Fin 0=>Fin.elim0 a) (fun a=>?_) i
  rw [Fin.append_right,actual_gamma_weak_rows p (q+1) 0 k Ac Bc hAc hA hB S W,hq]
  rfl

theorem source_zero_strong_regressor_error (p q k : ℕ) (truth : Vec (p+(q+1)))
    (D Ac Bc B : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc) (hFB : B=D*Bc)
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0)
    (hb : truth (Fin.natAdd p 0)≠0) (hAc : Ac.coeff 0=0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (S : (Fin 0 → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : GramCov.RLS.Mat 0) :
    let Γ:=GramCov.LocalEnergy.sourceCoordinateMatrix p q 0 k Ac Bc S W
    ∃ C : ℝ,0≤C ∧ ∀ (s₀ : Paper002.ClosedState p q) (ref w : ℕ → ℝ) (T : ℕ),
      let φr:=fun n=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth ref 0 n) (ref n)
      let d:=fun n=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ ref w n-φr n
      (∑ n∈Finset.range T,coordinateSquare (d n))≤
        C*(‖WithLp.toLp 2 (physicalHistory p q s₀)‖^2+
          ∑ n∈Finset.range T,(Paper002.closedResidual p q truth s₀ ref w n)^2) := by
  dsimp only
  have hstable : ∀ z : ℂ,‖z‖≤1 →
      ((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0 := by
    intro z hz
    have hh:=hmin z hz
    rw [hFB,←hmodelB,input_polynomial_ofFn] at hh
    rw [Polynomial.eval_map]
    simpa only [Polynomial.aeval_def,trueInputCoefficients] using hh
  obtain ⟨C,hC,hbound⟩:=source_closed_projected_error_energy p q (0+(k+1)) truth hstable hb
    (GramCov.LocalEnergy.sourceCoordinateMatrix p q 0 k Ac Bc S W)
  refine ⟨C,hC,?_⟩
  intro s₀ ref w T
  have hh:=hbound s₀ ref w T
  dsimp only at hh
  simp_rw [Matrix.mulVec_sub,
    actual_zero_strong_noise_regressor p q k truth D Ac Bc B hmodelA hmodelB hFB hmin hb hAc hA hB S W,sub_zero] at hh
  exact hh

end GramCov.RecordMeasure
