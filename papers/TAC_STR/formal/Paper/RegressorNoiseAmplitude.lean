import Paper.HistoryNoiseAmplitude
import Paper.FrozenRegressor

set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking

noncomputable def actualRegressorNoiseCoefficient (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (j : ℕ) (e : Coordinates m (k+1)) : EuclideanSpace ℝ (Fin (p+(q+1))) :=
  let x:=actualParameterMap p (q+1) m k Ac Bc S W e
  let A:=1+D*Ac
  let B:=D*Bc
  let Ah:=A+outputIncrement p x.1
  let Bh:=B+Polynomial.ofFn (q+1) x.2
  WithLp.toLp 2 (fun i=>PowerSeries.coeff j
    ((regressorNoisePolynomial p q Ah Bh i : PowerSeries ℝ)*((A*Bh-B*(Ah-1) : ℝ[X]) : PowerSeries ℝ)⁻¹))

theorem regressor_noise_output_delay (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (j : ℕ) (e : Coordinates m (k+1)) (i : Fin p) :
    actualRegressorNoiseCoefficient p q m k D Ac Bc S W (j+1) e (Fin.castAdd (q+1) i)=
      actualHistoryNoiseCoefficient p q m k D Ac Bc S W j e (Fin.castAdd (q+1) i) := by
  simp only [actualRegressorNoiseCoefficient,actualHistoryNoiseCoefficient,PiLp.toLp_apply,
    regressorNoisePolynomial,physicalNoiseSeries,Fin.append_left,Polynomial.coe_mul,
    Polynomial.coe_pow,Polynomial.coe_X]
  rw [pow_succ]
  have he (Y Z : PowerSeries ℝ) : PowerSeries.X^i.val*PowerSeries.X*Y*Z=
      PowerSeries.X*(PowerSeries.X^i.val*Y*Z):=by ring
  rw [he,PowerSeries.coeff_succ_X_mul]

theorem regressor_noise_input_coordinate (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (j : ℕ) (e : Coordinates m (k+1)) (i : Fin (q+1)) :
    actualRegressorNoiseCoefficient p q m k D Ac Bc S W j e (Fin.natAdd p i)=
      actualHistoryNoiseCoefficient p q m k D Ac Bc S W j e (Fin.natAdd p i) := by
  simp only [actualRegressorNoiseCoefficient,actualHistoryNoiseCoefficient,PiLp.toLp_apply,
    regressorNoisePolynomial,physicalNoiseSeries,Fin.append_right,Polynomial.coe_mul]

theorem actual_regressor_noise_current_zero (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (e : Coordinates m (k+1)) : actualRegressorNoiseCoefficient p q m k D Ac Bc S W 0 e=0 := by
  ext i
  refine Fin.addCases (fun a=>?_) (fun a=>?_) i
  all_goals simp [actualRegressorNoiseCoefficient,regressorNoisePolynomial,PiLp.toLp_apply,
    PowerSeries.coeff_zero_eq_constantCoeff,Polynomial.mul_coeff_zero,Polynomial.coeff_X_pow,
    hAc,output_increment_zero_constant]

theorem source_regressor_noise_amplitude (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) :
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧ ∀e : Coordinates m (k+1),‖e‖≤δ→∀j : ℕ,
      ‖actualRegressorNoiseCoefficient p q m k D Ac Bc S W j e‖≤C*ρ^j := by
  obtain ⟨δ,C,ρ,hδ,hC,hρ,hρ1,hcoeff⟩:=actual_uniform_history_noise_amplitude p q m k D Ac Bc
    hAc hA hB hsize hTrueA hTrueB hmin S hS W
  let K:=C/ρ
  have hK : 0≤K:=div_nonneg hC hρ.le
  have hCK : C≤K:=(le_div_iff₀ hρ).mpr (mul_le_of_le_one_right hC hρ1.le)
  refine ⟨δ,(((p+(q+1):ℕ):ℝ)+1)*K,ρ,hδ,by positivity,hρ,hρ1,?_⟩
  intro e he j
  cases j with
  | zero=>rw [actual_regressor_noise_current_zero p q m k D Ac Bc hAc S W e,norm_zero];positivity
  | succ j=>
    have hb (i : Fin (p+(q+1))) : |actualRegressorNoiseCoefficient p q m k D Ac Bc S W (j+1) e i|≤K*ρ^(j+1):=by
      refine Fin.addCases (fun a=>?_) (fun a=>?_) i
      · rw [regressor_noise_output_delay]
        have hh:=PiLp.norm_apply_le (actualHistoryNoiseCoefficient p q m k D Ac Bc S W j e) (Fin.castAdd (q+1) a)
        rw [Real.norm_eq_abs] at hh
        exact (hh.trans (hcoeff e he j)).trans_eq (by dsimp only [K];rw [pow_succ];field_simp <;> ring)
      · rw [regressor_noise_input_coordinate]
        have hh:=PiLp.norm_apply_le (actualHistoryNoiseCoefficient p q m k D Ac Bc S W (j+1) e) (Fin.natAdd p a)
        rw [Real.norm_eq_abs] at hh
        exact (hh.trans (hcoeff e he (j+1))).trans (mul_le_mul_of_nonneg_right hCK (pow_nonneg hρ.le _))
    exact (finite_coordinate_norm_bound _ (K*ρ^(j+1)) (by positivity) hb).trans_eq (by ring)

end GramCov.LocalEnergy
