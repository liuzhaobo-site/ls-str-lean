import Paper.PhysicalRecord
import Paper.CanonicalNoise
set_option autoImplicit false
namespace GramCov.RecordMeasure
open Polynomial Matrix GramCov.SourceWeak Paper002.Moment
open scoped BigOperators

theorem actual_inverse_series_identity (B : ℝ[X]) (cinv : ℕ → ℝ)
    (hinv : (B:PowerSeries ℝ)*PowerSeries.mk cinv=1) :
    PowerSeries.mk cinv=(B:PowerSeries ℝ)⁻¹ := by
  have hB : PowerSeries.constantCoeff (B:PowerSeries ℝ)≠0 := by
    intro hz
    have hh:=congrArg PowerSeries.constantCoeff hinv
    simp only [map_mul,hz,zero_mul,map_one] at hh
    norm_num at hh
  calc
    PowerSeries.mk cinv=1*PowerSeries.mk cinv := by rw [one_mul]
    _ = ((B:PowerSeries ℝ)⁻¹*(B:PowerSeries ℝ))*PowerSeries.mk cinv := by
      rw [PowerSeries.inv_mul_cancel _ hB]
    _ = (B:PowerSeries ℝ)⁻¹ := by rw [mul_assoc,hinv,mul_one]

theorem actual_inverse_signal_coefficients (B : ℝ[X]) (cinv : ℕ → ℝ)
    (hinv : (B:PowerSeries ℝ)*PowerSeries.mk cinv=1) (w : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk cinv*PowerSeries.mk w)=firKnownSignal B w n := by
  rw [actual_inverse_series_identity B cinv hinv,mul_comm]
  have hh:=Paper002.convolution_power_series (fun j=>PowerSeries.coeff j (B:PowerSeries ℝ)⁻¹) w n
  have hm : PowerSeries.mk (fun j=>PowerSeries.coeff j (B:PowerSeries ℝ)⁻¹)=(B:PowerSeries ℝ)⁻¹ := by
    ext j
    simp only [PowerSeries.coeff_mk]
  simpa only [hm,firKnownSignal] using hh

theorem finite_polynomial_row_coefficients (m : ℕ) (β : Fin m → ℝ) (F : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n ((Polynomial.ofFn m β:PowerSeries ℝ)*F)=
      ∑ i : Fin m,if i.val≤n then β i*PowerSeries.coeff (n-i.val) F else 0 := by
  rw [Polynomial.ofFn_eq_sum_monomial]
  have hs : ((∑ i : Fin m,Polynomial.monomial i.val (β i):ℝ[X]):PowerSeries ℝ)=
      ∑ i : Fin m,(Polynomial.monomial i.val (β i):PowerSeries ℝ) := by
    simpa only [Polynomial.coeToPowerSeries.ringHom_apply] using map_sum (Polynomial.coeToPowerSeries.ringHom : ℝ[X] →+* PowerSeries ℝ) (fun i : Fin m=>Polynomial.monomial i.val (β i)) Finset.univ
  rw [hs,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X,
    mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp_all

theorem actual_strong_noise_lags (m : ℕ) (β : Fin m → ℝ) (B : ℝ[X]) (cinv : ℕ → ℝ)
    (hinv : (B:PowerSeries ℝ)*PowerSeries.mk cinv=1) (w : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk cinv*
      (((X*Polynomial.ofFn m β:ℝ[X]):PowerSeries ℝ)*PowerSeries.mk w))=
      if n=0 then 0 else β ⬝ᵥfirKnownRegressor B w m (n-1) := by
  have he : PowerSeries.mk cinv*(((X*Polynomial.ofFn m β:ℝ[X]):PowerSeries ℝ)*PowerSeries.mk w)=
      PowerSeries.X*((Polynomial.ofFn m β:PowerSeries ℝ)*(PowerSeries.mk cinv*PowerSeries.mk w)) := by
    rw [Polynomial.coe_mul,Polynomial.coe_X]
    ring
  rw [he]
  cases n with
  | zero => simp only [PowerSeries.coeff_zero_X_mul,ite_true]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,finite_polynomial_row_coefficients]
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,dotProduct,firKnownRegressor]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs with hi
    · rw [actual_inverse_signal_coefficients B cinv hinv]
    · rw [mul_zero]

theorem actual_whitened_noise_state_row {r : ℕ} (B : ℝ[X]) (hdegree : B.natDegree<r+1)
    (hB0 : B.coeff 0≠0) (W : Matrix (Fin (r+1)) (Fin (r+1)) ℝ) (hW : IsUnit W)
    (cinv : ℕ → ℝ) (hinv : (B:PowerSeries ℝ)*PowerSeries.mk cinv=1)
    (w : ℕ → ℝ) (n : ℕ) (i : Fin (r+1)) :
    let b:=Polynomial.toFn (r+1) B;
    -PowerSeries.coeff n (PowerSeries.mk cinv*
      (((X*Polynomial.ofFn (r+1) (Wᵀ*ᵥPi.single i (1:ℝ)):ℝ[X]):PowerSeries ℝ)*PowerSeries.mk w))=
      linearNoiseRun (CanonicalNoise.conjugateState (-W) (CanonicalNoise.companionMatrix b))
        ((-W)*ᵥCanonicalNoise.inputImpulse b) (fun j (_ : Unit)=>w j) n () i := by
  dsimp only
  have hb : Polynomial.toFn (r+1) B 0≠0 := by simpa only [Polynomial.toFn] using hB0
  have hp : Polynomial.ofFn (r+1) (Polynomial.toFn (r+1) B)=B :=
    Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hdegree
  rw [actual_strong_noise_lags (r+1) (Wᵀ*ᵥPi.single i (1:ℝ)) B cinv hinv w n]
  cases n with
  | zero => simp only [ite_true,neg_zero,linearNoiseRun,Pi.zero_apply]
  | succ n =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    rw [CanonicalNoise.conjugate_actual_run (-W) _ hW.neg,
      CanonicalNoise.actual_inverse_lag_run (Polynomial.toFn (r+1) B) hb,hp,Matrix.neg_mulVec]
    simp only [Matrix.mulVec_single_one,Pi.neg_apply]
    rfl

end GramCov.RecordMeasure
