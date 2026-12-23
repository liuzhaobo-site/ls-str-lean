import LegacyPaper002.FirKnownSignal
import LegacyPaper002.RatioCloseness

set_option autoImplicit false
open Matrix Polynomial
namespace Paper002.Moment

noncomputable def causalVector {q : ℕ} (g : ℕ → ℝ) (ψ : ℕ → Vec q) (n : ℕ) : Vec q :=
  ∑ k ∈ Finset.range (n+1), g k • ψ (n-k)

theorem causal_scalar_coefficient (g f : ℕ → ℝ) (n : ℕ) :
    causalConvolution g f n=PowerSeries.coeff n (PowerSeries.mk g*PowerSeries.mk f) := by
  rw [mul_comm]
  exact (convolution_power_series g f n).symm

theorem fir_signal_series (B : Polynomial ℝ) (r : ℕ → ℝ) :
    PowerSeries.mk (firKnownSignal B r)=(B : PowerSeries ℝ)⁻¹*PowerSeries.mk r := by
  ext n
  rw [PowerSeries.coeff_mk,firKnownSignal,causal_scalar_coefficient]
  congr 2
  ext j
  exact PowerSeries.coeff_mk _ _

theorem fir_signal_transfer (B Q : Polynomial ℝ) (r : ℕ → ℝ)
    (hB : PowerSeries.constantCoeff (B : PowerSeries ℝ) ≠ 0) :
    PowerSeries.mk (firKnownSignal Q r)=
      ((B : PowerSeries ℝ)*(Q : PowerSeries ℝ)⁻¹)*PowerSeries.mk (firKnownSignal B r) := by
  rw [fir_signal_series,fir_signal_series]
  calc
    _ = ((B : PowerSeries ℝ)*(B : PowerSeries ℝ)⁻¹)*((Q : PowerSeries ℝ)⁻¹*PowerSeries.mk r) := by
      rw [PowerSeries.mul_inv_cancel _ hB,one_mul]
    _ = _ := by ring

theorem lag_coefficient (f : ℕ → ℝ) (i n : ℕ) :
    (if i ≤ n then f (n-i) else 0)=
      PowerSeries.coeff n (PowerSeries.X^i*PowerSeries.mk f) := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp only [PowerSeries.coeff_mk]

theorem causal_vector_lags {q : ℕ} (g f : ℕ → ℝ) (n : ℕ) (i : Fin q) :
    causalVector g (fun j => fun a : Fin q => if (a:ℕ) ≤ j then f (j-a) else 0) n i =
      if (i:ℕ) ≤ n then causalConvolution g f (n-i) else 0 := by
  have he : PowerSeries.mk (fun j => if (i:ℕ) ≤ j then f (j-i) else 0)=
      PowerSeries.X^(i:ℕ)*PowerSeries.mk f := by
    ext j
    rw [PowerSeries.coeff_mk,lag_coefficient]
  have hc : causalVector g (fun j => fun a : Fin q => if (a:ℕ) ≤ j then f (j-a) else 0) n i =
      causalConvolution g (fun j => if (i:ℕ) ≤ j then f (j-i) else 0) n := by
    simp only [causalVector,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [← Finset.sum_range_reflect]
    simp only [Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro j hj
    have he : n-(n-j)=j := by have := Finset.mem_range.mp hj;omega
    simp only [he,causalConvolution]
  rw [hc,causal_scalar_coefficient,he]
  have hm : PowerSeries.mk g*(PowerSeries.X^(i:ℕ)*PowerSeries.mk f)=
      PowerSeries.X^(i:ℕ)*(PowerSeries.mk g*PowerSeries.mk f) := by ring
  rw [hm,PowerSeries.coeff_X_pow_mul']
  split_ifs
  · rw [causal_scalar_coefficient]
  · rfl

theorem frozen_regressor_convolution (B Q : Polynomial ℝ) (r : ℕ → ℝ)
    (hB : PowerSeries.constantCoeff (B : PowerSeries ℝ) ≠ 0) (q n : ℕ) :
    firKnownRegressor Q r q n=
      causalVector (fun k => PowerSeries.coeff k ((B : PowerSeries ℝ)*(Q : PowerSeries ℝ)⁻¹))
        (firKnownRegressor B r q) n := by
  let g := fun k => PowerSeries.coeff k ((B : PowerSeries ℝ)*(Q : PowerSeries ℝ)⁻¹)
  have hg : PowerSeries.mk g=(B : PowerSeries ℝ)*(Q : PowerSeries ℝ)⁻¹ := by
    ext k
    exact PowerSeries.coeff_mk _ _
  have hs (m : ℕ) : firKnownSignal Q r m=causalConvolution g (firKnownSignal B r) m := by
    have h := congrArg (PowerSeries.coeff m) (fir_signal_transfer B Q r hB)
    rw [causal_scalar_coefficient,hg]
    simpa only [PowerSeries.coeff_mk] using h
  ext i
  change (if (i:ℕ) ≤ n then firKnownSignal Q r (n-i) else 0)=
    causalVector g (fun j => fun a : Fin q => if (a:ℕ) ≤ j then firKnownSignal B r (j-a) else 0) n i
  rw [causal_vector_lags]
  split_ifs
  · exact hs _
  · rfl

theorem causal_vector_impulse {q : ℕ} (ψ : ℕ → Vec q) (n : ℕ) :
    causalVector (fun k => if k=0 then 1 else 0) ψ n=ψ n := by
  simp [causalVector,ite_smul]

theorem causal_vector_sub {q : ℕ} (g h : ℕ → ℝ) (ψ : ℕ → Vec q) (n : ℕ) :
    causalVector (fun k => g k-h k) ψ n=causalVector g ψ n-causalVector h ψ n := by
  simp only [causalVector,sub_smul,Finset.sum_sub_distrib]

theorem frozen_difference_convolution (B Q : Polynomial ℝ) (r : ℕ → ℝ)
    (hB : PowerSeries.constantCoeff (B : PowerSeries ℝ) ≠ 0) (q n : ℕ) :
    firKnownRegressor Q r q n-firKnownRegressor B r q n=
      causalVector (fun k => PowerSeries.coeff k ((B : PowerSeries ℝ)*(Q : PowerSeries ℝ)⁻¹)-
        (if k=0 then 1 else 0)) (firKnownRegressor B r q) n := by
  rw [causal_vector_sub,causal_vector_impulse,← frozen_regressor_convolution B Q r hB]

end Paper002.Moment
