import Paper.SourceCoordinateMatrix
import Paper.FrozenReferenceFilter

set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking Paper002.Moment.BurstWindow

theorem stable_polynomial_vector_uniform (d : ℕ) (P : Fin d→ℝ[X]) (B : ℝ[X])
    (hmin : ∀z : ℂ,‖z‖≤1→(B.map Complex.ofRealHom).eval z≠0) :
    ∃C : ℝ,0≤C ∧ ∀(r : ℕ→ℝ) (Y : ℝ),0≤Y→(∀j,|r j|≤Y)→∀N : ℕ,
      ‖WithLp.toLp 2 (fun i=>PowerSeries.coeff N
        (((P i : PowerSeries ℝ)*(B : PowerSeries ℝ)⁻¹)*PowerSeries.mk r))‖≤C*Y := by
  obtain ⟨U,σ,hU,hσ,hσ1,hg⟩:=Paper002.minimum_phase_real_inverse_exponential B hmin
  let ρ:=(σ+1)/2
  have hρ : 0<ρ:=by dsimp only [ρ];linarith
  have hρ1 : ρ<1:=by dsimp only [ρ];linarith
  obtain ⟨K,hK,hcoeff⟩:=finite_polynomial_filter_bound P (B : PowerSeries ℝ)⁻¹ U σ ρ hU hσ hρ
    (by dsimp only [ρ];linarith) hg
  have hd : 0<1-ρ:=sub_pos.mpr hρ1
  refine ⟨((d:ℝ)+1)*K/(1-ρ),by positivity,?_⟩
  intro r Y hY hr N
  have hsum : (∑j∈Finset.range (N+1),ρ^j)≤(1-ρ)⁻¹:=by
    have hs:Summable (fun j : ℕ=>ρ^j):=summable_geometric_of_lt_one hρ.le hρ1
    exact (hs.sum_le_tsum (Finset.range (N+1)) (fun j hj=>pow_nonneg hρ.le j)).trans_eq
      (tsum_geometric_of_lt_one hρ.le hρ1)
  have hb (i : Fin d) : |PowerSeries.coeff N
      (((P i : PowerSeries ℝ)*(B : PowerSeries ℝ)⁻¹)*PowerSeries.mk r)|≤K*Y/(1-ρ):=by
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [PowerSeries.coeff_mk]
    calc
      _≤∑j∈Finset.range (N+1),|PowerSeries.coeff j ((P i : PowerSeries ℝ)*(B : PowerSeries ℝ)⁻¹)*r (N-j)|:=
        Finset.abs_sum_le_sum_abs _ _
      _≤∑j∈Finset.range (N+1),(K*ρ^j)*Y:=by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        exact mul_le_mul (hcoeff i j) (hr (N-j)) (abs_nonneg _) (by positivity)
      _=(K*Y)*(∑j∈Finset.range (N+1),ρ^j):=by
        rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j hj;ring
      _≤_:=by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hsum (mul_nonneg hK hY)
  have hh:=finite_coordinate_norm_bound _ (K*Y/(1-ρ)) (by positivity)
    (fun i=>by simpa only [PiLp.toLp_apply] using hb i)
  exact hh.trans_eq (by ring)

theorem actual_true_reference_uniform (p q : ℕ) (truth : Vec (p+(q+1)))
    (hmin : ∀z : ℂ,‖z‖≤1→((impulseInputPolynomial p q truth).map Complex.ofRealHom).eval z≠0) :
    ∃C : ℝ,0≤C ∧ ∀(r : ℕ→ℝ) (Y : ℝ),0≤Y→(∀j,|r j|≤Y)→∀N : ℕ,
      ‖WithLp.toLp 2 (Paper002.closedPhi p q (fixedStateRun p q truth truth r 0 N) (r N))‖≤C*Y := by
  let A:=1-impulseOutputPolynomial p q truth
  let B:=impulseInputPolynomial p q truth
  have htruth : truth (Fin.natAdd p 0)≠0:=by
    have hh:=hmin 0 (by simp)
    have hb : B.coeff 0≠0:=by simpa [←Polynomial.coeff_zero_eq_eval_zero] using hh
    simpa only [B,input_polynomial_ofFn,Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.zero_lt_succ q)] using hb
  obtain ⟨C,hC,hbound⟩:=stable_polynomial_vector_uniform (p+(q+1)) (regressorReferencePolynomial p q A B) B hmin
  refine ⟨C,hC,?_⟩
  intro r Y hY hr N
  have hh:=fixed_regressor_transfer_identity p q truth truth r 0 htruth N
  dsimp only at hh
  have he : (1-impulseOutputPolynomial p q truth)*impulseInputPolynomial p q truth-
      impulseInputPolynomial p q truth*(1-impulseOutputPolynomial p q truth-1)=B:=by dsimp only [B];ring
  simp only [zero_signal_series,mul_zero,add_zero,he] at hh
  rw [hh]
  have hc:=hbound r Y hY hr N
  have hvec : (fun i : Fin (p+(q+1))=>PowerSeries.coeff N
      ((regressorReferencePolynomial p q (1-impulseOutputPolynomial p q truth)
        (impulseInputPolynomial p q truth) i : PowerSeries ℝ)*PowerSeries.mk r*(B : PowerSeries ℝ)⁻¹))=
      (fun i : Fin (p+(q+1))=>PowerSeries.coeff N
        ((regressorReferencePolynomial p q A B i : PowerSeries ℝ)*(B : PowerSeries ℝ)⁻¹*PowerSeries.mk r)):=by
    funext i
    apply congrArg (PowerSeries.coeff N)
    change (regressorReferencePolynomial p q A B i : PowerSeries ℝ)*PowerSeries.mk r*(B : PowerSeries ℝ)⁻¹=
      (regressorReferencePolynomial p q A B i : PowerSeries ℝ)*(B : PowerSeries ℝ)⁻¹*PowerSeries.mk r
    ring
  rw [hvec]
  exact hc

end GramCov.LocalEnergy
