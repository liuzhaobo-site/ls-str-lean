import Paper.SourceReferenceBound

set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking Paper002.Moment.BurstWindow

theorem actual_parameter_reference_convolution (p q m k d : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hB : impulseInputPolynomial p q truth=D*Bc)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (Γ : Matrix (Fin (p+(q+1))) (Fin d) ℝ) (e : Coordinates m (k+1)) (r : ℕ→ℝ)
    (htruth : truth (Fin.natAdd p 0)≠0)
    (hgain : perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e) (Fin.natAdd p 0)≠0)
    (N : ℕ) :
    let θ:=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)
    Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth θ r 0 N) (r N)=
      ∑j∈Finset.range (N+1),actualReferenceRatioCoefficient p q m k D Ac Bc S W (N-j) e •
        (Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)) := by
  dsimp only
  let θ:=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)
  have hh:=actual_projected_frozen_reference p q d truth θ Γ r htruth hgain N
  dsimp only at hh
  have ha : 1-impulseOutputPolynomial p q θ-1=
      D*Ac+outputIncrement p (actualParameterMap p (q+1) m k Ac Bc S W e).1:=by
    rw [show θ=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e) from rfl,
      perturbed_output_polynomial,hA]
    ring
  rw [hA,hB,show θ=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e) from rfl,
    perturbed_input_polynomial,hB,
    ←show θ=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e) from rfl,ha] at hh
  simpa only [actualReferenceRatioCoefficient,Polynomial.coe_mul] using hh

theorem source_frozen_reference_uniform (p q m k d : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hB : impulseInputPolynomial p q truth=D*Bc)
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (Γ : Matrix (Fin (p+(q+1))) (Fin d) ℝ) :
    ∃δ C : ℝ,0<δ ∧ 0≤C ∧ ∀e : Coordinates m (k+1),‖e‖≤δ→∀(r : ℕ→ℝ) (Y : ℝ),
      0≤Y→(∀j,|r j|≤Y)→
      let θ:=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)
      θ (Fin.natAdd p 0)≠0→∀N : ℕ,
      ‖WithLp.toLp 2 (Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth θ r 0 N) (r N))‖≤C*Y := by
  have htruth : truth (Fin.natAdd p 0)≠0:=by
    have hh:=hmin 0 (by simp)
    have hc0 : (D*Bc).coeff 0≠0:=by simpa [←Polynomial.coeff_zero_eq_eval_zero] using hh
    rw [←hB,input_polynomial_ofFn,Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.zero_lt_succ q)] at hc0
    exact hc0
  obtain ⟨δ,Cr,ρ,hδ,hCr,hρ,hρ1,hg⟩:=actual_reference_ratio_uniform p q m k D Ac Bc hTrueA hTrueB hmin S W
  obtain ⟨Ct,hCt,ht⟩:=actual_true_reference_uniform p q truth (by simpa only [hB] using hmin)
  let κ:=‖GramCov.euclideanOperator Γᵀ‖
  have hκ : 0≤κ:=norm_nonneg _
  have hd : 0<1-ρ:=sub_pos.mpr hρ1
  refine ⟨δ,Cr*κ*Ct/(1-ρ),hδ,by positivity,?_⟩
  intro e he r Y hY hr
  dsimp only
  intro hgain N
  let θ:=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)
  let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
  have hrr (j : ℕ) : ‖WithLp.toLp 2 (rr j)‖≤κ*Ct*Y:=by
    have hh:=(GramCov.euclideanOperator Γᵀ).le_opNorm
      (WithLp.toLp 2 (Paper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)))
    rw [GramCov.euclidean_operator_apply] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (ht r Y hY hr j) hκ).trans_eq (by ring))
  have hconv:=actual_parameter_reference_convolution p q m k d truth D Ac Bc hA hB S W Γ e r htruth hgain N
  dsimp only at hconv
  rw [hconv]
  have hvec : WithLp.toLp 2 (∑j∈Finset.range (N+1),actualReferenceRatioCoefficient p q m k D Ac Bc S W (N-j) e • rr j)=
      ∑j∈Finset.range (N+1),actualReferenceRatioCoefficient p q m k D Ac Bc S W (N-j) e • WithLp.toLp 2 (rr j):=by
    ext i
    change (∑j∈Finset.range (N+1),actualReferenceRatioCoefficient p q m k D Ac Bc S W (N-j) e • rr j) i=
      (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin d=>ℝ) i)
        (∑j∈Finset.range (N+1),actualReferenceRatioCoefficient p q m k D Ac Bc S W (N-j) e • WithLp.toLp 2 (rr j))
    simp only [map_sum,map_smul,PiLp.proj,Finset.sum_apply,Pi.smul_apply,PiLp.toLp_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rfl
  rw [hvec]
  have hsum : (∑j∈Finset.range (N+1),ρ^(N-j))≤(1-ρ)⁻¹:=by
    simpa only [Nat.add_sub_add_right,abs_pow,abs_of_nonneg hρ.le] using geometric_envelope_weights ρ hρ.le hρ1 (N+1)
  calc
    _≤∑j∈Finset.range (N+1),‖actualReferenceRatioCoefficient p q m k D Ac Bc S W (N-j) e • WithLp.toLp 2 (rr j)‖:=norm_sum_le _ _
    _≤∑j∈Finset.range (N+1),(Cr*ρ^(N-j))*(κ*Ct*Y):=by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hg e he (N-j)) (hrr j) (norm_nonneg _) (by positivity)
    _=(Cr*κ*Ct*Y)*(∑j∈Finset.range (N+1),ρ^(N-j)):=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j hj;ring
    _≤_:=by
      exact (mul_le_mul_of_nonneg_left hsum (show 0≤Cr*κ*Ct*Y by positivity)).trans_eq (by ring)

end GramCov.LocalEnergy
