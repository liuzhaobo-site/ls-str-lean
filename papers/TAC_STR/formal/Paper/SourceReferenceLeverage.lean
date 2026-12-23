import Paper.FrozenReferenceFilter
import Paper.FrozenParameter

set_option autoImplicit false
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking Paper002.Moment.BurstWindow

theorem source_frozen_reference_energy (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hB : impulseInputPolynomial p q truth=D*Bc)
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m) :
    ∃δ Cr ρ : ℝ,0<δ ∧ 0≤Cr ∧ 0<ρ ∧ ρ<1 ∧ ∀e : Coordinates m (k+1),‖e‖≤δ→
      ∀(d : ℕ) (Γ : Matrix (Fin (p+(q+1))) (Fin d) ℝ) (r : ℕ→ℝ)
        (A0 P M : Mat d) (hA0 : A0.PosDef) (hPs : Pᵀ=P) (hPi : P*P=P) (hM : M.PosDef)
        (H c : ℝ) (hH : 0<H) (hc : 0<c) (N : ℕ),
      let θ:=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)
      let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
      θ (Fin.natAdd p 0)≠0→
      (∀x : Vec d,c*(x ⬝ᵥ(referenceEnvelope A0 P rr H N*ᵥx))≤x ⬝ᵥ(M*ᵥx))→
      let z:=Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth θ r 0 N) (r N)
      z ⬝ᵥ(M⁻¹*ᵥz)≤(c⁻¹*Cr^2/(1-ρ))*referenceLeverage A0 P rr H ρ N := by
  obtain ⟨δ,Cr,ρ,hδ,hCr,hρ,hρ1,hg⟩:=actual_reference_ratio_uniform p q m k D Ac Bc hTrueA hTrueB hmin S W
  have htruth : truth (Fin.natAdd p 0)≠0:=by
    have hzero:=hmin 0 (by simp)
    have hc0 : (D*Bc).coeff 0≠0:=by
      simpa [←Polynomial.coeff_zero_eq_eval_zero] using hzero
    rw [←hB,input_polynomial_ofFn,Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.zero_lt_succ q)] at hc0
    exact hc0
  refine ⟨δ,Cr,ρ,hδ,hCr,hρ,hρ1,?_⟩
  intro e he d Γ r A0 P M hA0 hPs hPi hM H c hH hc N
  dsimp only
  intro hgain hstop
  let θ:=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)
  let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
  let g:=fun j=>actualReferenceRatioCoefficient p q m k D Ac Bc S W j e
  have hg' : ∀j,|g j|≤Cr*ρ^j:=hg e he
  have hconv:=actual_projected_frozen_reference p q d truth θ Γ r htruth hgain N
  have hAh : 1-impulseOutputPolynomial p q θ-1=
      D*Ac+outputIncrement p (actualParameterMap p (q+1) m k Ac Bc S W e).1:=by
    rw [show θ=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e) from rfl,
      perturbed_output_polynomial,hA]
    ring
  dsimp only at hconv
  rw [hA,hB,show θ=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e) from rfl,
    perturbed_input_polynomial,hB,←show θ=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e) from rfl,
    hAh] at hconv
  have hz : Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth θ r 0 N) (r N)=
      ∑j∈Finset.range (N+1),g (N-j) • rr j:=by
    simpa only [g,rr,actualReferenceRatioCoefficient,Polynomial.coe_mul] using hconv
  change (Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth θ r 0 N) (r N)) ⬝ᵥ
    (M⁻¹*ᵥ(Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth θ r 0 N) (r N)))≤_
  rw [hz]
  exact stopped_reference_filter_quadratic A0 P M hA0 hPs hPi hM rr H ρ Cr c hH hρ hρ1 hCr hc g hg' N hstop

end GramCov.LocalEnergy
