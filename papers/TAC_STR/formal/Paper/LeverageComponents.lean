import Paper.PSDConvolution
import Paper.ReferenceRatio
import Paper.CoordinateMetric

set_option autoImplicit false
open Real Matrix Paper002 Paper002.Moment GramCov.FrozenTracking
open scoped BigOperators
namespace GramCov.LocalEnergy

theorem stopped_inverse_quadratic {d : ℕ} (B M : Mat d) (hB : B.PosDef) (hM : M.PosDef)
    (c : ℝ) (hc : 0<c) (hstop : ∀x : Vec d,c*(x ⬝ᵥ(B*ᵥx))≤x ⬝ᵥ(M*ᵥx)) (x : Vec d) :
    x ⬝ᵥ(M⁻¹*ᵥx)≤c⁻¹*(x ⬝ᵥ(B⁻¹*ᵥx)) := by
  letI : Invertible c:=invertibleOfNonzero hc.ne'
  have hp : (c • B).PosDef:=hB.smul hc
  have hh:=Paper002.inverse_quadratic_antitone (c • B) M hp hM
    (fun u=>by simpa only [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul] using hstop u) x
  simpa only [Matrix.inv_smul (A:=B) (k:=c) (h:=isUnit_iff_ne_zero.mpr (ne_of_gt hB.det_pos)),
    invOf_eq_inv,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul] using hh

theorem reference_envelope_weak_coercivity {d : ℕ} (A P : Mat d) (hPs : Pᵀ=P) (hPi : P*P=P)
    (r : ℕ→Vec d) (H L : ℝ) (hL : 1≤L) (hH : L≤H)
    (hprior : ∀x : Vec d,L*coordinateSquare x≤x ⬝ᵥ(A*ᵥx)) (N : ℕ) (x : Vec d) :
    (L+Real.log (1+(N:ℝ)/H))*coordinateSquare x≤x ⬝ᵥ(referenceEnvelope A P r H N*ᵥx) := by
  have hLp : 0<L:=lt_of_lt_of_le zero_lt_one hL
  have hHp : 0<H:=hLp.trans_le hH
  have he : Real.log (1+(N:ℝ)/H)≤(N:ℝ) := by
    have hh:=Real.log_le_sub_one_of_pos (show 0<1+(N:ℝ)/H by positivity)
    have hd : (N:ℝ)/H≤(N:ℝ):=div_le_self (Nat.cast_nonneg N) (hL.trans hH)
    linarith
  have hpair:=projection_pair_energy P hPs hPi x
  have hb:=actual_comparison_envelope_coercivity P A hPs hPi r N L (Real.log (1+(N:ℝ)/H)) hprior x
  change _≤x ⬝ᵥ((GramCov.initialReferenceEnvelope A P r N+Real.log (1+(N:ℝ)/H) • (1-P))*ᵥx)
  exact (by nlinarith [mul_le_mul_of_nonneg_right he hpair.1] : _≤
    (L+(N:ℝ))*(x ⬝ᵥ(P*ᵥx))+(L+Real.log (1+(N:ℝ)/H))*(x ⬝ᵥ((1-P)*ᵥx))).trans hb

theorem stopped_eta_quadratic {d : ℕ} (A P M : Mat d) (hPs : Pᵀ=P) (hPi : P*P=P)
    (hM : M.PosDef) (r : ℕ→Vec d) (H L c : ℝ) (hL : 1≤L) (hH : L≤H) (hc : 0<c)
    (hprior : ∀x : Vec d,L*coordinateSquare x≤x ⬝ᵥ(A*ᵥx)) (N : ℕ)
    (hstop : ∀x : Vec d,c*(x ⬝ᵥ(referenceEnvelope A P r H N*ᵥx))≤x ⬝ᵥ(M*ᵥx)) (η : Vec d) :
    η ⬝ᵥ(M⁻¹*ᵥη)≤c⁻¹*coordinateSquare η/(L+Real.log (1+(N:ℝ)/H)) := by
  have hLp : 0<L:=lt_of_lt_of_le zero_lt_one hL
  have hHp : 0<H:=hLp.trans_le hH
  have hell : 0≤Real.log (1+(N:ℝ)/H):=Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hd : 0<c*(L+Real.log (1+(N:ℝ)/H)):=mul_pos hc (add_pos_of_pos_of_nonneg hLp hell)
  have hlower (x : Vec d) : (c*(L+Real.log (1+(N:ℝ)/H)))*coordinateSquare x≤x ⬝ᵥ(M*ᵥx) := by
    have hh:=mul_le_mul_of_nonneg_left (reference_envelope_weak_coercivity A P hPs hPi r H L hL hH hprior N x) hc.le
    calc
      _ = c*((L+Real.log (1+(N:ℝ)/H))*coordinateSquare x):=by ring
      _ ≤ c*(x ⬝ᵥ(referenceEnvelope A P r H N*ᵥx)):=hh
      _ ≤ x ⬝ᵥ(M*ᵥx):=hstop x
  have hh:=Paper002.Moment.inverse_quadratic_lower_bound M hM _ hd hlower η
  exact hh.trans_eq (by simp only [div_eq_mul_inv,_root_.mul_inv_rev];ring)

theorem stopped_reference_filter_quadratic {d : ℕ} (A P M : Mat d) (hA : A.PosDef)
    (hPs : Pᵀ=P) (hPi : P*P=P) (hM : M.PosDef) (r : ℕ→Vec d) (H ρ C c : ℝ)
    (hH : 0<H) (hρ : 0<ρ) (hρ1 : ρ<1) (hC : 0≤C) (hc : 0<c)
    (g : ℕ→ℝ) (hg : ∀j,|g j|≤C*ρ^j) (N : ℕ)
    (hstop : ∀x : Vec d,c*(x ⬝ᵥ(referenceEnvelope A P r H N*ᵥx))≤x ⬝ᵥ(M*ᵥx)) :
    let v:=∑ j∈Finset.range (N+1),g (N-j) • r j;
    v ⬝ᵥ(M⁻¹*ᵥv)≤(c⁻¹*C^2/(1-ρ))*referenceLeverage A P r H ρ N := by
  have hp:=reference_envelope_positive A P hA hPs hPi r H hH N
  have hb:=stopped_inverse_quadratic _ M hp hM c hc hstop
    (∑ j∈Finset.range (N+1),g (N-j) • r j)
  have hr:=actual_reference_filter_quadratic A P hA hPs hPi r H ρ C hH hρ hρ1 hC g hg N
  exact hb.trans ((mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hc.le)).trans_eq (by ring))

end GramCov.LocalEnergy
