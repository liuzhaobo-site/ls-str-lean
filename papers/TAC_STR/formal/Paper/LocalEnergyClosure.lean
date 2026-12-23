import Paper.SourceGainLoss
import Paper.RetainedChi

set_option autoImplicit false
open Real Matrix Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.LocalEnergy

theorem stopped_leverage_uniform_bound (h ψ v lam : ℕ→ℝ) (N : ℕ)
    (L A B C γ S : ℝ) (hL : 0<L) (hA : 0≤A) (hC : 0≤C) (hγ : γ<1)
    (hψ : ∀j,0≤ψ j) (hS : (∑j∈Finset.range N,ψ j)≤S)
    (henv : ∀j<N,(v j)^2≤A*(L+(j:ℝ))^γ)
    (hlam : ∀j<N,lam j≤B/L)
    (hell : ℕ→ℝ) (he : ∀j,0≤hell j)
    (hgain : ∀j<N,h j≤C*((v j)^2/(L+(j:ℝ))+lam j+ψ j/(L+hell j))) :
    ∀j<N,h j≤C*(A*L^(γ-1)+B/L+S/L) := by
  intro j hj
  have hx : 0<L+(j:ℝ):=add_pos_of_pos_of_nonneg hL (Nat.cast_nonneg _)
  have hv : (v j)^2/(L+(j:ℝ))≤A*L^(γ-1):=by
    calc
      _≤(A*(L+(j:ℝ))^γ)/(L+(j:ℝ)):=div_le_div_of_nonneg_right (henv j hj) hx.le
      _=A*(L+(j:ℝ))^(γ-1):=by rw [Real.rpow_sub hx,Real.rpow_one];ring
      _≤_:=mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hL (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by linarith)) hA
  have hp : ψ j≤S:=(Finset.single_le_sum (fun i hi=>hψ i) (Finset.mem_range.mpr hj)).trans hS
  have hd : ψ j/(L+hell j)≤S/L:=
    (div_le_div_of_nonneg_left (hψ j) hL (le_add_of_nonneg_right (he j))).trans
      (div_le_div_of_nonneg_right hp hL.le)
  exact (hgain j hj).trans (mul_le_mul_of_nonneg_left (by linarith [hlam j hj]) hC)

theorem weighted_loss_unweighted_prefix (ε h : ℕ→ℝ) (N : ℕ)
    (hh : ∀j<N,0≤h j ∧ h j≤1) :
    (∑j∈Finset.range N,(ε j)^2)≤2*(∑j∈Finset.range N,(ε j)^2/(1+h j)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨hn,hu⟩:=hh j (Finset.mem_range.mp hj)
  have hp : 0<1+h j:=by linarith
  have hq : 0≤(ε j)^2/(1+h j):=div_nonneg (sq_nonneg _) hp.le
  have he : (ε j)^2=(1+h j)*((ε j)^2/(1+h j)):=by field_simp
  calc
    _=(1+h j)*((ε j)^2/(1+h j)):=he
    _≤2*((ε j)^2/(1+h j)):=mul_le_mul_of_nonneg_right (by linarith) hq

theorem weighted_total_unweighted_bound (ε h : ℕ→ℝ) (N : ℕ) (V C D : ℝ)
    (hV : 0≤V) (hh : ∀j<N,0≤h j ∧ h j≤1)
    (hweighted : V+(∑j∈Finset.range N,(ε j)^2/(1+h j))≤C*D) :
    V+(∑j∈Finset.range N,(ε j)^2)≤2*C*D := by
  have hs:=weighted_loss_unweighted_prefix ε h N hh
  linarith

theorem prefix_energy_crossing_excluded (ψ : ℕ→ℝ) (N : ℕ) (L R : ℝ)
    (hRL : R≤L)
    (hbound : ∀T≤N,(∀j<T-1,(∑i∈Finset.range (j+1),ψ i)≤L)→
      (∑j∈Finset.range T,ψ j)≤R) :
    ∀T≤N,(∑j∈Finset.range T,ψ j)≤R := by
  intro T
  induction T using Nat.strong_induction_on with
  | h T ih=>
    intro hTN
    apply hbound T hTN
    intro j hj
    exact (ih (j+1) (by omega) (by omega)).trans hRL

theorem prefix_retained_before_crossing (ψ : ℕ→ℝ) (keep : ℕ→Prop)
    (L : ℝ) (T : ℕ)
    (hkeep : ∀j<T,keep j)
    (hbefore : ∀n<T,(∑j∈Finset.range n,ψ j)≤L) :
    ∀j<T-1,prefixRetained (fun j (_ : Unit)=>ψ j) (fun _=>L) (fun j _=>keep j) j ()=ψ j := by
  intro j hj
  exact prefix_retained_agrees _ _ _ j () (hkeep j (by omega)) (hbefore (j+1) (by omega))

end GramCov.LocalEnergy
