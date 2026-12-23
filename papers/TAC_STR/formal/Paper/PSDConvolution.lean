import Paper.GramInverse
import Paper.ReferenceClock

set_option autoImplicit false
open Real Matrix Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.LocalEnergy

theorem finite_quadratic_weighted_bound {ι : Type*} {d : ℕ} (s : Finset ι) (G : Mat d)
    (hG : G.PosSemidef) (x : ι → Vec d) (g a : ι → ℝ)
    (ha : ∀i∈s,0<a i) :
    let v:=∑ i∈s,g i • x i;
    v ⬝ᵥ(G*ᵥv)≤(∑ i∈s,a i)*(∑ i∈s,(g i)^2/a i*(x i ⬝ᵥ(G*ᵥx i))) := by
  let v:=∑ i∈s,g i • x i
  let q:=v ⬝ᵥ(G*ᵥv)
  let r:=fun i=>g i*(x i ⬝ᵥ(G*ᵥv))
  have hq : 0≤q:=by simpa only [q,star_trivial] using hG.2 v
  have hqi (i : ι) : 0≤x i ⬝ᵥ(G*ᵥx i):=by simpa only [star_trivial] using hG.2 (x i)
  have hqs : q=∑ i∈s,r i := by
    change (∑ i∈s,g i • x i) ⬝ᵥ(G*ᵥv)=_
    simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul,r]
  have hcs:=Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (fun i hi=>(ha i hi).le) (fun i hi=>div_nonneg (sq_nonneg (r i)) (ha i hi).le)
    (fun i hi=>show (r i)^2=a i*((r i)^2/a i) by field_simp [(ha i hi).ne'])
  rw [←hqs] at hcs
  have hp (i : ι) (hi : i∈s) : (r i)^2/a i≤((g i)^2/a i*(x i ⬝ᵥ(G*ᵥx i)))*q := by
    have hh:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (GramCov.semidefinite_cauchy G hG (x i) v) (sq_nonneg (g i))) (ha i hi).le
    convert hh using 1 <;> dsimp only [r,q] <;> ring
  have hs:=Finset.sum_le_sum hp
  rw [←Finset.sum_mul] at hs
  have hb:=hcs.trans (mul_le_mul_of_nonneg_left hs (Finset.sum_nonneg (fun i hi=>(ha i hi).le)))
  change q≤(∑ i∈s,a i)*(∑ i∈s,(g i)^2/a i*(x i ⬝ᵥ(G*ᵥx i)))
  by_cases hz : q=0
  · rw [hz]
    exact mul_nonneg (Finset.sum_nonneg (fun i hi=>(ha i hi).le))
      (Finset.sum_nonneg (fun i hi=>mul_nonneg (div_nonneg (sq_nonneg _) (ha i hi).le) (hqi i)))
  · have hqp : 0<q:=lt_of_le_of_ne hq (Ne.symm hz)
    exact (mul_le_mul_iff_right₀ hqp).mp (show q*q≤q*((∑ i∈s,a i)*(∑ i∈s,(g i)^2/a i*(x i ⬝ᵥ(G*ᵥx i)))) by
      nlinarith only [hb])

theorem finite_quadratic_coefficient_bound {ι : Type*} {d : ℕ} (s : Finset ι) (G : Mat d)
    (hG : G.PosSemidef) (x : ι → Vec d) (g a : ι → ℝ) (C : ℝ) (hC : 0≤C)
    (ha : ∀i∈s,0<a i) (hg : ∀i∈s,|g i|≤C*a i) :
    let v:=∑ i∈s,g i • x i;
    v ⬝ᵥ(G*ᵥv)≤C^2*(∑ i∈s,a i)*(∑ i∈s,a i*(x i ⬝ᵥ(G*ᵥx i))) := by
  have hb:=finite_quadratic_weighted_bound s G hG x g a ha
  dsimp only at hb
  apply hb.trans
  have hp (i : ι) (hi : i∈s) : (g i)^2/a i≤C^2*a i := by
    have hh:=pow_le_pow_left₀ (abs_nonneg (g i)) (hg i hi) 2
    rw [sq_abs,mul_pow] at hh
    exact (div_le_iff₀ (ha i hi)).mpr (by nlinarith only [hh])
  have hs:=Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_right (hp i hi)
    (show 0≤x i ⬝ᵥ(G*ᵥx i) by simpa only [star_trivial] using hG.2 (x i)))
  have he : (∑ i∈s,C^2*a i*(x i ⬝ᵥ(G*ᵥx i)))=C^2*(∑ i∈s,a i*(x i ⬝ᵥ(G*ᵥx i))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he] at hs
  exact (mul_le_mul_of_nonneg_left hs (Finset.sum_nonneg (fun i hi=>(ha i hi).le))).trans_eq (by ring)

theorem actual_reference_filter_quadratic {d : ℕ} (A P : Mat d) (hA : A.PosDef)
    (hPs : Pᵀ=P) (hPi : P*P=P) (r : ℕ→Vec d) (H ρ C : ℝ)
    (hH : 0<H) (hρ : 0<ρ) (hρ1 : ρ<1) (hC : 0≤C)
    (g : ℕ→ℝ) (hg : ∀j,|g j|≤C*ρ^j) (n : ℕ) :
    let v:=∑ j∈Finset.range (n+1),g (n-j) • r j;
    v ⬝ᵥ((referenceEnvelope A P r H n)⁻¹*ᵥv)≤
      (C^2/(1-ρ))*referenceLeverage A P r H ρ n := by
  have hG:=(reference_envelope_positive A P hA hPs hPi r H hH n).inv.posSemidef
  have hb:=finite_quadratic_coefficient_bound (Finset.range (n+1)) _ hG r
    (fun j=>g (n-j)) (fun j=>ρ^(n-j)) C hC (fun j hj=>pow_pos hρ _) (fun j hj=>hg _)
  have hs : (∑ j∈Finset.range (n+1),ρ^(n-j))≤(1-ρ)⁻¹ := by
    simpa only [Nat.add_sub_add_right,abs_pow,abs_of_nonneg hρ.le] using geometric_envelope_weights ρ hρ.le hρ1 (n+1)
  have hl:=actual_reference_leverage_nonnegative A P hA hPs hPi r H ρ hH hρ.le n
  exact hb.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (sq_nonneg C)) hl).trans_eq (by ring))

end GramCov.LocalEnergy
