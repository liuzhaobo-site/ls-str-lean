import LegacyPaper002.BurstUpperSource

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

theorem triangular_geometric_budget (d : ℕ) (C : ℝ) (hC : 0≤C) (j : ℕ) :
    2+2*(d:ℝ)*C*(∑ i∈Finset.range j,2*(1+2*(d:ℝ)*C)^i)=2*(1+2*(d:ℝ)*C)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ,pow_succ]
    nlinarith only [ih]

theorem triangular_inverse_energy (d : ℕ) (C : ℝ) (hC : 0≤C) :
    ∃ D : ℝ,0<D ∧ ∀ (κ : ℝ),1≤κ → ∀ (a x y : ℕ → ℝ),
      (∀ k,0<k → k<d → (a k)^2≤C*κ^k) →
      (∀ j<d,x j=y j-∑ i∈Finset.range j,a (j-i)*x i) →
      (∑ j∈Finset.range d,x j^2)≤D*κ^(d-1)*(∑ j∈Finset.range d,y j^2) := by
  let F := 1+2*(d:ℝ)*C
  have hF : 1≤F := by dsimp [F];nlinarith only [mul_nonneg (Nat.cast_nonneg d) hC]
  let D := 1+∑ j∈Finset.range d,2*F^j
  have hD : 0<D := by dsimp [D];positivity
  refine ⟨D,hD,fun κ hκ a x y ha hrec => ?_⟩
  let S := ∑ j∈Finset.range d,y j^2
  have hS : 0≤S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hκ0 : 0≤κ := zero_le_one.trans hκ
  have hpoint : ∀ j<d,x j^2≤2*F^j*κ^j*S := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have hsum : (∑ i∈Finset.range j,(a (j-i)*x i)^2)≤
          C*κ^j*S*(∑ i∈Finset.range j,2*F^i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i<j := Finset.mem_range.mp hi
        have hax := mul_le_mul (ha (j-i) (by omega) (by omega)) (ih i hi' (by omega))
          (sq_nonneg (x i)) (mul_nonneg hC (pow_nonneg hκ0 _))
        rw [mul_pow] 
        have he : κ^(j-i)*κ^i=κ^j := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
        calc
          a (j-i)^2*x i^2≤(C*κ^(j-i))*(2*F^i*κ^i*S) := hax
          _=C*κ^j*S*(2*F^i) := by rw [←he];ring
      have hcs : (∑ i∈Finset.range j,a (j-i)*x i)^2≤(j:ℝ)*∑ i∈Finset.range j,(a (j-i)*x i)^2 := by
        simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.range j) (fun _ => (1:ℝ)) (fun i => a (j-i)*x i)
      have hy : y j^2≤S := Finset.single_le_sum (fun i _ => sq_nonneg (y i)) (Finset.mem_range.mpr hj)
      have hκj : 1≤κ^j := one_le_pow₀ hκ
      have hinit : 2*y j^2≤2*κ^j*S := by nlinarith only [hy,mul_nonneg hS (by linarith : 0≤κ^j-1)]
      have hjd : (j:ℝ)≤(d:ℝ) := by exact_mod_cast hj.le
      have hsum0 : 0≤∑ i∈Finset.range j,(a (j-i)*x i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hcs' := hcs.trans (mul_le_mul_of_nonneg_right hjd hsum0)
      have hsum' := mul_le_mul_of_nonneg_left hsum (by positivity : 0≤2*(d:ℝ))
      have hgeom := triangular_geometric_budget d C hC j
      change 2+2*(d:ℝ)*C*(∑ i∈Finset.range j,2*F^i)=2*F^j at hgeom
      have hgeom' := congrArg (fun z : ℝ => z*(κ^j*S)) hgeom
      rw [hrec j hj]
      nlinarith only [sq_nonneg (y j+(∑ i∈Finset.range j,a (j-i)*x i)),hinit,hcs',hsum',hgeom']
  calc
    (∑ j∈Finset.range d,x j^2)≤∑ j∈Finset.range d,(2*F^j)*(κ^(d-1)*S) := by
      apply Finset.sum_le_sum
      intro j hj
      have hpow := pow_le_pow_right₀ hκ (by have hh := Finset.mem_range.mp hj;omega : j≤d-1)
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hS)
        (by positivity : 0≤2*F^j)
      exact (hpoint j (Finset.mem_range.mp hj)).trans (by nlinarith only [hm])
    _=(∑ j∈Finset.range d,2*F^j)*(κ^(d-1)*S) := by rw [Finset.sum_mul]
    _≤D*κ^(d-1)*S := by
      have he : (∑ j∈Finset.range d,2*F^j)≤D := by dsimp [D];linarith
      have hm := mul_le_mul_of_nonneg_right he (mul_nonneg (pow_nonneg hκ0 (d-1)) hS)
      simpa only [mul_assoc] using hm

end Paper002.Moment.BurstWindow
