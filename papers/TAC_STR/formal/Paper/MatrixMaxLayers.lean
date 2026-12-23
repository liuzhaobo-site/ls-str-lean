import Paper.FirstExit
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
namespace GramCov
open Real MeasureTheory Filter Set
open scoped BigOperators Topology

-- The clock implication needed after determinant layers have been constructed.
theorem matrixmax_layer_log_clock (D C H L t k : ℝ)
    (hD : 0<D) (hC : 0≤C) (hH : 0<H) (hL : 0<L) (ht : 0≤t)
    (hlevel : k*Real.log 2≤D*Real.log (1+C*t/L)) :
    k*Real.log 2/D-Real.log (1+C*H/L)≤Real.log (1+t/H) := by
  have hfactor : (1+C*H/L)*(1+t/H)=1+C*t/L+(C*H/L+t/H) := by
    field_simp
    ring
  have hupper : 1+C*t/L≤(1+C*H/L)*(1+t/H) := by
    rw [hfactor]
    exact le_add_of_nonneg_right (add_nonneg (by positivity) (by positivity))
  have hlog := Real.log_le_log (by positivity : 0<1+C*t/L) hupper
  rw [Real.log_mul (by positivity : 1+C*H/L≠0) (by positivity : 1+t/H≠0)] at hlog
  have hk : k*Real.log 2/D≤Real.log (1+C*t/L) :=
    (div_le_iff₀ hD).mpr (by simpa only [mul_comm] using hlevel)
  linarith

-- A finite sum estimate, so no unproved convergence is hidden in the argument.
theorem matrixmax_shifted_power_partial (L q : ℝ) (hL : 0<L) (hq : 1<q) (N : ℕ) :
    (∑ k ∈ Finset.range N, (L+(k:ℝ))^(-q)) ≤
      L^(-q)+L^(1-q)/(q-1) := by
  have hq0 : 0<q-1 := by linarith
  cases N with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    positivity
  | succ N =>
    have ha : AntitoneOn (fun x : ℝ => x^(-q)) (Icc L (L+(N:ℝ))) := by
      intro x hx y hy hxy
      exact Real.rpow_le_rpow_of_nonpos (hL.trans_le hx.1) hxy (by linarith)
    have hsum := ha.sum_le_integral
    have hi : (∫ x in L..L+(N:ℝ), x^(-q))=
        ((L+(N:ℝ))^(1-q)-L^(1-q))/(1-q) := by
      have hh : (-q:ℝ)≠-1 ∧ (0:ℝ)∉Set.uIcc L (L+(N:ℝ)) := by
        refine ⟨by linarith,?_⟩
        rw [Set.uIcc_of_le (le_add_of_nonneg_right (Nat.cast_nonneg N))]
        intro hz
        linarith [hz.1]
      simpa only [show (-q+1)=1-q by ring] using integral_rpow (Or.inr hh)
    have hint : (∫ x in L..L+(N:ℝ), x^(-q))≤L^(1-q)/(q-1) := by
      rw [hi]
      have he : ((L+(N:ℝ))^(1-q)-L^(1-q))/(1-q)=
          L^(1-q)/(q-1)-(L+(N:ℝ))^(1-q)/(q-1) := by
        field_simp [ne_of_gt hq0, show (1-q:ℝ)≠0 by linarith]
        ring
      rw [he]
      exact sub_le_self _ (div_nonneg (Real.rpow_nonneg (by positivity) _) hq0.le)
    have he : (∑ k ∈ Finset.range (N+1), (L+(k:ℝ))^(-q))=
        L^(-q)+∑ k ∈ Finset.range N, (L+((k+1:ℕ):ℝ))^(-q) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero,add_zero]
      ring
    rw [he]
    exact add_le_add_left (hsum.trans hint) _

theorem matrixmax_shifted_power_tsum (L q : ℝ) (hL : 0<L) (hq : 1<q) :
    Summable (fun k : ℕ => (L+(k:ℝ))^(-q)) ∧
      (∑' k : ℕ, (L+(k:ℝ))^(-q))≤L^(-q)+L^(1-q)/(q-1) := by
  have hb := matrixmax_shifted_power_partial L q hL hq
  have hs := summable_of_sum_range_le
    (fun k : ℕ => Real.rpow_nonneg (by positivity : 0≤L+(k:ℝ)) (-q)) hb
  exact ⟨hs,hs.tsum_le_of_sum_range_le hb⟩

-- Empty determinant bins may be retained. The finite initial block is counted
-- exactly, while the later bins have a genuinely summable power tail.
theorem matrixmax_offset_power_tsum (L q : ℝ) (hL : 0<L) (hq : 1<q) (k₀ : ℕ) :
    Summable (fun k : ℕ => (L+((k-k₀:ℕ):ℝ))^(-q)) ∧
      (∑' k : ℕ, (L+((k-k₀:ℕ):ℝ))^(-q))≤
        ((k₀:ℝ)+1)*L^(-q)+L^(1-q)/(q-1) := by
  have hbase := matrixmax_shifted_power_tsum L q hL hq
  let f : ℕ → ℝ := fun k => (L+((k-k₀:ℕ):ℝ))^(-q)
  have htail : Summable (fun k : ℕ => f (k+k₀)) := by
    simpa only [f,Nat.add_sub_cancel] using hbase.1
  have hs : Summable f := (summable_nat_add_iff k₀).mp htail
  have hhead : (∑ k ∈ Finset.range k₀, f k)=(k₀:ℝ)*L^(-q) := by
    calc
      _ = ∑ k ∈ Finset.range k₀, L^(-q) := by
        apply Finset.sum_congr rfl
        intro k hk
        simp only [f,Nat.sub_eq_zero_of_le (Nat.le_of_lt (Finset.mem_range.mp hk)),
          Nat.cast_zero,add_zero]
      _ = _ := by simp
  have hsum : (∑' k : ℕ, f k)=(k₀:ℝ)*L^(-q)+∑' k : ℕ,(L+(k:ℝ))^(-q) := by
    rw [← htail.sum_add_tsum_nat_add',hhead]
    simp only [f,Nat.add_sub_cancel]
  refine ⟨hs,?_⟩
  change (∑' k : ℕ,f k)≤_
  rw [hsum]
  nlinarith [hbase.2]

theorem matrixmax_offset_power_rate (L q : ℝ) (hL : 1≤L) (hq : 1<q) (k₀ : ℕ) :
    (∑' k : ℕ, (L+((k-k₀:ℕ):ℝ))^(-q))≤
      (k₀:ℝ)*L^(-q)+(1+1/(q-1))*L^(1-q) := by
  have hLp : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hb := (matrixmax_offset_power_tsum L q hLp hq k₀).2
  have hp : L^(-q)≤L^(1-q) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have he : L^(1-q)/(q-1)=1/(q-1)*L^(1-q) := by ring
  rw [he] at hb
  nlinarith

-- The cutoff is chosen from fixed constants and H/L. It works for every time
-- and every (possibly empty) determinant bin, with no condition-number term.
theorem matrixmax_layer_cutoff (D C H L : ℝ)
    (hD : 0<D) (hC : 0≤C) (hH : 0<H) (hL : 0<L) :
    ∃ k₀ : ℕ,
      (k₀:ℝ)≤(D/Real.log 2)*(Real.log (max 1 C)+Real.log (1+H/L))+1 ∧
      ∀ (t : ℝ) (k : ℕ), 0≤t →
        (k:ℝ)*Real.log 2≤D*Real.log (1+C*t/L) →
        min 1 (Real.log 2/D)*(L+((k-k₀:ℕ):ℝ))≤L+Real.log (1+t/H) := by
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0≤Real.log (1+C*H/L) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  let x : ℝ := (D/Real.log 2)*Real.log (1+C*H/L)
  let k₀ : ℕ := ⌈x⌉₊
  have hx : 0≤x := mul_nonneg (div_nonneg hD.le hlog2.le) hA
  have hceil : x≤(k₀:ℝ) := Nat.le_ceil x
  have hceilup : (k₀:ℝ)<x+1 := Nat.ceil_lt_add_one hx
  have hxscale : x*(Real.log 2/D)=Real.log (1+C*H/L) := by
    dsimp only [x]
    field_simp
  have hthreshold : Real.log (1+C*H/L)≤(k₀:ℝ)*(Real.log 2/D) := by
    rw [← hxscale]
    exact mul_le_mul_of_nonneg_right hceil (by positivity)
  have hfactor : 1+C*H/L≤max 1 C*(1+H/L) := by
    have h1 : (1:ℝ)≤max 1 C := le_max_left _ _
    have h2 : C≤max 1 C := le_max_right _ _
    have h3 := mul_le_mul_of_nonneg_right h2 (div_nonneg hH.le hL.le)
    calc
      1+C*H/L = 1+C*(H/L) := by ring
      _ ≤ max 1 C+max 1 C*(H/L) := add_le_add h1 h3
      _ = max 1 C*(1+H/L) := by ring
  have hlog := Real.log_le_log (by positivity : 0<1+C*H/L) hfactor
  rw [Real.log_mul (by positivity : max 1 C≠0) (by positivity : 1+H/L≠0)] at hlog
  refine ⟨k₀,?_,?_⟩
  · have hscale := mul_le_mul_of_nonneg_left hlog (div_nonneg hD.le hlog2.le)
    dsimp only [x] at hceilup
    linarith
  · intro t k ht hk
    have htime : 0≤Real.log (1+t/H) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have ha1 : min 1 (Real.log 2/D)≤1 := min_le_left _ _
    have ha2 : min 1 (Real.log 2/D)≤Real.log 2/D := min_le_right _ _
    have hLscale := mul_le_mul_of_nonneg_right ha1 hL.le
    by_cases hkk : k₀≤k
    · have hclock := matrixmax_layer_log_clock D C H L t (k:ℝ) hD hC hH hL ht hk
      have hcast : ((k-k₀:ℕ):ℝ)=(k:ℝ)-(k₀:ℝ) := Nat.cast_sub hkk
      have hdif : (Real.log 2/D)*((k-k₀:ℕ):ℝ)≤Real.log (1+t/H) := by
        rw [hcast]
        have he : (k:ℝ)*Real.log 2/D=(k:ℝ)*(Real.log 2/D) := by ring
        rw [he] at hclock
        nlinarith
      have hdiffscale := mul_le_mul_of_nonneg_right ha2 (Nat.cast_nonneg (k-k₀))
      nlinarith
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hkk)),Nat.cast_zero,add_zero]
      nlinarith

end GramCov
