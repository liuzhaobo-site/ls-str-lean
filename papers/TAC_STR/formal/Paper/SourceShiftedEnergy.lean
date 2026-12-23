import Paper.SourceCovarianceInformation
import Paper.SourceJointInformation

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002
open scoped BigOperators

/-- A fixed finite shift costs at most its length in the original logarithmic clock. -/
theorem prefix_log_shift (M c : ℕ) (H : ℝ) (hH : 1≤H) :
    Real.log (1+((M+c:ℕ):ℝ)/H)≤Real.log (1+(M:ℝ)/H)+(c:ℝ) := by
  have hHp : 0<H:=zero_lt_one.trans_le hH
  have hM : (0:ℝ)≤M:=Nat.cast_nonneg M
  have hc : (0:ℝ)≤c:=Nat.cast_nonneg c
  have harg : 1+((M+c:ℕ):ℝ)/H≤((c:ℝ)+1)*(1+(M:ℝ)/H):=by
    apply (mul_le_mul_right hHp).mp
    push_cast
    field_simp
    nlinarith [mul_nonneg hc hM,mul_le_mul_of_nonneg_left hH hc]
  have hh:=Real.log_le_log (by positivity : 0<1+((M+c:ℕ):ℝ)/H) harg
  rw [Real.log_mul (by positivity : (c:ℝ)+1≠0) (by positivity : 1+(M:ℝ)/H≠0)] at hh
  have hd:=Real.log_le_sub_one_of_pos (by positivity : 0<(c:ℝ)+1)
  linarith only [hh,hd]

/-- Actual strong-energy prefix bounds survive the fixed lag/edge shift without a new leading constant. -/
theorem shifted_energy_prefix_bounds (a : ℕ→ℝ) (U l E Mcoef H : ℝ) (c edge N : ℕ)
    (hU : 0≤U) (hE : 0≤E) (hMcoef : 0≤Mcoef) (hH : 1≤H)
    (hce : c≤edge) (heN : edge≤N) (ha : ∀j,0≤a j)
    (hbound : ∀j<N,a j≤Mcoef)
    (hupper : ∀T≤N,(∑j∈Finset.range T,a j)≤U*Real.log (1+(T:ℝ)/H)+E)
    (hlower : ∀T≤N,l*Real.log (1+(T:ℝ)/H)-E≤∑j∈Finset.range T,a j) :
    let E':=E+(c:ℝ)*Mcoef+U*c
    0≤E' ∧ ∀T≤N-edge,
      (∑j∈Finset.range T,a (c+j))≤U*Real.log (1+(T:ℝ)/H)+E' ∧
      l*Real.log (1+(T:ℝ)/H)-E'≤∑j∈Finset.range T,a (c+j) := by
  dsimp only
  refine ⟨by positivity,?_⟩
  intro T hT
  have hcN : c≤N:=hce.trans heN
  have hTc : c+T≤N:=by omega
  have he:=Finset.sum_range_add a c T
  have hc0 : 0≤∑j∈Finset.range c,a j:=Finset.sum_nonneg (fun j hj=>ha j)
  have hcB : (∑j∈Finset.range c,a j)≤(c:ℝ)*Mcoef:=by
    have hh:=Finset.sum_le_sum (s:=Finset.range c) (fun j hj=>hbound j ((Finset.mem_range.mp hj).trans_le hcN))
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hh
  have hfull:=hupper (c+T) hTc
  have hlogs:=prefix_log_shift T c H hH
  have hlogU:=mul_le_mul_of_nonneg_left hlogs hU
  have hpre : (∑j∈Finset.range T,a j)≤∑j∈Finset.range (c+T),a j:=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : T≤c+T)) (fun j hj hn=>ha j)
  have hlow:=hlower T (by omega : T≤N)
  have hposc : 0≤(c:ℝ)*Mcoef:=mul_nonneg (Nat.cast_nonneg c) hMcoef
  have hposu : 0≤U*(c:ℝ):=mul_nonneg hU (Nat.cast_nonneg c)
  rw [Nat.add_comm c T] at hfull he hpre
  constructor <;> nlinarith only [he,hfull,hlogU,hpre,hlow,hc0,hcB,hposc,hposu]

end GramCov.RecordMeasure
