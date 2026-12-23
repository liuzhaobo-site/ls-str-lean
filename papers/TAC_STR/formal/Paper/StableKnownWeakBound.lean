import Paper.BurstWeakLagBounds
import LegacyPaper002.CompanionNorm
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Matrix Polynomial PowerSeries MeasureTheory Paper002 Paper002.Moment
open scoped BigOperators Topology
namespace GramCov.RecordMeasure
open GramCov.SourceWeak Paper002.Moment.BurstWindow

-- Actual coefficient convolution with the original finite input; no future-history reset.
theorem summable_inverse_coefficient_uniform (c f : ℕ→ℝ)
    (hc : Summable (fun n=>|c n|)) (M : ℝ) (hM : 0≤M)
    (hf : ∀n,|f n|≤M) (n : ℕ) :
    |PowerSeries.coeff n (PowerSeries.mk c*PowerSeries.mk f)|≤M*(∑'j : ℕ,|c j|) := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]
  calc
    _≤∑j∈Finset.range (n+1),|c j*f (n-j)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑j∈Finset.range (n+1),M*|c j|:=by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hf (n-j)) (abs_nonneg _)
    _=M*(∑j∈Finset.range (n+1),|c j|):=(Finset.mul_sum _ _ _).symm
    _≤_:=mul_le_mul_of_nonneg_left (hc.sum_le_tsum _ (fun _ _=>abs_nonneg _)) hM

-- main.tex1041–1048 and A.2: exact same initially-known qd, all-time bound including true negative weak lags.
theorem initial_known_weak_lags_uniform (D : ℝ[X]) (c : ℕ→ℝ)
    (hc : Summable (fun n=>|c n|)) (k : ℕ) (hdk : D.natDegree≤k)
    (q r : ℤ→ℝ) (Y : ℝ) (hY : 0≤Y) (hr : ∀n : ℕ,|r (n:ℤ)|≤Y) :
    let I:=‖WithLp.toLp 2 (weakEndState q 0 k)‖
    let S:=∑j∈Finset.range (D.natDegree+1),|D.coeff j|
    let B:=I+(Y+S*I)*(∑'j : ℕ,|c j|)
    ∀t : ℕ,‖WithLp.toLp 2 (fun i : Fin (k+1)=>initialKnownWeakSignal D c q r ((t:ℤ)-(i:ℤ)))‖≤
      (k+1:ℕ)*B := by
  classical
  dsimp only
  let I:=‖WithLp.toLp 2 (weakEndState q 0 k)‖
  let S:=∑j∈Finset.range (D.natDegree+1),|D.coeff j|
  let C:=∑'j : ℕ,|c j|
  have hI : 0≤I:=norm_nonneg _
  have hS : 0≤S:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have hC : 0≤C:=tsum_nonneg (fun _=>abs_nonneg _)
  have hh (n : ℕ) : |(initialHistoryPolynomial D q).coeff n|≤S*I := by
    apply finite_initial_history_coefficient_bound D q I hI
    intro i
    have hi : i.val<k:=lt_of_lt_of_le i.isLt hdk
    have hb:=PiLp.norm_apply_le (WithLp.toLp 2 (weakEndState q 0 k)) ⟨i.val,hi⟩
    simpa only [weakEndState,PiLp.toLp_apply,Real.norm_eq_abs,zero_sub] using hb
  have hf (n : ℕ) : |r (n:ℤ)-(initialHistoryPolynomial D q).coeff n|≤Y+S*I :=
    (abs_sub _ _).trans (add_le_add (hr n) (hh n))
  have hfuture (n : ℕ) : |initialKnownWeakSignal D c q r (n:ℤ)|≤(Y+S*I)*C := by
    have hs : PowerSeries.mk (fun n : ℕ=>r (n:ℤ)-(initialHistoryPolynomial D q).coeff n)=
        PowerSeries.mk (fun n : ℕ=>r (n:ℤ))-(initialHistoryPolynomial D q:PowerSeries ℝ) := by
      ext j
      simp only [PowerSeries.coeff_mk,map_sub,Polynomial.coeff_coe]
    have hb:=summable_inverse_coefficient_uniform c (fun n : ℕ=>r (n:ℤ)-(initialHistoryPolynomial D q).coeff n)
      hc (Y+S*I) (by positivity) hf n
    rw [hs] at hb
    simpa only [initialKnownWeakSignal,Int.natCast_nonneg,if_true,Int.toNat_natCast] using hb
  intro t
  have hlag (i : Fin (k+1)) : |initialKnownWeakSignal D c q r ((t:ℤ)-(i:ℤ))|≤I+(Y+S*I)*C := by
    by_cases hti : 0≤(t:ℤ)-(i:ℤ)
    · obtain ⟨n,hn⟩:=Int.eq_ofNat_of_zero_le hti
      rw [hn]
      exact (hfuture n).trans (le_add_of_nonneg_left hI)
    · rw [initial_known_weak_negative_history D c q r _ (by omega)]
      have hjk : i.val-t-1<k:=by have hi:=i.isLt;omega
      let j : Fin k:=⟨i.val-t-1,hjk⟩
      have he : weakEndState q 0 k j=q ((t:ℤ)-(i:ℤ)) := by
        simp only [weakEndState,zero_sub,j]
        congr 1
        omega
      have hb:=PiLp.norm_apply_le (WithLp.toLp 2 (weakEndState q 0 k)) j
      have hab : |q ((t:ℤ)-(i:ℤ))|≤I := by
        simpa only [PiLp.toLp_apply,Real.norm_eq_abs,he] using hb
      exact hab.trans (le_add_of_nonneg_right (by positivity))
  calc
    _≤∑i : Fin (k+1),|initialKnownWeakSignal D c q r ((t:ℤ)-(i:ℤ))|:=
      Paper002.Moment.euclidean_norm_le_coordinate_abs _
    _≤∑_i : Fin (k+1),(I+(Y+S*I)*C):=Finset.sum_le_sum (fun i _=>hlag i)
    _=_:=by simp only [I,S,C,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end GramCov.RecordMeasure
