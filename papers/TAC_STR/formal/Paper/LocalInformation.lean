import Paper.CommonStability
import Paper.MatrixMaxDeterminant

set_option autoImplicit false
open Real Matrix Paper002 Paper002.Moment
open scoped BigOperators MatrixOrder Matrix.Norms.Operator
namespace GramCov.LocalEnergy

theorem information_energy_order {d : ℕ} (A : Mat d) (φ : ℕ → Vec d) (N : ℕ) :
    A≤Paper002.information A φ N ∧
      Paper002.information A φ N≤A+(∑ j ∈ Finset.range N,coordinateSquare (φ j)) • (1 : Mat d) := by
  have hp (j : ℕ) : (0 : Mat d)≤vecMulVec (φ j) (φ j) :=
    Matrix.le_iff.mpr (by simpa only [sub_zero,star_trivial] using Matrix.posSemidef_vecMulVec_self_star (φ j))
  constructor
  · simpa only [Paper002.information,add_zero] using
      add_le_add_left (Finset.sum_nonneg (fun j (_ : j∈Finset.range N) => hp j)) A
  · dsimp only [Paper002.information]
    apply add_le_add_left
    rw [Finset.sum_smul]
    exact Finset.sum_le_sum (fun j _ => GramCov.outer_product_identity_bound (φ j))

theorem information_det_energy_bound {d : ℕ} (A : Mat d) (hA : A.PosDef)
    (φ : ℕ → Vec d) (N : ℕ) (L : ℝ) (hL : 0<L) (hAL : L • (1 : Mat d)≤A) :
    (Paper002.information A φ N).det/A.det≤
      (1+(∑ j ∈ Finset.range N,coordinateSquare (φ j))/L)^d := by
  have horder := information_energy_order A φ N
  simpa only [one_mul] using GramCov.matrixmax_det_growth_bound A
    (Paper002.information A φ N) hA (Paper002.information_positive_all A φ hA N) horder.1 L 1
    (∑ j ∈ Finset.range N,coordinateSquare (φ j)) hL zero_le_one
    (Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun i _ => sq_nonneg (φ j i)))) hAL (by simpa only [one_mul] using horder.2)

theorem information_log_energy_bound {d : ℕ} (A : Mat d) (hA : A.PosDef)
    (φ : ℕ → Vec d) (N : ℕ) (L P : ℝ) (hL : 0<L) (hP : 0≤P)
    (hAL : L • (1 : Mat d)≤A) (henergy : (∑ j ∈ Finset.range N,coordinateSquare (φ j))≤P) :
    Real.log ((Paper002.information A φ N).det/A.det)≤(d : ℝ)*Real.log (1+P/L) := by
  have hdet := information_det_energy_bound A hA φ N L hL hAL
  have he0 : 0≤(∑ j ∈ Finset.range N,coordinateSquare (φ j)) :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun i _ => sq_nonneg (φ j i)))
  have hpower := pow_le_pow_left₀ (by positivity : (0 : ℝ)≤1+(∑ j ∈ Finset.range N,coordinateSquare (φ j))/L)
    (add_le_add_left (div_le_div_of_nonneg_right henergy hL.le) 1) d
  have hp : 0<(Paper002.information A φ N).det/A.det :=
    div_pos (Paper002.information_positive_all A φ hA N).det_pos hA.det_pos
  have h := Real.log_le_log hp (hdet.trans hpower)
  simpa only [Real.log_pow] using h

theorem initial_clock_comparison (L H t : ℝ) (hL : 0<L) (hH : L≤H) (ht : 0≤t) :
    1+t/L≤(H/L)*(1+t/H) := by
  have hH0 : 0<H := hL.trans_le hH
  have he : (H/L)*(1+t/H)=(H+t)/L := by field_simp
  rw [he]
  apply (le_div_iff₀ hL).mpr
  have he' : (1+t/L)*L=L+t := by field_simp
  rw [he']
  linarith

theorem local_information_log_clock (C D L H t : ℝ)
    (hC : 0≤C) (hD : 0≤D) (hL : 1≤L) (hH : L≤H) (ht : 0≤t) :
    Real.log (1+C*(D+t)/L)≤Real.log (1+C)+D+Real.log (H/L)+Real.log (1+t/H) := by
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hH0 : 0<H := hL0.trans_le hH
  have hratio : 1≤H/L := (le_div_iff₀ hL0).mpr (by simpa using hH)
  have hDdiv : D/L≤D := (div_le_iff₀ hL0).mpr (by nlinarith)
  have hbase : 1+C*(D+t)/L≤(1+C)*(1+D)*(1+t/L) := by
    have hCD := mul_le_mul_of_nonneg_left hDdiv hC
    have hDt : 0≤D*(t/L) := mul_nonneg hD (div_nonneg ht hL0.le)
    have hCDt : 0≤C*(D*(t/L)) := mul_nonneg hC hDt
    have htL : 0≤t/L := div_nonneg ht hL0.le
    have he : C*(D+t)/L=C*(D/L)+C*(t/L) := by ring
    rw [he]
    nlinarith
  have hclock := initial_clock_comparison L H t hL0 hH ht
  have hprod := mul_le_mul_of_nonneg_left hclock
    (mul_nonneg (by positivity : 0≤1+C) (by positivity : 0≤1+D))
  have hlog := Real.log_le_log (by positivity : 0<1+C*(D+t)/L) (hbase.trans hprod)
  rw [Real.log_mul (by positivity : (1+C)*(1+D)≠0) (by positivity : (H/L)*(1+t/H)≠0),
    Real.log_mul (by positivity : 1+C≠0) (by positivity : 1+D≠0),
    Real.log_mul (by positivity : H/L≠0) (by positivity : 1+t/H≠0)] at hlog
  have hDlog : Real.log (1+D)≤D := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0<1+D)
    linarith
  linarith

end GramCov.LocalEnergy
