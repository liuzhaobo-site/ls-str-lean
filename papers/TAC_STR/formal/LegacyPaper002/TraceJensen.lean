import LegacyPaper002.TracePowers

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology MatrixOrder
namespace Paper002.Moment

theorem weighted_power_budget {ι : Type*} [Fintype ι] (w x : ι → ℝ) (D a : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) (hD : 0 < D)
    (hbudget : ∑ i, w i ≤ D) (ha : 1 ≤ a) :
    (∑ i, w i*x i)^a ≤ D^(a-1)*(∑ i, w i*(x i)^a) := by
  have hsum : ∑ i, w i/D ≤ 1 := by rw [← Finset.sum_div];exact (div_le_one hD).mpr hbudget
  have h := (convexOn_rpow ha).map_add_sum_le (t := Finset.univ) (w := fun i => w i/D)
    (p := x) (v := 1-∑ i, w i/D) (q := (0:ℝ))
    (fun i _ => div_nonneg (hw i) hD.le) (by ring) (fun i _ => hx i)
    (sub_nonneg.mpr hsum) (by norm_num)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.zero_rpow (by linarith : a ≠ 0)] at h
  have he (f : ι → ℝ) : (∑ i, (w i/D)*f i)=(∑ i, w i*f i)/D := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he x,he (fun i => x i^a)] at h
  have hnum : 0 ≤ ∑ i, w i*x i := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hx i))
  rw [Real.div_rpow hnum hD.le] at h
  have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hD a)).mp h
  rw [Real.rpow_sub_one hD.ne' a]
  convert hh using 1 <;> ring

theorem trace_power_jensen {d : ℕ} (P H : Mat d) (hP : P.PosDef) (hH : H.PosSemidef)
    (D a : ℝ) (hD : 0 < D) (hbudget : Matrix.trace H ≤ D) (ha : 1 ≤ a) :
    Matrix.trace (P*H)^a ≤ D^(a-1)*Matrix.trace (spectralPower P a*H) := by
  let U := (hP.1.eigenvectorUnitary : Mat d)
  let w := fun i => (Uᵀ*H*U) i i
  have hUH : (Uᵀ*H*U).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul_mul_same U
  have hw (i : Fin d) : 0 ≤ w i := positive_diagonal _ hUH i
  have hsum : ∑ i, w i=Matrix.trace H := by
    change Matrix.trace (Uᵀ*H*U)=_
    simpa only [Matrix.transpose_transpose] using trace_orthogonal Uᵀ H (orthogonal_reverse U (eigenframe_orthogonal P hP.1))
  have h := weighted_power_budget w hP.1.eigenvalues D a hw (fun i => (hP.eigenvalues_pos i).le)
    hD (hsum ▸ hbudget) ha
  have htr (p : ℝ) : Matrix.trace (spectralPower P p*H)=∑ i, w i*(hP.1.eigenvalues i)^p := by
    rw [spectral_power_representation P hP.1 p,trace_mixed_diagonal]
    apply Finset.sum_congr rfl
    intro i hi
    exact mul_comm _ _
  rw [← htr a] at h
  have htr1 := htr 1
  rw [spectral_power_one P hP.1] at htr1
  simp only [Real.rpow_one] at htr1
  rw [← htr1] at h
  exact h

theorem psd_quadratic_trace_bound {d : ℕ} (H : Mat d) (hH : H.PosSemidef) (x : Vec d) :
    x ⬝ᵥ(H*ᵥx) ≤ Matrix.trace H*coordinateSquare x := by
  let U := (hH.1.eigenvectorUnitary : Mat d)
  let v := Uᵀ*ᵥx
  have hU := eigenframe_orthogonal H hH.1
  have ht : ∑ i, hH.1.eigenvalues i=Matrix.trace H := by
    simpa only [Real.rpow_one,spectral_power_one H hH.1] using (trace_spectral_power H hH.1 1).symm
  have heig (i : Fin d) : hH.1.eigenvalues i ≤ Matrix.trace H := by
    rw [← ht]
    exact Finset.single_le_sum (fun j _ => hH.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hnorm : coordinateSquare v=coordinateSquare x := by
    rw [coordinate_square_euclidean,coordinate_square_euclidean,orthogonal_norm Uᵀ (orthogonal_reverse U hU)]
  have he : x ⬝ᵥ(H*ᵥx)=∑ i, hH.1.eigenvalues i*(v i)^2 := by
    conv_lhs => rw [hH.1.spectral_theorem]
    change x ⬝ᵥ((U*Matrix.diagonal hH.1.eigenvalues*Uᵀ)*ᵥx)=_
    have hc := congruence_pairing Uᵀ (Matrix.diagonal hH.1.eigenvalues) x x
    rw [Matrix.transpose_transpose] at hc
    rw [hc]
    simp only [Matrix.mulVec_diagonal,dotProduct,smul_eq_mul,v]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he,← hnorm,coordinateSquare,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (heig i) (sq_nonneg _))

end Paper002.Moment
