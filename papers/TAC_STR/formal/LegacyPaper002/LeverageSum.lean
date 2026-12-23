import LegacyPaper002.InverseTrace
import LegacyPaper002.TraceJensen

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology MatrixOrder
namespace Paper002.Moment

theorem trace_spectral_nonnegative {d : ℕ} (A : Mat d) (hA : A.PosDef) (p : ℝ) :
    0 ≤ Matrix.trace (spectralPower A p) := by
  rw [trace_spectral_power A hA.1 p]
  exact Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hA.eigenvalues_pos i).le p)

theorem leverage_power_step {d : ℕ} (A H : Mat d) (hA : A.PosDef) (hH : H.PosSemidef)
    (D a : ℝ) (hD : 0 < D) (ha : 1 < a) (ha2 : a < 2)
    (htrace : Matrix.trace H ≤ D)
    (hHA : ∀ x : Vec d, x ⬝ᵥ(H*ᵥx) ≤ x ⬝ᵥ(A*ᵥx)) :
    Matrix.trace (A⁻¹*H)^a ≤ (2*D^(a-1)/(a-1))*
      (Matrix.trace (spectralPower A⁻¹ (a-1))-Matrix.trace (spectralPower (A+H)⁻¹ (a-1))) := by
  have hJ := trace_power_jensen A⁻¹ H hA.inv hH D a hD htrace ha.le
  have hT := trace_concavity_inverse_gap A H hA hH hHA (a-1) (by linarith) (by linarith)
  rw [sub_add_cancel] at hT
  have hc : 0 ≤ 2*D^(a-1)/(a-1) := div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hD.le _)) (sub_pos.mpr ha).le
  have h := mul_le_mul_of_nonneg_left hT hc
  have he : (2*D^(a-1)/(a-1))*((a-1)/2*Matrix.trace (spectralPower A⁻¹ a*H)) =
      D^(a-1)*Matrix.trace (spectralPower A⁻¹ a*H) := by field_simp [(sub_pos.mpr ha).ne']
  rw [he] at h
  exact hJ.trans h

/-- Full original D.2, as a genuine nonnegative infinite sum. -/
theorem fir_leverage_summability {d : ℕ} (A₀ : Mat d) (h₀ : A₀.PosDef)
    (H : ℕ → Mat d) (hH : ∀ j, (H j).PosSemidef)
    (L D a : ℝ) (hD : 0 < D) (hDL : D ≤ L) (ha : 1 < a) (ha2 : a < 2)
    (hlower : ∀ x : Vec d, L*coordinateSquare x ≤ x ⬝ᵥ(A₀*ᵥx))
    (htrace : ∀ j, Matrix.trace (H j) ≤ D) :
    (∑' j : ℕ, ENNReal.ofReal (Matrix.trace ((informationPrefix A₀ H j)⁻¹*H j)^a)) ≤
      ENNReal.ofReal ((2*D^(a-1)/(a-1))*Matrix.trace (spectralPower A₀⁻¹ (a-1))) := by
  let A := informationPrefix A₀ H
  let V := fun j => Matrix.trace (spectralPower (A j)⁻¹ (a-1))
  have hA (j : ℕ) : (A j).PosDef := information_prefix_positive A₀ h₀ H hH j
  have hAlower (j : ℕ) (x : Vec d) : D*coordinateSquare x ≤ x ⬝ᵥ(A j*ᵥx) := by
    have hc : 0 ≤ coordinateSquare x := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
    have h := (mul_le_mul_of_nonneg_right hDL hc).trans (hlower x)
    rw [information_prefix_quadratic]
    exact h.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => by simpa only [star_trivial] using (hH i).2 x)))
  have hHA (j : ℕ) (x : Vec d) : x ⬝ᵥ(H j*ᵥx) ≤ x ⬝ᵥ(A j*ᵥx) :=
    (psd_quadratic_trace_bound (H j) (hH j) x).trans
      ((mul_le_mul_of_nonneg_right (htrace j) (Finset.sum_nonneg (fun i _ => sq_nonneg (x i)))).trans (hAlower j x))
  have hsucc (j : ℕ) : A (j+1)=A j+H j := by simp only [A,informationPrefix,Finset.sum_range_succ,add_assoc]
  have hstep (j : ℕ) : Matrix.trace ((A j)⁻¹*H j)^a ≤ (2*D^(a-1)/(a-1))*(V j-V (j+1)) := by
    dsimp only [V]
    rw [hsucc]
    exact leverage_power_step (A j) (H j) (hA j) (hH j) D a hD ha ha2 (htrace j) (hHA j)
  have hpref (N : ℕ) : (∑ j ∈ Finset.range N, Matrix.trace ((A j)⁻¹*H j)^a) ≤
      (2*D^(a-1)/(a-1))*V 0 := by
    have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.range N) => hstep j)
    rw [← Finset.mul_sum] at hsum
    have ht : (∑ j ∈ Finset.range N, (V j-V (j+1)))=V 0-V N := by
      clear hsum
      induction N with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ,ih];ring
    rw [ht] at hsum
    have hVN : 0 ≤ V N := trace_spectral_nonnegative _ (hA N).inv _
    exact hsum.trans (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hD.le _)) (sub_pos.mpr ha).le))
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro N
  have he : (∑ j ∈ Finset.range N, ENNReal.ofReal (Matrix.trace ((A j)⁻¹*H j)^a)) =
      ENNReal.ofReal (∑ j ∈ Finset.range N, Matrix.trace ((A j)⁻¹*H j)^a) := by
    symm
    apply ENNReal.ofReal_sum_of_nonneg
    intro j hj
    apply Real.rpow_nonneg
    have h := trace_power_quadratic_mono (A j)⁻¹ (hA j).inv 1 0 (H j)
      (fun x => by simpa only [zero_mulVec,dotProduct_zero,star_trivial] using (hH j).2 x)
    simpa only [spectral_power_one _ (hA j).inv.1,Matrix.mul_zero,Matrix.trace_zero] using h
  rw [he]
  have hp := ENNReal.ofReal_le_ofReal (hpref N)
  simpa only [V,A,informationPrefix,Finset.range_zero,Finset.sum_empty,add_zero] using hp

theorem fir_leverage_real_sum {d : ℕ} (A₀ : Mat d) (h₀ : A₀.PosDef)
    (H : ℕ → Mat d) (hH : ∀ j, (H j).PosSemidef)
    (L D a : ℝ) (hD : 0 < D) (hDL : D ≤ L) (ha : 1 < a) (ha2 : a < 2)
    (hlower : ∀ x : Vec d, L*coordinateSquare x ≤ x ⬝ᵥ(A₀*ᵥx))
    (htrace : ∀ j, Matrix.trace (H j) ≤ D) :
    Summable (fun j => Matrix.trace ((informationPrefix A₀ H j)⁻¹*H j)^a) ∧
      (∑' j : ℕ, Matrix.trace ((informationPrefix A₀ H j)⁻¹*H j)^a) ≤
        (2*D^(a-1)/(a-1))*Matrix.trace (spectralPower A₀⁻¹ (a-1)) := by
  have h := fir_leverage_summability A₀ h₀ H hH L D a hD hDL ha ha2 hlower htrace
  have hn (j : ℕ) : 0 ≤ Matrix.trace ((informationPrefix A₀ H j)⁻¹*H j)^a := by
    apply Real.rpow_nonneg
    have hA := information_prefix_positive A₀ h₀ H hH j
    have ht := trace_power_quadratic_mono _ hA.inv 1 0 (H j)
      (fun x => by simpa only [zero_mulVec,dotProduct_zero,star_trivial] using (hH j).2 x)
    simpa only [spectral_power_one _ hA.inv.1,Matrix.mul_zero,Matrix.trace_zero] using ht
  have hfinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hs := ENNReal.summable_toReal hfinite
  have hsreal : Summable (fun j => Matrix.trace ((informationPrefix A₀ H j)⁻¹*H j)^a) := by
    simpa only [ENNReal.toReal_ofReal (hn _)] using hs
  refine ⟨hsreal,?_⟩
  have hb : 0 ≤ (2*D^(a-1)/(a-1))*Matrix.trace (spectralPower A₀⁻¹ (a-1)) :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hD.le _)) (by linarith))
      (trace_spectral_nonnegative A₀⁻¹ h₀.inv (a-1))
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at hh
  simpa only [ENNReal.toReal_ofReal (hn _),ENNReal.toReal_ofReal hb] using hh

end Paper002.Moment
