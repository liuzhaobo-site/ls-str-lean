import Paper.B2StableInverse
open Polynomial GramCov.SourceWeak
namespace TAC.FirFilter
-- main.tex 637–662. Apply to each scalar projection of d in the exit metric.
theorem inverse_exit (B : ℝ[X]) (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z B ≠ 0) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
      ∀ (D : PowerSeries ℝ) (n : ℕ) (M δ : ℝ), 0 ≤ M → 0 < δ →
      (∀ i ≤ n, ρ^i * |PowerSeries.coeff (n-i) ((B : PowerSeries ℝ)*D)| ≤
        δ * (Real.sqrt ρ)^i * (M + |PowerSeries.coeff n D|)) →
      C*δ ≤ 1/2 → C*δ*M ≤ Real.sqrt δ/2 →
      |PowerSeries.coeff n D| ≤ Real.sqrt δ := by
  obtain ⟨c,_,_,⟨ρ,K,hρ,hρ1,hK,hc⟩,hinv⟩ := minimum_phase_causal_inverse B hB
  have hr : Real.sqrt ρ < 1 := by simpa using Real.sqrt_lt_sqrt hρ.le hρ1
  let C := K * (1 - Real.sqrt ρ)⁻¹
  have hC : 0 < C := mul_pos hK (inv_pos.mpr (sub_pos.mpr hr))
  refine ⟨ρ,C,hρ,hρ1,hC,?_⟩
  intro D n M δ hM hδ hb hs ht
  let E := (B : PowerSeries ℝ)*D
  let R := M + |PowerSeries.coeff n D|
  have hR : 0 ≤ R := add_nonneg hM (abs_nonneg _)
  have he : PowerSeries.mk c * E = D := by
    unfold E
    rw [← mul_assoc,mul_comm (PowerSeries.mk c),hinv,one_mul]
  have h : |PowerSeries.coeff n D| ≤ C*δ*R := by
    calc
      _ = |PowerSeries.coeff n (PowerSeries.mk c * E)| := by rw [he]
      _ ≤ ∑ i ∈ Finset.range (n+1), |c i * PowerSeries.coeff (n-i) E| := by
        rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp only [PowerSeries.coeff_mk]
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (n+1), (Real.sqrt ρ)^i * (K*δ*R) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)).trans ?_
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left (hb i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) hK.le).trans
          (by unfold R; exact le_of_eq (by ring))
      _ ≤ C*δ*R := by
        rw [← Finset.sum_mul]
        have hh := hasSum_geometric_of_lt_one (Real.sqrt_nonneg ρ) hr
        have hg := hh.summable.sum_le_tsum
          (Finset.range (n+1)) (fun i _ => pow_nonneg (Real.sqrt_nonneg _) i)
        rw [hh.tsum_eq] at hg
        exact (mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ K*δ*R)).trans
          (by unfold C; exact le_of_eq (by ring))
  unfold R at h
  linarith [mul_le_mul_of_nonneg_right hs (abs_nonneg (PowerSeries.coeff n D))]
end TAC.FirFilter
