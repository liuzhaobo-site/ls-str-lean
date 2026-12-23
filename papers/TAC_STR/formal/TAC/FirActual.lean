import TAC.FirFilter
import Paper.FIRGain
import LegacyPaper002.MatrixBounds

namespace TAC.FirActual
open Matrix Paper002 GramCov.FIRGain
open scoped BigOperators
variable {d : ℕ}

-- main.tex 646–655. Both regressors are compared in the same H_i.
theorem cross_gain (A M H : Mat d) (hA : A.PosDef) (hM : M.PosDef)
    (hH : H.PosSemidef) (K : ℝ) (hK : 0 ≤ K)
    (hc : ∀ x : Vec d, (1/2:ℝ)*(x ⬝ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ (M *ᵥ x))
    (u v : Vec d)
    (hu : ∀ x : Vec d, x ⬝ᵥ (vecMulVec u u *ᵥ x) ≤ K*(x ⬝ᵥ (H *ᵥ x)))
    (hv : ∀ x : Vec d, x ⬝ᵥ (vecMulVec v v *ᵥ x) ≤ K*(x ⬝ᵥ (H *ᵥ x))) :
    |u ⬝ᵥ (M⁻¹ *ᵥ v)| ≤ 2*K*trace (A⁻¹*H) := by
  have ha := frozen_leverage_bound A H hA u K hu
  have hb := frozen_leverage_bound A H hA v K hv
  have h := gain_energy_comparison A M hA hM (1/2) (by norm_num) hc v
  have hp := inverse_pairing A hA u (M⁻¹ *ᵥ v)
  have h0 : 0 ≤ (M⁻¹ *ᵥ v) ⬝ᵥ (A *ᵥ (M⁻¹ *ᵥ v)) := by
    simpa using hA.posSemidef.2 (M⁻¹ *ᵥ v)
  have ht := trace_inverse_nonnegative A H hA hH
  have hh := mul_le_mul ha (h.trans hb) (mul_nonneg (sq_nonneg _) h0) (mul_nonneg hK ht)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  nlinarith only [hh,hp]

-- main.tex 652–656. Apply to a projection scaled in the exit metric.
theorem weighted_increment (M : Mat d) (e e' v u : Vec d) (s lam δ K L R a w ε : ℝ)
    (hs : 2 < s) (hl : 0 ≤ lam) (hd : 0 ≤ δ) (hk : 0 ≤ K)  
    (hupdate : e' = e + (ε+w) • (M⁻¹ *ᵥ v))
    (hcross : |u ⬝ᵥ (M⁻¹ *ᵥ v)| ≤ 2*K*lam^(1+s/2))
    (ha : |a| * lam^(s/2) * Real.sqrt L ≤ R)
    (hw : lam * |w| ≤ δ * Real.sqrt L)
    (he : lam * |ε| ≤ δ * Real.sqrt L) :
    |a * ((e'-e) ⬝ᵥ u)| ≤ 4*K*δ*R := by
  rw [hupdate,add_sub_cancel_left,smul_dotProduct,smul_eq_mul,dotProduct_comm,abs_mul,abs_mul]
  have h := mul_le_mul_of_nonneg_left (abs_add_le ε w) hl
  have hb : lam*|ε+w| ≤ 2*δ*Real.sqrt L := by linarith
  rw [Real.rpow_add_of_nonneg hl (by norm_num) (by linarith),Real.rpow_one] at hcross
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcross (abs_nonneg _)) (abs_nonneg _)).trans ?_
  calc
    _ = (2*K*|a| *lam^(s/2)) * (lam*|ε+w|) := by ring
    _ ≤ (2*K*|a| *lam^(s/2)) * (2*δ*Real.sqrt L) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 4*K*δ*(|a| *lam^(s/2)*Real.sqrt L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

-- main.tex 649–657. Telescope at the original lag, keeping the projection fixed.
theorem lag_sum (e : ℕ → Vec d) (u : Vec d) (a C : ℝ) (k j : ℕ) (hk : k ≤ j)
    (h : ∀ i, k ≤ i → i < j → |a * ((e (i+1)-e i) ⬝ᵥ u)| ≤ C) :
    |a * ((e j-e k) ⬝ᵥ u)| ≤ (j-k:ℕ)*C := by
  induction j, hk using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have h1 := ih (fun i hi hi' => h i hi (by omega))
    rw [show e (j+1)-e k = (e j-e k)+(e (j+1)-e j) by abel,
        add_dotProduct,mul_add,show j+1-k=j-k+1 by omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (abs_add_le _ _).trans (add_le_add h1 (h j hj (by omega)))

-- main.tex 657–662. A violation would give a scalar projection violating stable inversion.
theorem exclude (B : Polynomial ℝ) (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z B ≠ 0) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
      ∀ (n : ℕ) (δ M : ℝ) (H : Mat d) (x : ℕ → Vec d), 0 < δ → 0 ≤ M →
      C*δ ≤ 1/2 → C*δ*M ≤ Real.sqrt δ/2 → H.PosDef →
      (∀ a : Vec d, a ⬝ᵥ (H *ᵥ a) = 1 →
        ∀ i ≤ n, ρ^i * |PowerSeries.coeff (n-i) ((B : PowerSeries ℝ)*
          PowerSeries.mk (fun t => a ⬝ᵥ x t))| ≤
            δ*(Real.sqrt ρ)^i*(M + |a ⬝ᵥ x n|)) →
      ∀ v : Vec d, (v ⬝ᵥ x n)^2 ≤ δ*(v ⬝ᵥ (H *ᵥ v)) := by
  obtain ⟨ρ,C,hr,hr1,hc,h⟩ := FirFilter.inverse_exit B hB
  refine ⟨ρ,C,hr,hr1,hc,?_⟩
  intro n δ M H x hd hm hs ht hp hb v
  by_cases hv : v = 0
  · simp [hv]
  let r := Real.sqrt (v ⬝ᵥ (H *ᵥ v))
  have hpos : 0 < v ⬝ᵥ (H *ᵥ v) := by simpa using hp.2 v hv
  have hrp : 0 < r := Real.sqrt_pos.mpr hpos
  have he : r^2 = v ⬝ᵥ (H *ᵥ v) := Real.sq_sqrt hpos.le
  let a := r⁻¹ • v
  have ha : a ⬝ᵥ (H *ᵥ a) = 1 := by
    simp only [a,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,← he]
    field_simp
  have hu := h (PowerSeries.mk (fun t => a ⬝ᵥ x t)) n M δ hm hd
    (by simpa using hb a ha) hs ht
  rw [PowerSeries.coeff_mk] at hu
  have hy := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,Real.sq_sqrt hd.le,show a = r⁻¹ • v from rfl,smul_dotProduct,smul_eq_mul,mul_pow,inv_pow,inv_mul_le_iff₀ (by positivity)] at hy
  rw [← he,mul_comm δ]
  exact hy

-- main.tex 86–95, 652–656. Exact post-update information form for the unmodified controller.
theorem actual_update (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (hS : s.1.2.PosDef) (hg : closedGain p q s ≠ 0) (r w : ℝ) :
    let t := closedStep p q θ s r w
    let φ := closedPhi p q s r
    t.1.1 - θ = (s.1.1 - θ) + ((φ ⬝ᵥ θ - r)+w) • (t.1.2⁻¹ *ᵥ φ) := by
  intro t φ
  have ht : t.1.2.PosDef := information_positive _ φ hS
  have hu : t.1.2 *ᵥ t.1.1 = s.1.2 *ᵥ s.1.1 + (φ ⬝ᵥ θ+w) • φ :=
    update_normal _ _ _ _ hS
  have hv : t.1.2 *ᵥ s.1.1 = s.1.2 *ᵥ s.1.1 + r • φ := by
    change informationNext s.1.2 φ *ᵥ _ = _
    rw [informationNext,add_mulVec,outer_action,show φ ⬝ᵥ s.1.1 = r from closed_ce _ _ _ _ hg]
  suffices hh : t.1.2 *ᵥ (t.1.1 - θ) = t.1.2 *ᵥ ((s.1.1 - θ) + ((φ ⬝ᵥ θ - r)+w) • (t.1.2⁻¹ *ᵥ φ)) by
    have h := congrArg (fun x => t.1.2⁻¹ *ᵥ x) hh
    simpa only [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht.det_pos.ne'),one_mulVec] using h
  rw [mulVec_sub,hu,mulVec_add,mulVec_sub,hv,mulVec_smul,inverse_action _ _ ht]
  rw [add_smul,add_smul,sub_smul]
  abel
end TAC.FirActual
