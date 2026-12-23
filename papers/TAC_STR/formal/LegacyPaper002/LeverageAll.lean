import LegacyPaper002.FirProfile

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology MatrixOrder
namespace Paper002.Moment.LeverageAll

theorem scalar_power_upgrade (x r a b : ℝ) (hx : 0 ≤ x) (hr : 0 < r)
    (hxr : x ≤ r) (hb : 0 < b) (hba : b ≤ a) :
    x^a ≤ r^(a-b)*x^b := by
  by_cases hx0 : x=0
  · subst x
    simp [Real.zero_rpow (by linarith : a≠0), Real.zero_rpow hb.ne']
  · have hxp : 0<x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hp := Real.rpow_le_rpow hx hxr (sub_nonneg.mpr hba)
    calc
      x^a = x^(a-b)*x^b := by rw [←Real.rpow_add hxp];congr 1;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hx b)

theorem leverage_nonnegative {d : ℕ} (A H : Mat d) (hA : A.PosDef)
    (hH : H.PosSemidef) : 0 ≤ trace (A⁻¹*H) := by
  have h := trace_power_quadratic_mono A⁻¹ hA.inv 1 0 H
    (fun x => by simpa only [zero_mulVec,dotProduct_zero,star_trivial] using hH.2 x)
  simpa only [spectral_power_one _ hA.inv.1,Matrix.mul_zero,Matrix.trace_zero] using h

theorem fractional_leverage_bound {d : ℕ} (A₀ : Mat d) (h₀ : A₀.PosDef)
    (H : ℕ → Mat d) (hH : ∀ j, (H j).PosSemidef)
    (L D b : ℝ) (hD : 0<D) (hDL : D≤L) (hb : 1<b) (hb2 : b<2)
    (hlower : ∀ x : Vec d, L*coordinateSquare x ≤ x ⬝ᵥ (A₀ *ᵥ x))
    (htrace : ∀ j,trace (H j)≤D) :
    (∑' j : ℕ, ENNReal.ofReal (trace ((informationPrefix A₀ H j)⁻¹*H j)^b)) ≤
      ENNReal.ofReal ((2/(b-1)*d)*(D/L)^(b-1)) := by
  have hL := hD.trans_le hDL
  have hh := fir_leverage_summability A₀ h₀ H hH L D b hD hDL hb hb2 hlower htrace
  have ht := inverse_spectral_trace_bound A₀ h₀ L (b-1) hL (by linarith) hlower
  have hc : 0≤2*D^(b-1)/(b-1) :=
    div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hD.le _)) (sub_pos.mpr hb).le
  have hr := mul_le_mul_of_nonneg_left ht hc
  apply hh.trans
  apply ENNReal.ofReal_le_ofReal
  apply hr.trans_eq
  rw [Real.div_rpow hD.le hL.le,Real.rpow_neg hL.le]
  ring

theorem higher_leverage_bound {d : ℕ} (A₀ : Mat d) (h₀ : A₀.PosDef)
    (H : ℕ → Mat d) (hH : ∀ j, (H j).PosSemidef)
    (L D a b : ℝ) (hD : 0<D) (hDL : D≤L) (hb : 1<b) (hb2 : b<2) (hba : b≤a)
    (hlower : ∀ x : Vec d, L*coordinateSquare x ≤ x ⬝ᵥ (A₀ *ᵥ x))
    (htrace : ∀ j,trace (H j)≤D) :
    (∑' j : ℕ, ENNReal.ofReal (trace ((informationPrefix A₀ H j)⁻¹*H j)^a)) ≤
      ENNReal.ofReal ((2/(b-1)*d)*(D/L)^(a-1)) := by
  let ell := fun j => trace ((informationPrefix A₀ H j)⁻¹*H j)
  have hL : 0<L := hD.trans_le hDL
  have hr : 0<D/L := div_pos hD hL
  have hA (j : ℕ) : (informationPrefix A₀ H j).PosDef :=
    information_prefix_positive A₀ h₀ H hH j
  have he0 (j : ℕ) : 0≤ell j := leverage_nonnegative _ _ (hA j) (hH j)
  have he1 (j : ℕ) : ell j≤D/L := by
    apply (trace_inverse_bound _ _ (hA j) (hH j) L hL ?_).trans
      (div_le_div_of_nonneg_right (htrace j) hL.le)
    intro x
    rw [information_prefix_quadratic]
    exact (hlower x).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => by
      simpa only [star_trivial] using (hH i).2 x)))
  have hp (j : ℕ) : ENNReal.ofReal (ell j^a) ≤
      ENNReal.ofReal ((D/L)^(a-b))*ENNReal.ofReal (ell j^b) := by
    rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    exact ENNReal.ofReal_le_ofReal (scalar_power_upgrade _ _ a b (he0 j) hr (he1 j) (by linarith) hba)
  have hh := ENNReal.tsum_le_tsum hp
  rw [ENNReal.tsum_mul_left] at hh
  have hbnd := fractional_leverage_bound A₀ h₀ H hH L D b hD hDL hb hb2 hlower htrace
  have hm := mul_le_mul_left' hbnd (ENNReal.ofReal ((D/L)^(a-b)))
  apply hh.trans
  apply hm.trans_eq
  rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  congr 1
  calc
    (D/L)^(a-b)*((2/(b-1)*d)*(D/L)^(b-1)) =
      (2/(b-1)*d)*((D/L)^(a-b)*(D/L)^(b-1)) := by ring
    _ = _ := by rw [←Real.rpow_add hr];congr 2;ring


theorem original_leverage_all_exponents_ennreal (d : ℕ) (a : ℝ) (ha : 1<a) :
    ∃ C : ℝ, 0≤C ∧ ∀ (A₀ : Mat d), A₀.PosDef →
      ∀ (H : ℕ → Mat d), (∀ j,(H j).PosSemidef) →
      ∀ L D : ℝ, D≤L →
      (∀ x : Vec d, L*coordinateSquare x ≤ x ⬝ᵥ (A₀ *ᵥ x)) →
      (∀ j,trace (H j)≤D) →
      (∑' j : ℕ, ENNReal.ofReal (trace ((informationPrefix A₀ H j)⁻¹*H j)^a)) ≤
        ENNReal.ofReal (C*(D/L)^(a-1)) := by
  let b := min a (3/2:ℝ)
  have hb : 1<b := lt_min ha (by norm_num)
  have hb2 : b<2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let C : ℝ := 2/(b-1)*d
  have hC : 0≤C := mul_nonneg (div_nonneg (by norm_num) (sub_pos.mpr hb).le) (Nat.cast_nonneg d)
  refine ⟨C,hC,?_⟩
  intro A₀ h₀ H hH L D hDL hlower htrace
  by_cases hD : 0<D
  · exact higher_leverage_bound A₀ h₀ H hH L D a b hD hDL hb hb2
      (min_le_left _ _) hlower htrace
  · have he (j : ℕ) : trace ((informationPrefix A₀ H j)⁻¹*H j)=0 :=
      fir_zero_trace_leverage _ _ (hH j) ((htrace j).trans (le_of_not_gt hD))
    simp only [he,Real.zero_rpow (by linarith : a≠0),ENNReal.ofReal_zero,tsum_zero]
    exact bot_le

theorem original_leverage_all_exponents (d : ℕ) (a : ℝ) (ha : 1<a) :
    ∃ C : ℝ, 0≤C ∧ ∀ (A₀ : Mat d), A₀.PosDef →
      ∀ (H : ℕ → Mat d), (∀ j,(H j).PosSemidef) →
      ∀ L D : ℝ, D≤L →
      (∀ x : Vec d, L*coordinateSquare x ≤ x ⬝ᵥ (A₀ *ᵥ x)) →
      (∀ j,trace (H j)≤D) →
      Summable (fun j : ℕ => trace ((informationPrefix A₀ H j)⁻¹*H j)^a) ∧
      (∑' j : ℕ, trace ((informationPrefix A₀ H j)⁻¹*H j)^a) ≤ C*(D/L)^(a-1) := by
  obtain ⟨C,hC,hbound⟩ := original_leverage_all_exponents_ennreal d a ha
  refine ⟨C,hC,?_⟩
  intro A₀ h₀ H hH L D hDL hlower htrace
  let ell := fun j => trace ((informationPrefix A₀ H j)⁻¹*H j)
  have hh := hbound A₀ h₀ H hH L D hDL hlower htrace
  have hn (j : ℕ) : 0≤ell j^a :=
    Real.rpow_nonneg (leverage_nonnegative _ _ (information_prefix_positive A₀ h₀ H hH j) (hH j)) a
  have ht : (∑' j : ℕ,ENNReal.ofReal (ell j^a))≠⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh
  have hs := ENNReal.summable_toReal ht
  have hs' : Summable (fun j : ℕ => ell j^a) := by
    simpa only [ENNReal.toReal_ofReal (hn _)] using hs
  refine ⟨hs',?_⟩
  have hD0 : 0≤D := (show 0≤trace (H 0) from
    Finset.sum_nonneg (fun i _ => positive_diagonal _ (hH 0) i)).trans (htrace 0)
  have hratio : 0≤D/L := by
    by_cases hD : D=0
    · simp [hD]
    · exact div_nonneg hD0 (hD0.trans hDL)
  have hR : 0≤C*(D/L)^(a-1) := mul_nonneg hC (Real.rpow_nonneg hratio _)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at hreal
  change (∑' j : ℕ, (ENNReal.ofReal (ell j^a)).toReal) ≤
    (ENNReal.ofReal (C*(D/L)^(a-1))).toReal at hreal
  simpa only [ENNReal.toReal_ofReal (hn _),ENNReal.toReal_ofReal hR] using hreal

end Paper002.Moment.LeverageAll
