import Paper.GramInverse
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
namespace GramCov.FIRGain
open Matrix RLS
open scoped BigOperators

theorem inverse_pairing {d : ℕ} (A : Mat d) (hA : A.PosDef) (x y : Vec d) :
    (x ⬝ᵥ y)^2 ≤ (x ⬝ᵥ (A⁻¹ *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) := by
  have h := semidefinite_cauchy A hA.posSemidef (A⁻¹ *ᵥ x) y
  rw [symmetric_action A _ y hA, inverse_action A x hA] at h
  simpa only [dotProduct_comm] using h

theorem profile_quadratic {d : ℕ} (A H : Mat d) (hA : A.PosDef)
    (hH : H.PosSemidef) (x : Vec d) :
    x ⬝ᵥ (H *ᵥ x) ≤ trace (A⁻¹ * H) * (x ⬝ᵥ (A *ᵥ x)) := by
  have h := trace_quadratic_mono H (vecMulVec x x)
    ((x ⬝ᵥ (A *ᵥ x)) • A⁻¹) hH (fun v => by
      have hp := inverse_pairing A hA v x
      rw [dotProduct_comm v x] at hp
      rw [outer_action,dotProduct_smul,dotProduct_comm v x]
      simp only [smul_eq_mul,Matrix.smul_mulVec,dotProduct_smul]
      nlinarith)
  rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,Matrix.mul_smul,
      Matrix.trace_smul,smul_eq_mul,Matrix.trace_mul_comm H A⁻¹] at h
  simpa only [dotProduct_comm,mul_comm] using h

theorem gain_energy_comparison {d : ℕ} (A S : Mat d) (hA : A.PosDef)
    (hS : S.PosDef) (c : ℝ) (hc : 0 < c)
    (hcomp : ∀ x : Vec d, c*(x ⬝ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ (S *ᵥ x))
    (φ : Vec d) :
    c^2 * ((S⁻¹ *ᵥ φ) ⬝ᵥ (A *ᵥ (S⁻¹ *ᵥ φ))) ≤ φ ⬝ᵥ (A⁻¹ *ᵥ φ) := by
  let k := S⁻¹ *ᵥ φ
  let a := k ⬝ᵥ (A *ᵥ k)
  have ha : 0 ≤ a := by simpa only [a,star_trivial] using hA.posSemidef.2 k
  have hp := inverse_pairing A hA φ k
  have hs := hcomp k
  change c*a ≤ k ⬝ᵥ (S *ᵥ (S⁻¹ *ᵥ φ)) at hs
  rw [inverse_action S φ hS,dotProduct_comm k φ] at hs
  have hsq := pow_le_pow_left₀ (mul_nonneg hc.le ha) hs 2
  have hab : a*(c^2*a-φ ⬝ᵥ (A⁻¹ *ᵥ φ)) ≤ 0 := by
    change (φ ⬝ᵥ k)^2 ≤ (φ ⬝ᵥ (A⁻¹ *ᵥ φ))*a at hp
    nlinarith [hsq]
  by_cases ha0 : a=0
  · change c^2*a ≤ _
    rw [ha0,mul_zero]
    simpa only [star_trivial] using hA.inv.posSemidef.2 φ
  · change c^2*a ≤ _
    by_contra hb
    exact not_lt_of_ge hab (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0))
      (sub_pos.mpr (lt_of_not_ge hb)))

theorem trace_inverse_nonnegative {d : ℕ} (A H : Mat d)
    (hA : A.PosDef) (hH : H.PosSemidef) : 0 ≤ trace (A⁻¹*H) := by
  have h := trace_quadratic_mono H 0 A⁻¹ hH
    (fun x => by simpa only [Matrix.zero_mulVec,dotProduct_zero,star_trivial]
      using hA.inv.posSemidef.2 x)
  simpa only [Matrix.mul_zero,Matrix.trace_zero,Matrix.trace_mul_comm H A⁻¹] using h

theorem actual_gain_profile_bound {d : ℕ} (A H S : Mat d)
    (hA : A.PosDef) (hH : H.PosSemidef) (hS : S.PosDef) (c : ℝ) (hc : 0 < c)
    (hcomp : ∀ x : Vec d, c*(x ⬝ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ (S *ᵥ x))
    (φ : Vec d) :
    c^2 * (((informationNext S φ)⁻¹ *ᵥ φ) ⬝ᵥ
      (H *ᵥ ((informationNext S φ)⁻¹ *ᵥ φ))) ≤
      trace (A⁻¹*H)*(φ ⬝ᵥ (A⁻¹ *ᵥ φ)) := by
  have hl := trace_inverse_nonnegative A H hA hH
  have hb := gain_energy_comparison A (informationNext S φ) hA
    (information_positive S φ hS) c hc (fun x => (hcomp x).trans (by
      rw [informationNext,Matrix.add_mulVec,dotProduct_add]
      exact le_add_of_nonneg_right (by
        simpa only [star_trivial,outer_action,dotProduct_smul,dotProduct_comm x φ,smul_eq_mul,pow_two]
          using sq_nonneg (φ ⬝ᵥ x)))) φ
  have hp := profile_quadratic A H hA hH ((informationNext S φ)⁻¹ *ᵥ φ)
  calc
    _ ≤ c^2*(trace (A⁻¹*H)*(((informationNext S φ)⁻¹ *ᵥ φ) ⬝ᵥ
      (A *ᵥ ((informationNext S φ)⁻¹ *ᵥ φ)))) :=
      mul_le_mul_of_nonneg_left hp (sq_nonneg c)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hb hl]


theorem inverse_quadratic_lower_bound {d : ℕ} (A : Mat d) (hA : A.PosDef)
    (L : ℝ) (hL : 0 < L)
    (hlower : ∀ x : Vec d, L*(∑ i, x i^2) ≤ x ⬝ᵥ (A *ᵥ x))
    (e : Vec d) : e ⬝ᵥ (A⁻¹ *ᵥ e) ≤ (∑ i, e i^2)/L := by
  let x := A⁻¹ *ᵥ e
  let q := e ⬝ᵥ x
  have hq : 0 ≤ q := by
    simpa only [q,x,star_trivial] using hA.inv.posSemidef.2 e
  have hl := hlower x
  have hAx : A *ᵥ x = e := inverse_action A e hA
  rw [hAx,dotProduct_comm x e] at hl
  have he : 0 ≤ ∑ i, e i^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ e x
  change q^2 ≤ (∑ i, e i^2)*(∑ i, x i^2) at hh
  change L*(∑ i, x i^2) ≤ q at hl
  apply (le_div_iff₀ hL).mpr
  change q*L ≤ _
  by_cases hq0 : q=0
  · simp only [hq0,zero_mul];exact he
  · have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    have hm := mul_le_mul_of_nonneg_left hh hL.le
    have hn := mul_le_mul_of_nonneg_left hl he
    nlinarith

theorem frozen_leverage_bound {d : ℕ} (A H : Mat d) (hA : A.PosDef)
    (f : Vec d) (K : ℝ)
    (hf : ∀ x : Vec d, x ⬝ᵥ (vecMulVec f f *ᵥ x) ≤ K*(x ⬝ᵥ (H *ᵥ x))) :
    f ⬝ᵥ (A⁻¹ *ᵥ f) ≤ K*trace (A⁻¹*H) := by
  have h := trace_quadratic_mono A⁻¹ (vecMulVec f f) (K • H)
    hA.inv.posSemidef (fun x => by
      simpa only [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul] using hf x)
  simpa only [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,Matrix.mul_smul,
    Matrix.trace_smul,smul_eq_mul,dotProduct_comm (A⁻¹ *ᵥ f) f] using h

theorem perturbed_leverage_bound {d : ℕ} (A H : Mat d) (hA : A.PosDef)
    (f e : Vec d) (K L : ℝ) (hL : 0 < L)
    (hlower : ∀ x : Vec d, L*(∑ i, x i^2) ≤ x ⬝ᵥ (A *ᵥ x))
    (hf : ∀ x : Vec d, x ⬝ᵥ (vecMulVec f f *ᵥ x) ≤ K*(x ⬝ᵥ (H *ᵥ x))) :
    (f+e) ⬝ᵥ (A⁻¹ *ᵥ (f+e)) ≤ 2*K*trace (A⁻¹*H)+2*(∑ i,e i^2)/L := by
  have hp := hA.inv.posSemidef.2 (f-e)
  simp only [star_trivial,Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub] at hp
  rw [symmetric_action A⁻¹ e f hA.inv] at hp
  have hfq := frozen_leverage_bound A H hA f K hf
  have heq := inverse_quadratic_lower_bound A hA L hL hlower e
  simp only [Matrix.mulVec_add,add_dotProduct,dotProduct_add]
  rw [symmetric_action A⁻¹ e f hA.inv]
  simp only [div_eq_mul_inv] at heq ⊢
  nlinarith

theorem double_leverage_linearization (g c G W lev L E : ℝ)
    (hc : 0 < c) (hG : 0 ≤ G) (hW : 0 ≤ W) (hlev : 0 ≤ lev)
    (hL : 0 < L) (hE : 0 ≤ E)
    (hb : c^2*g^2 ≤ G*lev*(2*W*lev+2*E^2/L)) :
    g ≤ (Real.sqrt (2*G*W)+Real.sqrt (2*G))/c*(lev+Real.sqrt (lev/L)*E) := by
  let a := Real.sqrt (2*G*W)*lev
  let b := Real.sqrt (2*G)*Real.sqrt (lev/L)*E
  have ha : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) hlev
  have hbn : 0 ≤ b := by dsimp [b];positivity
  have hasq : a^2=2*G*W*lev^2 := by
    dsimp [a]
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hbsq : b^2=2*G*(lev/L)*E^2 := by
    dsimp [b]
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (div_nonneg hlev hL.le)]
  have hcg : c*g ≤ a+b := by
    apply le_of_sq_le_sq _ (add_nonneg ha hbn)
    have hab : 0 ≤ a*b := mul_nonneg ha hbn
    simp only [div_eq_mul_inv] at hb hbsq
    nlinarith
  have hsmall : g ≤ (a+b)/c := (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hcg)
  apply hsmall.trans
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right hc).mpr
  dsimp [a,b]
  have hp : 0 ≤ Real.sqrt (2*G)*lev := mul_nonneg (Real.sqrt_nonneg _) hlev
  have hq : 0 ≤ Real.sqrt (2*G*W)*Real.sqrt (lev/L)*E := by positivity
  nlinarith


theorem actual_gain_sqrt_bound {d : ℕ} (A H S : Mat d)
    (hA : A.PosDef) (hH : H.PosSemidef) (hS : S.PosDef)
    (c K L : ℝ) (hc : 0 < c) (hK : 0 ≤ K) (hL : 0 < L)
    (hcomp : ∀ x : Vec d, c*(x ⬝ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ (S *ᵥ x))
    (hlower : ∀ x : Vec d, L*(∑ i, x i^2) ≤ x ⬝ᵥ (A *ᵥ x))
    (f e : Vec d)
    (hf : ∀ x : Vec d, x ⬝ᵥ (vecMulVec f f *ᵥ x) ≤ K*(x ⬝ᵥ (H *ᵥ x))) :
    let ell := trace (A⁻¹*H)
    let gain := (informationNext S (f+e))⁻¹ *ᵥ (f+e)
    Real.sqrt (gain ⬝ᵥ (H *ᵥ gain)) ≤
      (Real.sqrt (2*K)+Real.sqrt 2)/c *
        (ell+Real.sqrt (ell/L)*‖WithLp.toLp 2 e‖) := by
  intro ell gain
  have hell : 0 ≤ ell := trace_inverse_nonnegative A H hA hH
  have hgain : 0 ≤ gain ⬝ᵥ (H *ᵥ gain) := by
    simpa only [star_trivial] using hH.2 gain
  have he : ‖WithLp.toLp 2 e‖^2 = ∑ i,e i^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 e : EuclideanSpace ℝ (Fin d)))
  have hb := actual_gain_profile_bound A H S hA hH hS c hc hcomp (f+e)
  have hp := perturbed_leverage_bound A H hA f e K L hL hlower hf
  have hscalar : c^2*(Real.sqrt (gain ⬝ᵥ (H *ᵥ gain)))^2 ≤
      1*ell*(2*K*ell+2*‖WithLp.toLp 2 e‖^2/L) := by
    rw [Real.sq_sqrt hgain,he]
    simpa only [one_mul] using hb.trans (mul_le_mul_of_nonneg_left hp hell)
  have hlin := double_leverage_linearization (Real.sqrt (gain ⬝ᵥ (H *ᵥ gain)))
    c 1 K ell L ‖WithLp.toLp 2 e‖ hc (by norm_num) hK hell hL
    (norm_nonneg _) hscalar
  simpa only [mul_one] using hlin

end GramCov.FIRGain
