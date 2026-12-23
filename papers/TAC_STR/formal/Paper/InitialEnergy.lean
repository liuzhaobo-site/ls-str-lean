import Paper.HardyPerturbation
import Paper.RLS

set_option autoImplicit false
namespace GramCov
open Matrix RLS
open scoped BigOperators

theorem inverse_quadratic_drop {d : ℕ} (A B P : Mat d) (hA : A.PosDef)
    (hB : B.PosDef) (hgap : (B-A-P).PosSemidef) (v : Vec d) :
    (B⁻¹ *ᵥ v) ⬝ᵥ (P *ᵥ (B⁻¹ *ᵥ v)) ≤
      v ⬝ᵥ (A⁻¹ *ᵥ v)-v ⬝ᵥ (B⁻¹ *ᵥ v) := by
  let x := A⁻¹ *ᵥ v
  let y := B⁻¹ *ᵥ v
  have ha : A *ᵥ x = v := inverse_action A v hA
  have hb : B *ᵥ y = v := inverse_action B v hB
  have hc : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ v := by
    rw [symmetric_action A x y hA, ha]
  have hq := hA.posSemidef.2 (x-y)
  simp only [star_trivial, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, ha, hc] at hq
  have hp := hgap.2 y
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hb] at hp
  change y ⬝ᵥ (P *ᵥ y) ≤ v ⬝ᵥ x-v ⬝ᵥ y
  rw [dotProduct_comm v x, dotProduct_comm v y]
  linarith

theorem projection_squared_norm {d : ℕ} (P : Mat d) (hPs : Pᵀ=P)
    (hPi : P*P=P) (x : Vec d) :
    ‖WithLp.toLp 2 (P *ᵥ x)‖^2 = x ⬝ᵥ (P *ᵥ x) := by
  have he := euclidean_inner_action (1:Mat d) (P *ᵥ x)
  rw [euclidean_operator_one, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    Matrix.one_mulVec] at he
  rw [he, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPs,
    Matrix.mulVec_mulVec, hPi, dotProduct_comm]

theorem projected_inverse_energy_step {d : ℕ} (A B P : Mat d) (hA : A.PosDef)
    (hB : B.PosDef) (hgap : (B-A-P).PosSemidef) (hPs : Pᵀ=P)
    (hPi : P*P=P) (v : Vec d) :
    ‖euclideanOperator (P*B⁻¹) (WithLp.toLp 2 v)‖^2 ≤
      v ⬝ᵥ (A⁻¹ *ᵥ v)-v ⬝ᵥ (B⁻¹ *ᵥ v) := by
  rw [euclidean_operator_apply, ← Matrix.mulVec_mulVec, projection_squared_norm P hPs hPi]
  exact inverse_quadratic_drop A B P hA hB hgap v

theorem projected_inverse_energy_partial {d : ℕ} (A : ℕ → Mat d) (P : Mat d)
    (hA : ∀ t, (A t).PosDef) (hgap : ∀ t, (A (t+1)-A t-P).PosSemidef)
    (hPs : Pᵀ=P) (hPi : P*P=P) (v : Vec d) (N : ℕ) :
    (∑ t ∈ Finset.range N, ‖euclideanOperator (P*(A (t+1))⁻¹) (WithLp.toLp 2 v)‖^2) ≤
      v ⬝ᵥ ((A 0)⁻¹ *ᵥ v)-v ⬝ᵥ ((A N)⁻¹ *ᵥ v) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hh := projected_inverse_energy_step (A N) (A (N+1)) P (hA N) (hA (N+1))
      (hgap N) hPs hPi v
    linarith

theorem projected_initial_energy {d : ℕ} (A : ℕ → Mat d) (P : Mat d)
    (hA : ∀ t, (A t).PosDef) (hgap : ∀ t, (A (t+1)-A t-P).PosSemidef)
    (hPs : Pᵀ=P) (hPi : P*P=P) (e : Vec d) :
    Summable (fun t : ℕ => ‖euclideanOperator (P*(A (t+1))⁻¹) (WithLp.toLp 2 (A 0 *ᵥ e))‖^2) ∧
    (∑' t : ℕ, ‖euclideanOperator (P*(A (t+1))⁻¹) (WithLp.toLp 2 (A 0 *ᵥ e))‖^2) ≤
      e ⬝ᵥ (A 0 *ᵥ e) := by
  have hi : (A 0)⁻¹ *ᵥ (A 0 *ᵥ e) = e := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hA 0).det_pos.ne'),
      Matrix.one_mulVec]
  have hb (N : ℕ) : (∑ t ∈ Finset.range N,
      ‖euclideanOperator (P*(A (t+1))⁻¹) (WithLp.toLp 2 (A 0 *ᵥ e))‖^2) ≤
      e ⬝ᵥ (A 0 *ᵥ e) := by
    have hh := projected_inverse_energy_partial A P hA hgap hPs hPi (A 0 *ᵥ e) N
    rw [hi, dotProduct_comm (A 0 *ᵥ e) e] at hh
    have hpos := (hA N).inv.posSemidef.2 (A 0 *ᵥ e)
    simp only [star_trivial] at hpos
    linarith
  have hs := summable_of_sum_range_le (fun t => sq_nonneg
    ‖euclideanOperator (P*(A (t+1))⁻¹) (WithLp.toLp 2 (A 0 *ᵥ e))‖) hb
  exact ⟨hs, hs.tsum_le_of_sum_range_le hb⟩

theorem orthogonal_projection_positive {d : ℕ} (P : Mat d) (hPs : Pᵀ=P)
    (hPi : P*P=P) : P.PosSemidef := by
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hPs
  · intro x
    simp only [star_trivial]
    rw [← projection_squared_norm P hPs hPi]
    exact sq_nonneg _

noncomputable def initialReferenceEnvelope {d : ℕ} (M₀ P : Mat d) (r : ℕ → Vec d)
    (t : ℕ) : Mat d := M₀+(t:ℝ) • P+∑ j ∈ Finset.range t, vecMulVec (r j) (r j)

theorem initial_reference_envelope_positive {d : ℕ} (M₀ P : Mat d) (r : ℕ → Vec d)
    (hM : M₀.PosDef) (hPs : Pᵀ=P) (hPi : P*P=P) (t : ℕ) :
    (initialReferenceEnvelope M₀ P r t).PosDef := by
  exact (hM.add_posSemidef ((orthogonal_projection_positive P hPs hPi).smul (Nat.cast_nonneg t))).add_posSemidef
    (reference_sum_positive r t)

theorem initial_reference_envelope_increment {d : ℕ} (M₀ P : Mat d) (r : ℕ → Vec d)
    (t : ℕ) :
    initialReferenceEnvelope M₀ P r (t+1)-initialReferenceEnvelope M₀ P r t-P =
      vecMulVec (r t) (r t) := by
  simp only [initialReferenceEnvelope, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  abel

theorem actual_reference_initial_energy {d : ℕ} (M₀ P : Mat d) (r : ℕ → Vec d)
    (hM : M₀.PosDef) (hPs : Pᵀ=P) (hPi : P*P=P) (e : Vec d) :
    Summable (fun t : ℕ => ‖euclideanOperator (P*(initialReferenceEnvelope M₀ P r (t+1))⁻¹)
      (WithLp.toLp 2 (M₀ *ᵥ e))‖^2) ∧
    (∑' t : ℕ, ‖euclideanOperator (P*(initialReferenceEnvelope M₀ P r (t+1))⁻¹)
      (WithLp.toLp 2 (M₀ *ᵥ e))‖^2) ≤ e ⬝ᵥ (M₀ *ᵥ e) := by
  have hh := projected_initial_energy (initialReferenceEnvelope M₀ P r) P
    (initial_reference_envelope_positive M₀ P r hM hPs hPi)
    (fun t => by
      rw [initial_reference_envelope_increment]
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (r t)) hPs hPi e
  simpa only [initialReferenceEnvelope, Nat.cast_zero, zero_smul, zero_add,
    Finset.range_zero, Finset.sum_empty, add_zero] using hh

theorem orthogonal_projection_contraction {d : ℕ} (P : Mat d) (hPs : Pᵀ=P)
    (hPi : P*P=P) (x : Vec d) : ‖WithLp.toLp 2 (P *ᵥ x)‖^2 ≤ ‖WithLp.toLp 2 x‖^2 := by
  have hs : (1-P)ᵀ=1-P := by rw [Matrix.transpose_sub, Matrix.transpose_one, hPs]
  have hi : (1-P)*(1-P)=1-P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPi]
    abel
  have hh := (orthogonal_projection_positive (1-P) hs hi).2 x
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hh
  have he := euclidean_inner_action (1:Mat d) x
  rw [euclidean_operator_one, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    Matrix.one_mulVec] at he
  rw [projection_squared_norm P hPs hPi, he]
  linarith

theorem actual_reference_initial_energy_with_zero {d : ℕ} (M₀ P : Mat d) (r : ℕ → Vec d)
    (hM : M₀.PosDef) (hPs : Pᵀ=P) (hPi : P*P=P) (e : Vec d) (L : ℝ) (hL : 0 < L)
    (hlower : L*‖WithLp.toLp 2 e‖^2 ≤ e ⬝ᵥ (M₀ *ᵥ e)) :
    Summable (fun t : ℕ => ‖euclideanOperator (P*(initialReferenceEnvelope M₀ P r t)⁻¹)
      (WithLp.toLp 2 (M₀ *ᵥ e))‖^2) ∧
    (∑' t : ℕ, ‖euclideanOperator (P*(initialReferenceEnvelope M₀ P r t)⁻¹)
      (WithLp.toLp 2 (M₀ *ᵥ e))‖^2) ≤ (1+1/L)*(e ⬝ᵥ (M₀ *ᵥ e)) := by
  let f := fun t : ℕ => ‖euclideanOperator (P*(initialReferenceEnvelope M₀ P r t)⁻¹)
    (WithLp.toLp 2 (M₀ *ᵥ e))‖^2
  have hh := actual_reference_initial_energy M₀ P r hM hPs hPi e
  have hs : Summable f := (summable_nat_add_iff 1).mp (by simpa only [Nat.add_comm] using hh.1)
  refine ⟨hs, ?_⟩
  have hzero : f 0 = ‖WithLp.toLp 2 (P *ᵥ e)‖^2 := by
    dsimp [f, initialReferenceEnvelope]
    simp only [Nat.cast_zero, zero_smul, add_zero, Finset.range_zero, Finset.sum_empty]
    rw [euclidean_operator_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec e M₀⁻¹ M₀,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne'), Matrix.one_mulVec]
  have hz : f 0 ≤ (e ⬝ᵥ (M₀ *ᵥ e))/L := by
    rw [hzero]
    exact (orthogonal_projection_contraction P hPs hPi e).trans ((le_div_iff₀ hL).mpr (by nlinarith [hlower]))
  have he := hs.sum_add_tsum_nat_add 1
  simp only [Finset.range_one, Finset.sum_singleton] at he
  change (∑' t : ℕ, f t) ≤ _
  rw [← he]
  have hb : (∑' t : ℕ, f (t+1)) ≤ e ⬝ᵥ (M₀ *ᵥ e) := hh.2
  calc
    _ ≤ (e ⬝ᵥ (M₀ *ᵥ e))/L+e ⬝ᵥ (M₀ *ᵥ e) := add_le_add hz hb
    _ = _ := by ring

end GramCov
