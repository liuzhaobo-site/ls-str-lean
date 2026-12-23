import LegacyPaper002.FrozenGain
import LegacyPaper002.CommonCompanionNorm

set_option autoImplicit false
open Matrix Polynomial Set
namespace Paper002.Moment

theorem frozen_regressor_time {q : ℕ} (θ : Vec q) (r : ℕ → ℝ) (n : ℕ) (i : Fin q) :
    firKnownRegressor (Polynomial.ofFn q θ) r q n i=
      frozenScalarTime r ((n:ℤ)-(i:ℕ)) (WithLp.toLp 2 θ) := by
  by_cases hi : (i:ℕ) ≤ n
  · have hm : 0 ≤ (n:ℤ)-(i:ℕ) := by omega
    have he : ((n:ℤ)-(i:ℕ)).toNat=n-i := by omega
    simp only [firKnownRegressor,hi,ite_true,frozenScalarTime,hm,he,frozenScalar,
      parameterPolynomial,WithLp.ofLp_toLp]
  · have hm : ¬0 ≤ (n:ℤ)-(i:ℕ) := by omega
    simp only [firKnownRegressor,hi,ite_false,frozenScalarTime,hm]

theorem frozen_regressor_variation {q : ℕ} (b θ θ' K : Vec (q+1)) (δ v : ℝ)
    (r : ℕ → ℝ) (j : ℕ) (hupdate : θ'=θ+v • K)
    (hθ : ‖WithLp.toLp 2 (θ-b)‖ ≤ δ) (hnew : ‖WithLp.toLp 2 (θ'-b)‖ ≤ δ)
    (hnonzero : ∀ z : EuclideanSpace ℝ (Fin (q+1)), ‖z-WithLp.toLp 2 b‖ ≤ δ →
      (parameterPolynomial z).coeff 0 ≠ 0)
    (hbdd : BddAbove (frozenGainSet b δ r j (WithLp.toLp 2 K))) :
    coordinateAbs (firKnownRegressor (Polynomial.ofFn (q+1) θ') r (q+1) j-
      firKnownRegressor (Polynomial.ofFn (q+1) θ) r (q+1) j) ≤
        (q+1)*frozenGain b δ r j (WithLp.toLp 2 K)*|v| := by
  calc
    _ ≤ ∑ _i : Fin (q+1), frozenGain b δ r j (WithLp.toLp 2 K)*|v| := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [Pi.sub_apply,frozen_regressor_time]
      rw [hupdate,WithLp.toLp_add,WithLp.toLp_smul]
      apply frozen_gain_variation b δ r j _ _ v
        (by simpa only [WithLp.toLp_sub] using hθ)
        (by simpa only [hupdate,WithLp.toLp_sub,WithLp.toLp_add,WithLp.toLp_smul] using hnew)
        hnonzero hbdd ((j:ℤ)-(i:ℕ)) (by have := i.isLt;omega) (by omega)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one];ring

noncomputable def firActualGain (q : ℕ) (s : ClosedState 0 q) (r : ℝ) : Vec (q+1) :=
  fun i => ((informationNext s.1.2 (closedPhi 0 q s r))⁻¹*ᵥclosedPhi 0 q s r) (Fin.natAdd 0 i)

theorem actual_fir_parameter_increment (q : ℕ) (truth : Vec (0+(q+1)))
    (s : ClosedState 0 q) (r w : ℝ) (hS : s.1.2.PosDef) (hgain : firActualParameter q s 0 ≠ 0) :
    firActualParameter q (closedStep 0 q truth s r w)=firActualParameter q s+
      (w+(closedPhi 0 q s r ⬝ᵥtruth-r)) • firActualGain q s r := by
  have he := actual_closed_increment 0 q truth s r w hS hgain
  ext i
  have hi := congrFun he (Fin.natAdd 0 i)
  simp only [firActualParameter,firActualGain,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp only [closedStep,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hi ⊢
  linarith

theorem frozen_gain_nonnegative {q : ℕ} (b θ : Vec (q+1)) (δ : ℝ)
    (hθ : ‖WithLp.toLp 2 (θ-b)‖ ≤ δ) (r : ℕ → ℝ) (j : ℕ) (K : Vec (q+1))
    (hbdd : BddAbove (frozenGainSet b δ r j (WithLp.toLp 2 K))) :
    0 ≤ frozenGain b δ r j (WithLp.toLp 2 K) :=
  (abs_nonneg _).trans (le_csSup hbdd ⟨WithLp.toLp 2 θ,(j:ℤ),
    by simpa only [WithLp.toLp_sub] using hθ,by omega,le_rfl,rfl⟩)

theorem actual_frozen_exchange_estimate {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (δ C κ : ℝ) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hup : ∀ x : Vec (q+1), companionNorm b hB x ≤ C*coordinateAbs x)
    (hcon : ∀ θ : Vec (q+1), ‖WithLp.toLp 2 (θ-b)‖ ≤ δ →
      ∀ x : Vec (q+1), companionNorm b hB (inputCompanion θ x) ≤ κ*companionNorm b hB x)
    (hnonzero : ∀ z : EuclideanSpace ℝ (Fin (q+1)), ‖z-WithLp.toLp 2 b‖ ≤ δ →
      (parameterPolynomial z).coeff 0 ≠ 0)
    (truth : Vec (0+(q+1))) (s : ClosedState 0 q) (r : ℕ → ℝ) (w : ℝ) (j : ℕ)
    (hS : s.1.2.PosDef)
    (hθ : ‖WithLp.toLp 2 (firActualParameter q s-b)‖ ≤ δ)
    (hnew : ‖WithLp.toLp 2 (firActualParameter q (closedStep 0 q truth s (r j) w)-b)‖ ≤ δ)
    (hbdd : BddAbove (frozenGainSet b δ r j (WithLp.toLp 2 (firActualGain q s (r j))))) :
    companionNorm b hB (firActualRegressor q (closedStep 0 q truth s (r j) w) (r (j+1))-
      firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q (closedStep 0 q truth s (r j) w))) r (q+1) (j+1)) ≤
      κ*companionNorm b hB (firActualRegressor q s (r j)-
        firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q s)) r (q+1) j)+
      (C*(q+1))*frozenGain b δ r j (WithLp.toLp 2 (firActualGain q s (r j)))*
        (|w|+|closedPhi 0 q s (r j) ⬝ᵥtruth-r j|) := by
  have hconst (θ : Vec (q+1)) (hh : ‖WithLp.toLp 2 (θ-b)‖ ≤ δ) : θ 0 ≠ 0 := by
    simpa only [parameterPolynomial,WithLp.ofLp_toLp,Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.zero_lt_succ q)] using
      hnonzero (WithLp.toLp 2 θ) (by simpa only [WithLp.toLp_sub] using hh)
  have hv := frozen_regressor_variation b _ _ (firActualGain q s (r j)) δ
    (w+(closedPhi 0 q s (r j) ⬝ᵥtruth-r j)) r j
    (actual_fir_parameter_increment q truth s (r j) w hS (hconst _ hθ)) hθ hnew hnonzero hbdd
  have hΓ := frozen_gain_nonnegative b _ δ hθ r j (firActualGain q s (r j)) hbdd
  have herr := abs_add_le w (closedPhi 0 q s (r j) ⬝ᵥtruth-r j)
  rw [actual_frozen_exchange q truth s r w j (hconst _ hnew)]
  apply (hcon _ hnew _).trans
  apply (mul_le_mul_of_nonneg_left (map_add_le_add (companionNorm b hB) _ _) hκ).trans
  rw [mul_add]
  apply add_le_add_left
  have he : companionNorm b hB
      (firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q s)) r (q+1) j-
        firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q (closedStep 0 q truth s (r j) w))) r (q+1) j) ≤
      C*((q+1)*frozenGain b δ r j (WithLp.toLp 2 (firActualGain q s (r j)))*|w+(closedPhi 0 q s (r j) ⬝ᵥtruth-r j)|) := by
    apply (hup _).trans
    apply mul_le_mul_of_nonneg_left _ hC
    simpa only [coordinateAbs,Pi.sub_apply,abs_sub_comm] using hv
  have hb := mul_le_mul_of_nonneg_left he hκ
  have hz : 0 ≤ C*((q+1)*frozenGain b δ r j (WithLp.toLp 2 (firActualGain q s (r j)))*|w+(closedPhi 0 q s (r j) ⬝ᵥtruth-r j)|) := by positivity
  have hh := hb.trans (mul_le_of_le_one_left hz hκ1)
  exact hh.trans (by
    have hc : 0 ≤ C*(q+1)*frozenGain b δ r j (WithLp.toLp 2 (firActualGain q s (r j))) := by positivity
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left herr hc)

end Paper002.Moment
