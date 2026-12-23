import LegacyPaper002.FirPhysicalBounds

set_option autoImplicit false
open Matrix Polynomial Set
namespace Paper002.Moment

structure FirFilterData {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0) where
  radius : ℝ
  coefficientC : ℝ
  decay : ℝ
  normC : ℝ
  inverseC : ℝ
  contraction : ℝ
  radius_pos : 0 < radius
  coefficientC_nonneg : 0 ≤ coefficientC
  decay_pos : 0 < decay
  decay_lt_one : decay < 1
  normC_gt_one : 1 < normC
  inverseC_nonneg : 0 ≤ inverseC
  contraction_pos : 0 < contraction
  contraction_lt_one : contraction < 1
  norm_lower : ∀ x : Vec (q+1), ‖WithLp.toLp 2 x‖ ≤ companionNorm b hB x
  norm_definite : ∀ x : Vec (q+1), companionNorm b hB x=0 ↔ x=0
  norm_upper : ∀ x : Vec (q+1), companionNorm b hB x ≤ normC*coordinateAbs x
  neighborhood : ∀ θ : Vec (q+1), ‖WithLp.toLp 2 (θ-b)‖ ≤ radius →
    θ 0 ≠ 0 ∧ |(θ 0)⁻¹| ≤ inverseC ∧
      ∀ x : Vec (q+1), companionNorm b hB (inputCompanion θ x) ≤ contraction*companionNorm b hB x
  coefficients : ∀ θ : Vec (q+1), ‖WithLp.toLp 2 (θ-b)‖ ≤ radius → ∀ k : ℕ,
    (|PowerSeries.coeff k ((Polynomial.ofFn (q+1) b : PowerSeries ℝ)*(Polynomial.ofFn (q+1) θ : PowerSeries ℝ)⁻¹)|+
      |PowerSeries.coeff k ((Polynomial.ofFn (q+1) b : PowerSeries ℝ)*((Polynomial.ofFn (q+1) θ : PowerSeries ℝ)⁻¹)^2)| ≤ coefficientC*decay^k) ∧
    (|PowerSeries.coeff k ((Polynomial.ofFn (q+1) b : PowerSeries ℝ)*(Polynomial.ofFn (q+1) θ : PowerSeries ℝ)⁻¹)-(if k=0 then 1 else 0)| ≤
      coefficientC*‖WithLp.toLp 2 (θ-b)‖*decay^k)
  frozen : ∀ ρ : ℝ, decay^2 < ρ → ρ < 1 → ∀ θ : Vec (q+1),
    ‖WithLp.toLp 2 (θ-b)‖ ≤ radius → ∀ r : ℕ → ℝ,
    (∀ (n : ℕ) (x : Vec (q+1)),
      (x ⬝ᵥ(Matrix.vecMulVec (firKnownRegressor (Polynomial.ofFn (q+1) θ) r (q+1) n)
          (firKnownRegressor (Polynomial.ofFn (q+1) θ) r (q+1) n)*ᵥx) ≤
        (coefficientC^2/(1-decay^2/ρ))*(x ⬝ᵥ(firProfile ρ (firKnownRegressor (Polynomial.ofFn (q+1) b) r (q+1)) n*ᵥx))) ∧
      (x ⬝ᵥ(Matrix.vecMulVec (firKnownRegressor (Polynomial.ofFn (q+1) θ) r (q+1) n-firKnownRegressor (Polynomial.ofFn (q+1) b) r (q+1) n)
          (firKnownRegressor (Polynomial.ofFn (q+1) θ) r (q+1) n-firKnownRegressor (Polynomial.ofFn (q+1) b) r (q+1) n)*ᵥx) ≤
        (coefficientC^2/(1-decay^2/ρ))*‖WithLp.toLp 2 (θ-b)‖^2*
          (x ⬝ᵥ(firProfile ρ (firKnownRegressor (Polynomial.ofFn (q+1) b) r (q+1)) n*ᵥx)))) ∧
    (∀ (j : ℕ) (m : ℤ), m ≤ j → (j:ℤ)-(q+1:ℕ)+1 ≤ m → ∀ a : EuclideanSpace ℝ (Fin (q+1)),
      (fderiv ℝ (frozenScalarTime r m) (WithLp.toLp 2 θ) a)^2 ≤
        (coefficientC^2/(1-decay^2/ρ))*(ρ⁻¹)^q*
          (WithLp.ofLp a ⬝ᵥ(firProfile ρ (firKnownRegressor (Polynomial.ofFn (q+1) b) r (q+1)) j*ᵥWithLp.ofLp a)))
  initial : ∀ (s : ClosedState 0 q) (r : ℕ → ℝ) (M : ℝ), 0 ≤ M →
    (∀ i : Fin q, |s.2.2 i| ≤ M) → ‖WithLp.toLp 2 (firActualParameter q s-b)‖ ≤ radius →
    companionNorm b hB (firActualRegressor q s (r 0)-
      firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q s)) r (q+1) 0) ≤ normC*q*M
  input : ∀ (truth : Vec (0+(q+1))) (s₀ : ClosedState 0 q) (r w : ℕ → ℝ) (M Y : ℝ),
    0 ≤ M → 0 ≤ Y → (∀ n, |r n| ≤ Y) → (∀ i : Fin q, |s₀.2.2 i| ≤ M) → ∀ n : ℕ,
    (∀ j ≤ n, ‖WithLp.toLp 2 (firActualParameter q (closedRun 0 q truth s₀ r w j)-b)‖ ≤ radius) →
    |closedInput 0 q (closedRun 0 q truth s₀ r w n) (r n)|+
      ‖WithLp.toLp 2 (firActualRegressor q (closedRun 0 q truth s₀ r w n) (r n))‖ ≤
      (2*normC*q)*contraction^n*M+
        (2*inverseC*companionNorm b hB (Pi.single 0 1)/(1-contraction))*Y
  error : ∀ (s : ClosedState 0 q) (r δ : ℝ), δ ≤ radius →
    ‖WithLp.toLp 2 (firActualParameter q s-b)‖ ≤ δ →
    |closedPhi 0 q s r ⬝ᵥFin.append (fun i : Fin 0 => Fin.elim0 i) b-r| ≤
      δ*‖WithLp.toLp 2 (firActualRegressor q s r)‖
  exchange : ∀ δ : ℝ, δ ≤ radius → ∀ (truth : Vec (0+(q+1))) (s : ClosedState 0 q)
    (r : ℕ → ℝ) (w : ℝ) (j : ℕ), s.1.2.PosDef →
    ‖WithLp.toLp 2 (firActualParameter q s-b)‖ ≤ δ →
    ‖WithLp.toLp 2 (firActualParameter q (closedStep 0 q truth s (r j) w)-b)‖ ≤ δ →
    companionNorm b hB (firActualRegressor q (closedStep 0 q truth s (r j) w) (r (j+1))-
      firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q (closedStep 0 q truth s (r j) w))) r (q+1) (j+1)) ≤
      contraction*companionNorm b hB (firActualRegressor q s (r j)-
        firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q s)) r (q+1) j)+
      (normC*(q+1))*frozenGain b δ r j (WithLp.toLp 2 (firActualGain q s (r j)))*
        (|w|+|closedPhi 0 q s (r j) ⬝ᵥtruth-r j|)

theorem fir_filters {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0) :
    Nonempty (FirFilterData b hB) := by
  obtain ⟨δf,A,σ,hδf,hA,hσ,hσ1,hf⟩ := fir_uniform_frozen_estimates b hB
  obtain ⟨δc,C,κ,hδc,hC,hκ,hκ1,hlow,hup,hc⟩ := fir_common_companion_norm b hB
  obtain ⟨δi,U,τ,hδi,hU,hτ,hτ1,hi⟩ := fir_uniform_inverse_exponential b hB
  let δ₀ := min δf (min δc δi)
  have hδ₀ : 0 < δ₀ := lt_min hδf (lt_min hδc hδi)
  have hlocal (θ : Vec (q+1)) (hθ : ‖WithLp.toLp 2 (θ-b)‖ ≤ δ₀) :
      θ 0 ≠ 0 ∧ |(θ 0)⁻¹| ≤ U ∧
        ∀ x : Vec (q+1), companionNorm b hB (inputCompanion θ x) ≤ κ*companionNorm b hB x := by
    have hθc := hθ.trans ((min_le_right δf (min δc δi)).trans (min_le_left δc δi))
    have hθi := hθ.trans ((min_le_right δf (min δc δi)).trans (min_le_right δc δi))
    refine ⟨(hc θ hθc).1,?_,(hc θ hθc).2⟩
    have hz := (hi θ hθi).2 0
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.constantCoeff_inv,
      Polynomial.constantCoeff_coe,Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.zero_lt_succ q),pow_zero,mul_one] using hz
  have hρ : σ^2 < (σ^2+1)/2 ∧ (σ^2+1)/2 < 1 := by constructor <;> nlinarith
  have hnonzero (δ : ℝ) (hδ : δ ≤ δ₀) (z : EuclideanSpace ℝ (Fin (q+1)))
      (hz : ‖z-WithLp.toLp 2 b‖ ≤ δ) : (parameterPolynomial z).coeff 0 ≠ 0 := by
    have he : ‖WithLp.toLp 2 (WithLp.ofLp z-b)‖ ≤ δ₀ := by
      simpa only [WithLp.toLp_sub,WithLp.toLp_ofLp] using hz.trans hδ
    simpa only [parameterPolynomial,Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.zero_lt_succ q)] using (hlocal _ he).1
  refine ⟨{
    radius := δ₀
    coefficientC := A
    decay := σ
    normC := C
    inverseC := U
    contraction := κ
    radius_pos := hδ₀
    coefficientC_nonneg := hA
    decay_pos := hσ
    decay_lt_one := hσ1
    normC_gt_one := hC
    inverseC_nonneg := hU
    contraction_pos := hκ
    contraction_lt_one := hκ1
    norm_lower := hlow
    norm_definite := companion_norm_eq_zero_iff b hB
    norm_upper := hup
    neighborhood := hlocal
    coefficients := ?_
    frozen := ?_
    initial := ?_
    input := ?_
    error := ?_
    exchange := ?_ }⟩
  · intro θ hθ k
    exact (hf _ hρ.1 hρ.2 θ (hθ.trans (min_le_left _ _))).2.1 k
  · intro ρ hσρ hρ1 θ hθ r
    simpa only [Nat.add_sub_cancel] using (hf ρ hσρ hρ1 θ (hθ.trans (min_le_left _ _))).2.2 r
  · intro s r M hM hh hθ
    rw [initial_frozen_difference q s r (hlocal _ hθ).1]
    calc
      _ ≤ κ*companionNorm b hB (Fin.snoc (fun i : Fin q => s.2.2 i) 0) := (hlocal _ hθ).2.2 _
      _ ≤ companionNorm b hB (Fin.snoc (fun i : Fin q => s.2.2 i) 0) :=
        mul_le_of_le_one_left (apply_nonneg (companionNorm b hB) _) hκ1.le
      _ ≤ C*coordinateAbs (Fin.snoc (fun i : Fin q => s.2.2 i) 0) := hup _
      _ ≤ C*(q*M) := mul_le_mul_of_nonneg_left (initial_history_coordinate_bound q s M hh) (by linarith)
      _ = _ := by ring
  · exact fir_physical_input_envelope b hB δ₀ C U κ (by linarith) hU hκ.le hκ1 hup
      (fun θ hθ => ⟨(hlocal θ hθ).2.1,(hlocal θ hθ).2.2⟩)
  · intro s r δ hδ hθ
    apply actual_fir_error_bound q s r _ δ (hlocal _ (hθ.trans hδ)).1
    simpa only [Fin.append_right] using hθ
  · intro δ hδ truth s r w j hS hθ hnew
    apply actual_frozen_exchange_estimate b hB δ C κ (by linarith) hκ.le hκ1.le hup
      (fun θ hθ => (hlocal θ (hθ.trans hδ)).2.2) (hnonzero δ hδ) truth s r w j hS hθ hnew
    apply frozen_gain_bounded b δ r j (WithLp.toLp 2 (firActualGain q s (r j)))
      ((A^2/(1-σ^2/((σ^2+1)/2)))*(((σ^2+1)/2)⁻¹)^q*
        (firActualGain q s (r j) ⬝ᵥ(firProfile ((σ^2+1)/2) (firKnownRegressor (Polynomial.ofFn (q+1) b) r (q+1)) j*ᵥfirActualGain q s (r j))))
    intro θ hθ m hmj hjm
    have he : ‖WithLp.toLp 2 (WithLp.ofLp θ-b)‖ ≤ δf := by
      simpa only [WithLp.toLp_sub,WithLp.toLp_ofLp] using (hθ.trans hδ).trans (min_le_left _ _)
    simpa only [WithLp.toLp_ofLp,WithLp.ofLp_toLp,Nat.add_sub_cancel] using
      ((hf _ hρ.1 hρ.2 (WithLp.ofLp θ) he).2.2 r).2 j m hjm hmj (WithLp.toLp 2 (firActualGain q s (r j)))

end Paper002.Moment
