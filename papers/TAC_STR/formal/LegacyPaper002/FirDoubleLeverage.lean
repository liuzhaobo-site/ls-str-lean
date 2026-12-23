import LegacyPaper002.DoubleLeverage

set_option autoImplicit false
open Matrix Polynomial Set
namespace Paper002.Moment

theorem fir_double_leverage_squared {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (D : FirFilterData b hB) (δ ρ c L : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ D.radius)
    (hρ : D.decay^2 < ρ) (hρ1 : ρ < 1) (hc : 0 < c) (hL : 0 < L)
    (θ φ : Vec (q+1)) (hθ : ‖WithLp.toLp 2 (θ-b)‖ ≤ δ)
    (r : ℕ → ℝ) (j : ℕ) (A S : Mat (q+1)) (hA : A.PosDef) (hS : S.PosDef)
    (hlower : ∀ x : Vec (q+1), L*coordinateSquare x ≤ x ⬝ᵥ(A*ᵥx))
    (hcomp : ∀ x : Vec (q+1), c*(x ⬝ᵥ(A*ᵥx)) ≤ x ⬝ᵥ(S*ᵥx)) :
    let H := firProfile ρ (firKnownRegressor (Polynomial.ofFn (q+1) b) r (q+1)) j
    let lev := Matrix.trace (A⁻¹*H)
    let W := D.coefficientC^2/(1-D.decay^2/ρ)
    let G := W*(ρ⁻¹)^q
    let K := (informationNext S φ)⁻¹*ᵥφ
    c^2*(frozenGain b δ r j (WithLp.toLp 2 K))^2 ≤
      G*lev*(2*W*lev+2*coordinateSquare (φ-firKnownRegressor (Polynomial.ofFn (q+1) θ) r (q+1) j)/L) := by
  intro H lev W G K
  have hρ0 : 0 < ρ := (sq_nonneg D.decay).trans_lt hρ
  have hW : 0 ≤ W := div_nonneg (sq_nonneg _) (sub_nonneg.mpr ((div_le_one hρ0).mpr hρ.le))
  have hG : 0 ≤ G := mul_nonneg hW (pow_nonneg (inv_nonneg.mpr hρ0.le) _)
  have hH : H.PosSemidef := fir_profile_positive ρ _ hρ0.le j
  have hlev : 0 ≤ lev := trace_inverse_psd_nonnegative A H hA hH
  let f := firKnownRegressor (Polynomial.ofFn (q+1) θ) r (q+1) j
  let U := 2*W*lev+2*coordinateSquare (φ-f)/L
  let Z := G*lev*U
  have hU : 0 ≤ U := by
    have he : 0 ≤ coordinateSquare (φ-f) := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    exact add_nonneg (by positivity) (div_nonneg (by positivity) hL.le)
  have hZ : 0 ≤ Z := mul_nonneg (mul_nonneg hG hlev) hU
  have hf : ∀ x : Vec (q+1), x ⬝ᵥ(Matrix.vecMulVec f f*ᵥx) ≤ W*(x ⬝ᵥ(H*ᵥx)) :=
    fun x => ((D.frozen ρ hρ hρ1 θ (hθ.trans hδ) r).1 j x).1
  have hφ : φ ⬝ᵥ(A⁻¹*ᵥφ) ≤ U := by
    have hh := perturbed_leverage_bound A H hA f (φ-f) W L hL hlower hf
    simpa only [add_sub_cancel] using hh
  have hK : c^2*(K ⬝ᵥ(H*ᵥK)) ≤ lev*(φ ⬝ᵥ(A⁻¹*ᵥφ)) :=
    actual_gain_profile_bound A H S hA hH hS c hc hcomp φ
  have hbnd : ∀ y ∈ frozenGainSet b δ r j (WithLp.toLp 2 K), y ≤ Real.sqrt Z/c := by
    rintro y ⟨v,m,hv,hmj,hjm,rfl⟩
    have hv' : ‖WithLp.toLp 2 (WithLp.ofLp v-b)‖ ≤ D.radius := by
      simpa only [WithLp.toLp_sub,WithLp.toLp_ofLp] using hv.trans hδ
    have hd := (D.frozen ρ hρ hρ1 (WithLp.ofLp v) hv' r).2 j m hjm hmj (WithLp.toLp 2 K)
    simp only [WithLp.toLp_ofLp,WithLp.ofLp_toLp,Nat.add_sub_cancel] at hd
    have hy : c^2*(fderiv ℝ (frozenScalarTime r m) v (WithLp.toLp 2 K))^2 ≤ Z := by
      calc
        _ ≤ c^2*(G*(K ⬝ᵥ(H*ᵥK))) := mul_le_mul_of_nonneg_left hd (sq_nonneg c)
        _ ≤ G*(lev*(φ ⬝ᵥ(A⁻¹*ᵥφ))) := by nlinarith [mul_le_mul_of_nonneg_left hK hG]
        _ ≤ Z := by simpa only [Z,mul_assoc] using mul_le_mul_of_nonneg_left hφ (mul_nonneg hG hlev)
    have hsq : (c*|fderiv ℝ (frozenScalarTime r m) v (WithLp.toLp 2 K)|)^2 ≤ (Real.sqrt Z)^2 := by
      rw [Real.sq_sqrt hZ]
      nlinarith [sq_abs (fderiv ℝ (frozenScalarTime r m) v (WithLp.toLp 2 K))]
    exact (le_div_iff₀ hc).mpr (by
      simpa only [mul_comm] using (sq_le_sq₀ (mul_nonneg hc.le (abs_nonneg _)) (Real.sqrt_nonneg Z)).mp hsq)
  have hbdd : BddAbove (frozenGainSet b δ r j (WithLp.toLp 2 K)) := ⟨_,hbnd⟩
  have hne : (frozenGainSet b δ r j (WithLp.toLp 2 K)).Nonempty :=
    ⟨|fderiv ℝ (frozenScalarTime r (j:ℤ)) (WithLp.toLp 2 b) (WithLp.toLp 2 K)|,
      ⟨WithLp.toLp 2 b,(j:ℤ),by simpa only [sub_self,norm_zero] using hδ0,by omega,le_rfl,rfl⟩⟩
  have hs : frozenGain b δ r j (WithLp.toLp 2 K) ≤ Real.sqrt Z/c := csSup_le hne hbnd
  have hn : 0 ≤ frozenGain b δ r j (WithLp.toLp 2 K) := frozen_gain_nonnegative b θ δ hθ r j K hbdd
  have hscaled : c*frozenGain b δ r j (WithLp.toLp 2 K) ≤ Real.sqrt Z := by
    simpa only [mul_comm] using (le_div_iff₀ hc).mp hs
  calc
    _ = (c*frozenGain b δ r j (WithLp.toLp 2 K))^2 := by ring
    _ ≤ (Real.sqrt Z)^2 := pow_le_pow_left₀ (mul_nonneg hc.le hn) hscaled 2
    _ = _ := Real.sq_sqrt hZ

end Paper002.Moment
