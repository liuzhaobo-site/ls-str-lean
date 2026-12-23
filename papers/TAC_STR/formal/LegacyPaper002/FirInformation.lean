import LegacyPaper002.FirLeverageLinear

set_option autoImplicit false
open Matrix Polynomial Set
namespace Paper002.Moment

noncomputable def firActualInformation (q : ℕ) (s : ClosedState 0 q) : Mat (q+1) :=
  fun i k => s.1.2 (Fin.natAdd 0 i) (Fin.natAdd 0 k)

def firIndex (q : ℕ) : Fin (q+1) ≃ Fin (0+(q+1)) where
  toFun := Fin.natAdd 0
  invFun := fun i => ⟨i.val, by have := i.isLt;omega⟩
  left_inv := fun i => by ext;simp [Fin.natAdd]
  right_inv := fun i => by ext;simp [Fin.natAdd]

theorem fir_actual_gain_identity (q : ℕ) (s : ClosedState 0 q) (r : ℝ) :
    firActualGain q s r=(informationNext (firActualInformation q s) (firActualRegressor q s r))⁻¹*ᵥfirActualRegressor q s r := by
  have hi : (firActualInformation q s)⁻¹=s.1.2⁻¹.submatrix (firIndex q) (firIndex q) :=
    Matrix.inv_submatrix_equiv s.1.2 (firIndex q) (firIndex q)
  have he : firActualRegressor q s r=(closedPhi 0 q s r) ∘ firIndex q := rfl
  have hs : informationNext (firActualInformation q s) (firActualRegressor q s r)=
      (informationNext s.1.2 (closedPhi 0 q s r)).submatrix (firIndex q) (firIndex q) := rfl
  rw [hs,Matrix.inv_submatrix_equiv]
  have hh := Matrix.submatrix_mulVec_equiv (informationNext s.1.2 (closedPhi 0 q s r))⁻¹
    (firActualRegressor q s r) (firIndex q) (firIndex q)
  have hv : firActualRegressor q s r ∘ (firIndex q).symm=closedPhi 0 q s r := by
    rw [he,Function.comp_assoc,(firIndex q).self_comp_symm,Function.comp_id]
  rw [hv] at hh
  exact hh.symm

theorem fir_actual_information_positive (q : ℕ) (s : ClosedState 0 q) (hS : s.1.2.PosDef) :
    (firActualInformation q s).PosDef := by
  refine ⟨hS.1.submatrix (firIndex q),?_⟩
  intro x hx
  have hn : x ∘ (firIndex q).symm ≠ 0 := by
    intro hz
    apply hx
    ext i
    have hh := congrFun hz (firIndex q i)
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,Pi.zero_apply] using hh
  have hp := hS.2 (x ∘ (firIndex q).symm) hn
  simp only [star_trivial] at hp ⊢
  change 0 < x ⬝ᵥ(s.1.2.submatrix (firIndex q) (firIndex q)*ᵥx)
  rw [Matrix.submatrix_mulVec_equiv,←comp_equiv_symm_dotProduct x _ (firIndex q)]
  exact hp

theorem actual_fir_double_leverage {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (D : FirFilterData b hB) (δ ρ c L : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ D.radius)
    (hρ : D.decay^2 < ρ) (hρ1 : ρ < 1) (hc : 0 < c) (hL : 0 < L)
    (s : ClosedState 0 q) (hθ : ‖WithLp.toLp 2 (firActualParameter q s-b)‖ ≤ δ)
    (r : ℕ → ℝ) (j : ℕ) (A : Mat (q+1)) (hA : A.PosDef) (hS : s.1.2.PosDef)
    (hlower : ∀ x : Vec (q+1), L*coordinateSquare x ≤ x ⬝ᵥ(A*ᵥx))
    (hcomp : ∀ x : Vec (q+1), c*(x ⬝ᵥ(A*ᵥx)) ≤ x ⬝ᵥ(firActualInformation q s*ᵥx)) :
    let H := firProfile ρ (firKnownRegressor (Polynomial.ofFn (q+1) b) r (q+1)) j
    let lev := Matrix.trace (A⁻¹*H)
    let W := D.coefficientC^2/(1-D.decay^2/ρ)
    let G := W*(ρ⁻¹)^q
    frozenGain b δ r j (WithLp.toLp 2 (firActualGain q s (r j))) ≤
      (Real.sqrt (2*G*W)+Real.sqrt (2*G))/c*
        (lev+Real.sqrt (lev/L)*‖WithLp.toLp 2 (firActualRegressor q s (r j)-
          firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q s)) r (q+1) j)‖) := by
  rw [fir_actual_gain_identity]
  exact fir_double_leverage_linear b hB D δ ρ c L hδ0 hδ hρ hρ1 hc hL
    (firActualParameter q s) (firActualRegressor q s (r j)) hθ r j A
    (firActualInformation q s) hA (fir_actual_information_positive q s hS) hlower hcomp

end Paper002.Moment
