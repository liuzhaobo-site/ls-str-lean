import Paper.BurstTransitionInitial
import Paper.SourceCoordinateRLS
set_option autoImplicit false
open Real Matrix Polynomial Paper002 Paper002.Moment
open scoped BigOperators Topology
namespace GramCov.RecordMeasure
open GramCov.SourceWeak GramCov.LocalEnergy GramCov.FrozenDerivative GramCov.FrozenTracking Paper002.Moment.BurstWindow
-- latex/main.tex:995-1003. Same actual original projector; no norm loss or replacement of Gamma.
theorem source_actual_projection_information (p q m : ℕ)
    (e : Fin m ≃ Fin (p+(q+1))) (truth : Vec (p+(q+1)))
    (Γ : Matrix (Fin (p+(q+1))) (Fin m) ℝ) (M : Mat m) (c L J : ℝ) :
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let G:=actualImpulseGram p q truth Γs (p+(q+1))
    let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
    let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    (∀x : Vec m,c*(L*‖WithLp.toLp 2 x‖^2+J*(x ⬝ᵥ(P*ᵥx)))≤x ⬝ᵥ(M*ᵥx)) →
    ∀x : Vec m,c*(L*‖WithLp.toLp 2 x‖^2+J*‖WithLp.toLp 2 (P*ᵥx)‖^2)≤x ⬝ᵥ(M*ᵥx) := by
  dsimp only
  intro h x
  obtain ⟨hs,hi⟩:=pulled_projection_properties e _
    (range_projection_symmetric _ _) (range_projection_idempotent _ _)
  rw [GramCov.projection_squared_norm _ hs hi]
  exact h x

-- latex/main.tex:995-1003. Actual physical LS energy equals the same canonical LS energy.
theorem source_actual_canonical_energy_bound (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : ClosedState p q) (r w : ℕ→ℝ) (N : ℕ) (C : ℝ) :
    let state:=Paper002.closedRun p q truth s₀ r w N
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let ec:=coordinateVector (canonicalError p q m k truth state.1.1 Ac Bc S W hbij)
    energy state.1.2 (state.1.1-truth)≤C → ec ⬝ᵥ((Γᵀ*state.1.2*Γ)*ᵥec)≤C := by
  dsimp only
  rw [source_coordinate_energy_identity]
  exact id
end GramCov.RecordMeasure
