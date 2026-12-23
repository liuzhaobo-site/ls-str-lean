import Paper.CoordinateRLS
import Paper.SourceCoordinateMatrix

set_option autoImplicit false
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking

theorem source_coordinate_energy_identity (p q m k : ℕ) (truth estimate : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (I : Mat (p+(q+1))) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let e:=coordinateVector (canonicalError p q m k truth estimate Ac Bc S W hbij)
    e ⬝ᵥ((Γᵀ*I*Γ)*ᵥe)=(estimate-truth) ⬝ᵥ(I*ᵥ(estimate-truth)) := by
  dsimp only
  rw [rectangular_congruence_pairing,source_coordinate_error_reconstruction]

theorem source_coordinate_rls_step (p q m k : ℕ) (truth estimate φ : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (I : Mat (p+(q+1))) (hI : I.PosDef) (y : ℝ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let M:=Γᵀ*I*Γ
    let e:=coordinateVector (canonicalError p q m k truth estimate Ac Bc S W hbij)
    let e':=coordinateVector (canonicalError p q m k truth (Paper002.update I estimate φ y) Ac Bc S W hbij)
    e'=e+((y-φ ⬝ᵥestimate)/(1+Paper002.leverage M (Γᵀ*ᵥφ))) • (M⁻¹*ᵥ(Γᵀ*ᵥφ)) := by
  dsimp only
  exact rectangular_rls_update (sourceCoordinateMatrix p q m k Ac Bc S W) I hI
    (source_coordinate_bijective p q m k Ac Bc S W hbij) truth estimate φ _ _ y
    (source_coordinate_error_reconstruction p q m k truth estimate Ac Bc S W hbij)
    (source_coordinate_error_reconstruction p q m k truth (Paper002.update I estimate φ y) Ac Bc S W hbij)

theorem source_closed_coordinate_update (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Paper002.ClosedState p q) (hI : s₀.1.2.PosDef) (r w : ℕ→ℝ) (N : ℕ)
    (hgain : Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w N)≠0) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let M:=Γᵀ*(Paper002.closedRun p q truth s₀ r w N).1.2*Γ
    let φ:=Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w N
    let e:=fun j=>coordinateVector (canonicalError p q m k truth
      (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij)
    e (N+1)=e N+((Paper002.closedResidual p q truth s₀ r w N+w N)/(1+Paper002.leverage M φ)) • (M⁻¹*ᵥφ) := by
  dsimp only
  let s:=Paper002.closedRun p q truth s₀ r w N
  let φ:=Paper002.closedTrajectory p q truth s₀ r w N
  have hc:=Paper002.closed_ce p q s (r N) hgain
  change φ ⬝ᵥs.1.1=r N at hc
  have hh:=source_coordinate_rls_step p q m k truth s.1.1 φ Ac Bc S W hbij s.1.2
    (Paper002.closed_information_positive p q truth s₀ hI r w N) (φ ⬝ᵥtruth+w N)
  dsimp only at hh
  have he : φ ⬝ᵥtruth+w N-φ ⬝ᵥs.1.1=Paper002.closedResidual p q truth s₀ r w N+w N:=by
    rw [hc]
    change φ ⬝ᵥtruth+w N-r N=(φ ⬝ᵥtruth-r N)+w N
    ring
  rw [he] at hh
  exact hh

theorem source_closed_coordinate_information (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (N : ℕ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    Γᵀ*(Paper002.closedRun p q truth s₀ r w N).1.2*Γ=
      Paper002.information (Γᵀ*s₀.1.2*Γ) (fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j) N := by
  dsimp only
  rw [Paper002.closed_information,rectangular_information_identity]

theorem source_closed_coordinate_positive (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Paper002.ClosedState p q) (hI : s₀.1.2.PosDef) (r w : ℕ→ℝ) (N : ℕ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    (Γᵀ*(Paper002.closedRun p q truth s₀ r w N).1.2*Γ).PosDef := by
  exact rectangular_congruence_positive _ _ (Paper002.closed_information_positive p q truth s₀ hI r w N)
    (source_coordinate_bijective p q m k Ac Bc S W hbij).1

end GramCov.LocalEnergy
