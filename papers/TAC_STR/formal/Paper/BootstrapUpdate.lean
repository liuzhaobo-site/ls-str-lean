import Paper.SourceCoordinateRLS
import Paper.SourceTrackingCoordinates
import Paper.NoiseUpdate
import LegacyPaper002.BurstError
import LegacyPaper002.FirGuoApplication

set_option autoImplicit false
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking

theorem coordinate_vector_sub {m a : ℕ} (e f : Coordinates m a) :
    coordinateVector (e-f)=coordinateVector e-coordinateVector f := by
  ext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
    simp only [coordinateVector,Fin.append_left,Fin.append_right,Pi.sub_apply]
  all_goals rfl

theorem source_closed_increment_split (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Paper002.ClosedState p q) (hI : s₀.1.2.PosDef) (r w : ℕ→ℝ) (N : ℕ)
    (hgain : Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w N)≠0) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let A:=Γᵀ*s₀.1.2*Γ
    let φ:=fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j
    let e:=fun j=>canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij
    coordinateVector (e (N+1)-e N)=
      Paper002.closedResidual p q truth s₀ r w N • actualGain A φ N+w N • actualGain A φ N := by
  dsimp only
  rw [coordinate_vector_sub]
  have hh:=source_closed_coordinate_update p q m k truth Ac Bc S W hbij s₀ hI r w N hgain
  dsimp only at hh
  rw [source_closed_coordinate_information] at hh
  rw [hh,add_sub_cancel_left]
  simp only [actualGain,div_eq_mul_inv,add_smul,smul_smul]
  module

theorem split_increment_energies {d : ℕ} (J : Mat d) (Δ K : Vec d) (ε w : ℝ)
    (hΔ : Δ=ε • K+w • K) :
    coordinateSquare Δ≤2*(coordinateSquare K*ε^2+coordinateSquare K*w^2) ∧
    coordinateSquare (J*ᵥΔ)≤2*(coordinateSquare (J*ᵥK)*ε^2+coordinateSquare (J*ᵥK)*w^2) := by
  rw [hΔ]
  constructor
  · have hh:=FirStoppedScore.coordinate_square_add_bound (ε • K) (w • K)
    simpa only [BurstWindow.coordinate_square_smul,mul_comm] using hh
  · rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]
    have hh:=FirStoppedScore.coordinate_square_add_bound (ε • (J*ᵥK)) (w • (J*ᵥK))
    simpa only [BurstWindow.coordinate_square_smul,mul_comm] using hh

theorem tracking_bootstrap_absorption (S M N A W R C b L : ℝ)
    (hS : 0≤S) (hL : 0<L)
    (henergy : S≤C*(M+2*N+2*(A+b*S/L)+2*W+2*R))
    (hsmall : 4*C*b≤L) :
    S≤2*C*(M+2*N+2*A+2*W+2*R) := by
  have hcoef : 2*C*b/L≤(1:ℝ)/2:=(div_le_iff₀ hL).mpr (by linarith)
  have hm:=mul_le_mul_of_nonneg_right hcoef hS
  have he : C*(M+2*N+2*(A+b*S/L)+2*W+2*R)=
      C*(M+2*N+2*A+2*W+2*R)+(2*C*b/L)*S:=by ring
  rw [he] at henergy
  linarith

end GramCov.LocalEnergy
