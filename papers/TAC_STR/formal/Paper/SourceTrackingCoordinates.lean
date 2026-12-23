import Paper.SourceCoordinateMatrix
import Paper.SourceTrackingEnergy

set_option autoImplicit false
set_option maxHeartbeats 2400000
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative GramCov.GrowthState
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking Paper002.Moment.BurstWindow

theorem fixed_regressor_frozen_history (p q : ℕ) (truth θ : Vec (p+(q+1))) (r w : ℕ→ℝ) (N : ℕ) :
    Paper002.closedPhi p q (fixedStateRun p q truth θ r w N) (r N)=
      finitePhi p q θ (frozenHistory p q truth θ r w N) (r N) := by
  rw [closed_history_phi,fixed_state_estimate,fixed_state_frozen_history]

theorem source_closed_coordinate_tracking_energy (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q+1)
    (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) (Y : ℝ) (hY : 0≤Y) :
    let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧
      ∀(s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (T : ℕ),
      let e:=fun j=>canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij
      (∀j,|r j|≤Y)→(∀j<T,‖e j‖≤δ)→
      (∀j<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w j)≠0)→
      let η:=fun j=>Paper002.closedTrajectory p q truth s₀ r w j-
        Paper002.closedPhi p q (fixedStateRun p q truth (Paper002.closedRun p q truth s₀ r w j).1.1 r w j) (r j)
      (∑j∈Finset.range T,coordinateSquare (Γᵀ*ᵥη j))≤C*(‖WithLp.toLp 2 (physicalHistory p q s₀)‖^2+
        (∑j∈Finset.range (T-1),coordinateSquare (coordinateVector (e (j+1)-e j)))+
        ∑j∈Finset.range (T-1),coordinateSquare
          (coordinateScaling (e j)*ᵥcoordinateVector (e (j+1)-e j))*(noiseEnvelope ρ (fun j=>w (j-1)) j)^2) := by
  dsimp only
  let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let K:=‖GramCov.euclideanOperator Γᵀ‖^2
  obtain ⟨δ,C,ρ,hδ,hC,hρ,hρ1,hh⟩:=source_closed_tracking_energy p q m k truth D Ac Bc hmodelA hmodelB
    hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW 1 Y hY
  refine ⟨δ,K*C,ρ,hδ,mul_nonneg (sq_nonneg _) hC,hρ,hρ1,?_⟩
  intro s₀ r w T
  intro hr he hgain
  let η:=fun j=>Paper002.closedTrajectory p q truth s₀ r w j-
    Paper002.closedPhi p q (fixedStateRun p q truth (Paper002.closedRun p q truth s₀ r w j).1.1 r w j) (r j)
  have hb:=hh s₀ r w T hr he hgain
  dsimp only at hb
  simp only [Matrix.transpose_one,Matrix.one_mulVec,←fixed_regressor_frozen_history] at hb
  have hp (j : ℕ) : coordinateSquare (Γᵀ*ᵥη j)≤K*coordinateSquare (η j):=by
    have hn:=(GramCov.euclideanOperator Γᵀ).le_opNorm (WithLp.toLp 2 (η j))
    rw [GramCov.euclidean_operator_apply] at hn
    have hs:=pow_le_pow_left₀ (norm_nonneg _) hn 2
    simpa only [K,coordinate_square_euclidean,mul_pow] using hs
  have hs : (∑j∈Finset.range T,coordinateSquare (Γᵀ*ᵥη j))≤K*(∑j∈Finset.range T,coordinateSquare (η j)):=by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj=>hp j)
  exact hs.trans ((mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq (by ring))

end GramCov.LocalEnergy
