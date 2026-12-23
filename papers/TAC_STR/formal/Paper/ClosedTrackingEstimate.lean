import Paper.LocalTrackingEstimate
import Paper.CoordinateMetric
import Paper.TrimHistory
import Paper.EuclideanOperator

set_option autoImplicit false
set_option maxHeartbeats 2400000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative GramCov.GrowthState
open scoped BigOperators
namespace GramCov.FrozenTracking
open Paper002.Moment.BurstWindow

theorem actual_closed_regressor_tracking_energy (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hAtruth : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hBtruth : impulseInputPolynomial p q truth=D*Bc)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (Γ : Mat (p+(q+1))) (Y : ℝ) (hY : 0≤Y) :
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧
      ∀(e : ℕ → Coordinates m (k+1)) (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (T : ℕ),
      (∀j,(Paper002.closedRun p q truth s₀ r w j).1.1=
        perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W (e j)))→
      (∀j,|r j|≤Y)→(∀j<T,‖e j‖≤δ)→
      (∀j<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w j)≠0)→
      let θ:=fun j=>perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W (e j));
      let η:=fun j=>Paper002.closedTrajectory p q truth s₀ r w j-
        finitePhi p q (θ j) (frozenHistory p q truth (θ j) r w j) (r j);
      (∑ j ∈ Finset.range T,coordinateSquare (Γᵀ*ᵥη j))≤C*(‖WithLp.toLp 2 (physicalHistory p q s₀)‖^2+
        (∑ j ∈ Finset.range (T-1),coordinateSquare (coordinateVector (e (j+1)-e j)))+
        ∑ j ∈ Finset.range (T-1),coordinateSquare
          (coordinateScaling (e j)*ᵥcoordinateVector (e (j+1)-e j))*(noiseEnvelope ρ (fun j=>w (j-1)) j)^2) := by
  obtain ⟨δ,C0,ρ,hδ,hC0,hρ,hρ1,hbase⟩:=actual_local_regressor_tracking_energy p q m k truth D Ac Bc
    hAtruth hBtruth hAc hA hB hsize hTrueA hTrueB hmin S hS W Y hY
  let K:=‖GramCov.euclideanOperator Γᵀ‖^2
  have hK : 0≤K:=sq_nonneg _
  refine ⟨δ,C0*K,ρ,hδ,mul_nonneg hC0 hK,hρ,hρ1,?_⟩
  intro e s₀ r w T hcoords hr he hgain
  dsimp only
  let θ:=fun j=>perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W (e j))
  let h₀:=trimHistory p q (closedHistory p q s₀)
  let η:=fun j=>Paper002.closedTrajectory p q truth s₀ r w j-
    finitePhi p q (θ j) (frozenHistory p q truth (θ j) r w j) (r j)
  have hrun (j : ℕ) : finitePhi p q (θ j) (historyRun p q truth θ h₀ r w j) (r j)=
      Paper002.closedTrajectory p q truth s₀ r w j := by
    rw [history_run_regressor_trim]
    have hh:=actual_closed_history_run p q truth s₀ r w j
    have heq : (fun i=>(Paper002.closedRun p q truth s₀ r w i).1.1)=θ:=funext hcoords
    rw [heq] at hh
    rw [←hh,show θ j=(Paper002.closedRun p q truth s₀ r w j).1.1 from (hcoords j).symm,
      ←closed_history_phi]
    rfl
  have hgain' (j : ℕ) (hj : j<T) : θ j (Fin.natAdd p 0)≠0 := by
    have hh:=hgain j hj
    change (Paper002.closedRun p q truth s₀ r w j).1.1 (Fin.natAdd p 0)≠0 at hh
    rwa [hcoords j] at hh
  have hb:=hbase e h₀ r w T hr he hgain'
  dsimp only at hb
  dsimp only [θ] at hrun
  simp_rw [hrun] at hb
  have hi : ‖WithLp.toLp 2 (historyVector p q h₀)‖^2=‖WithLp.toLp 2 (physicalHistory p q s₀)‖^2:=
    trimmed_history_energy p q (closedHistory p q s₀)
  rw [hi] at hb
  have hpoint (j : ℕ) : coordinateSquare (Γᵀ*ᵥη j)≤K*coordinateSquare (η j) := by
    have hh:=(GramCov.euclideanOperator Γᵀ).le_opNorm (WithLp.toLp 2 (η j))
    rw [GramCov.euclidean_operator_apply] at hh
    have hs:=pow_le_pow_left₀ (norm_nonneg _) hh 2
    simpa only [coordinate_square_euclidean,mul_pow] using hs
  have hsum : (∑ j ∈ Finset.range T,coordinateSquare (Γᵀ*ᵥη j))≤K*(∑ j ∈ Finset.range T,coordinateSquare (η j)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj=>hpoint j)
  have hd : (∑ j ∈ Finset.range (T-1),‖e (j+1)-e j‖^2)≤
      ∑ j ∈ Finset.range (T-1),coordinateSquare (coordinateVector (e (j+1)-e j)) :=
    Finset.sum_le_sum (fun j hj=>coordinate_norm_square_domination _)
  simp_rw [actual_coordinate_scaling,weighted_coordinate_vector_square]
  apply (hsum.trans (mul_le_mul_of_nonneg_left hb hK)).trans
  have hm:=mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_left hd
    (‖WithLp.toLp 2 (physicalHistory p q s₀)‖^2))
    (∑ j ∈ Finset.range (T-1),(‖(e (j+1)-e j).1‖^2+‖(e j).1‖^2*‖(e (j+1)-e j).2‖^2)*
      (noiseEnvelope ρ (fun j=>w (j-1)) j)^2)) (mul_nonneg hK hC0)
  convert hm using 1 <;> ring

end GramCov.FrozenTracking
