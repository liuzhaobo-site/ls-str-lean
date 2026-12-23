import Paper.ClosedTrackingEstimate
import Paper.CanonicalError

set_option autoImplicit false
set_option maxHeartbeats 2400000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative GramCov.GrowthState
open scoped BigOperators
namespace GramCov.FrozenTracking
open Paper002.Moment.BurstWindow

theorem source_closed_tracking_energy (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hAtruth : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hBtruth : impulseInputPolynomial p q truth=D*Bc)
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q+1)
    (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) (Γ : Mat (p+(q+1))) (Y : ℝ) (hY : 0≤Y) :
    let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW;
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧
      ∀(s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (T : ℕ),
      let e:=fun j=>canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij;
      (∀j,|r j|≤Y)→(∀j<T,‖e j‖≤δ)→
      (∀j<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w j)≠0)→
      let η:=fun j=>Paper002.closedTrajectory p q truth s₀ r w j-
        finitePhi p q (Paper002.closedRun p q truth s₀ r w j).1.1
          (frozenHistory p q truth (Paper002.closedRun p q truth s₀ r w j).1.1 r w j) (r j);
      (∑ j ∈ Finset.range T,coordinateSquare (Γᵀ*ᵥη j))≤C*(‖WithLp.toLp 2 (physicalHistory p q s₀)‖^2+
        (∑ j ∈ Finset.range (T-1),coordinateSquare (coordinateVector (e (j+1)-e j)))+
        ∑ j ∈ Finset.range (T-1),coordinateSquare
          (coordinateScaling (e j)*ᵥcoordinateVector (e (j+1)-e j))*(noiseEnvelope ρ (fun j=>w (j-1)) j)^2) := by
  let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  obtain ⟨δ,C,ρ,hδ,hC,hρ,hρ1,hh⟩:=actual_closed_regressor_tracking_energy p q m k truth D Ac Bc
    hAtruth hBtruth hAc hA hB hsize hTrueA hTrueB hmin S hS W Γ Y hY
  refine ⟨δ,C,ρ,hδ,hC,hρ,hρ1,?_⟩
  intro s₀ r w T
  dsimp only
  let e:=fun j=>canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij
  intro hr he hgain
  have hcoords (j : ℕ) : (Paper002.closedRun p q truth s₀ r w j).1.1=
      perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W (e j)) :=
    (canonical_error_reconstruction p q m k truth _ Ac Bc S W hbij).symm
  have hb:=hh e s₀ r w T hcoords hr he hgain
  dsimp only at hb
  have hreverse (j : ℕ) : perturbedEstimate p q truth
      (actualParameterMap p (q+1) m k Ac Bc S W
        (canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij))=
      (Paper002.closedRun p q truth s₀ r w j).1.1:= (hcoords j).symm
  dsimp only [e] at hb
  simpa only [hreverse] using hb

end GramCov.FrozenTracking
