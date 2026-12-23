import Paper.BootstrapUpdate

set_option autoImplicit false
set_option maxHeartbeats 2400000
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative GramCov.GrowthState
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking Paper002.Moment.BurstWindow

theorem source_tracking_update_energy (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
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
      ∀(s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (T : ℕ),s₀.1.2.PosDef→
      let e:=fun j=>canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij
      (∀j,|r j|≤Y)→(∀j<T,‖e j‖≤δ)→
      (∀j<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w j)≠0)→
      let η:=fun j=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth s₀ r w j-
        Paper002.closedPhi p q (fixedStateRun p q truth (Paper002.closedRun p q truth s₀ r w j).1.1 r w j) (r j))
      let K:=actualGain (Γᵀ*s₀.1.2*Γ) (fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j)
      let ε:=Paper002.closedResidual p q truth s₀ r w
      let v:=fun j=>GramCov.FrozenDerivative.noiseEnvelope ρ (fun i=>w (i-1)) j
      (∑j∈Finset.range T,coordinateSquare (η j))≤C*(‖WithLp.toLp 2 (physicalHistory p q s₀)‖^2+
        2*(∑j∈Finset.range (T-1),coordinateSquare (K j)*(ε j)^2)+
        2*(∑j∈Finset.range (T-1),coordinateSquare (K j)*(w j)^2)+
        2*(∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j)*ᵥK j)*(ε j)^2*(v j)^2)+
        2*(∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j)*ᵥK j)*(w j)^2*(v j)^2)) := by
  dsimp only
  let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  obtain ⟨δ,C,ρ,hδ,hC,hρ,hρ1,hh⟩:=source_closed_coordinate_tracking_energy p q m k truth D Ac Bc
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW Y hY
  refine ⟨δ,C,ρ,hδ,hC,hρ,hρ1,?_⟩
  intro s₀ r w T hI hr he hgain
  let e:=fun j=>canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij
  let K:=actualGain (Γᵀ*s₀.1.2*Γ) (fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j)
  let ε:=Paper002.closedResidual p q truth s₀ r w
  let v:=fun j=>GramCov.FrozenDerivative.noiseEnvelope ρ (fun i=>w (i-1)) j
  have hinc (j : ℕ) (hj : j<T-1) :
      coordinateSquare (coordinateVector (e (j+1)-e j))≤2*(coordinateSquare (K j)*(ε j)^2+coordinateSquare (K j)*(w j)^2) ∧
      coordinateSquare (coordinateScaling (e j)*ᵥcoordinateVector (e (j+1)-e j))≤
        2*(coordinateSquare (coordinateScaling (e j)*ᵥK j)*(ε j)^2+coordinateSquare (coordinateScaling (e j)*ᵥK j)*(w j)^2):=by
    have hstep:=source_closed_increment_split p q m k truth Ac Bc S W hbij s₀ hI r w j (hgain j (by omega))
    exact split_increment_energies _ _ _ _ _ hstep
  have hu:=Finset.sum_le_sum (fun j (hj : j∈Finset.range (T-1))=>(hinc j (Finset.mem_range.mp hj)).1)
  have hw:=Finset.sum_le_sum (fun j (hj : j∈Finset.range (T-1))=>
    mul_le_mul_of_nonneg_right (hinc j (Finset.mem_range.mp hj)).2 (sq_nonneg (v j)))
  have hb:=hh s₀ r w T hr he hgain
  dsimp only at hb
  have hwu : (∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j)*ᵥcoordinateVector (e (j+1)-e j))*(v j)^2)≤
      2*(∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j)*ᵥK j)*(ε j)^2*(v j)^2)+
      2*(∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j)*ᵥK j)*(w j)^2*(v j)^2):=by
    convert hw using 1
    simp only [mul_add,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  have huu : (∑j∈Finset.range (T-1),coordinateSquare (coordinateVector (e (j+1)-e j)))≤
      2*(∑j∈Finset.range (T-1),coordinateSquare (K j)*(ε j)^2)+
      2*(∑j∈Finset.range (T-1),coordinateSquare (K j)*(w j)^2):=by
    simpa only [mul_add,Finset.sum_add_distrib,Finset.mul_sum] using hu
  have hs:=mul_le_mul_of_nonneg_left (add_le_add huu hwu) hC
  exact hb.trans (by dsimp only [e,v] at hs;linarith)

end GramCov.LocalEnergy
