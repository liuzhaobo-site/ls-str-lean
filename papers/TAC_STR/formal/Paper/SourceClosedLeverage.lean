import Paper.SourceLocalLeverage
import Paper.SourceCoordinateRLS
import Paper.NoiseUpdate

set_option autoImplicit false
set_option maxHeartbeats 2400000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking Paper002.Moment.BurstWindow

theorem source_closed_leverage_bounds (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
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
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) :
    let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    ∃δ Cn Cr ρ : ℝ,0<δ ∧ 0≤Cn ∧ 0≤Cr ∧ 0<ρ ∧ ρ<1 ∧
      ∀(s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (N : ℕ) (c C L H D0 : ℝ),
      let e:=canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w N).1.1 Ac Bc S W hbij
      let A0:=Γᵀ*s₀.1.2*Γ
      let M:=Γᵀ*(Paper002.closedRun p q truth s₀ r w N).1.2*Γ
      let φ:=fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j
      let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
      let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
      let η:=Γᵀ*ᵥ(Paper002.closedTrajectory p q truth s₀ r w N-
        Paper002.closedPhi p q (fixedStateRun p q truth (Paper002.closedRun p q truth s₀ r w N).1.1 r w N) (r N))
      let v:=∑j∈Finset.range N,ρ^(N-(j+1))*|w j|
      s₀.1.2.PosDef→‖e‖≤δ→Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w N)≠0→
      0<c→0≤C→1≤L→L≤H→D0≤L→
      (∀x : Vec (m+(k+1)),L*coordinateSquare x≤x ⬝ᵥ(A0*ᵥx))→
      (∀x : Vec (m+(k+1)),c*(x ⬝ᵥ(referenceEnvelope A0 P rr H N*ᵥx))≤x ⬝ᵥ(M*ᵥx))→
      coordinateVector e ⬝ᵥ(M*ᵥcoordinateVector e)≤C*(D0+Real.log (1+(N:ℝ)/H))→
      Paper002.leverage (Paper002.information A0 φ N) (φ N)≤
        (3*(2*((c+C)/c^2)*Cn+c⁻¹*Cr^2/(1-ρ)+c⁻¹))*
        (v^2/(L+(N:ℝ))+referenceLeverage A0 P rr H ρ N+coordinateSquare η/(L+Real.log (1+(N:ℝ)/H))) ∧
      coordinateSquare (coordinateScaling e*ᵥactualGain A0 φ N)≤
        ((c+C)/(c^2*(L+(N:ℝ))))*Paper002.leverage (Paper002.information A0 φ N) (φ N)/
          (1+Paper002.leverage (Paper002.information A0 φ N) (φ N))^2 := by
  dsimp only
  let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  obtain ⟨δ,Cn,Cr,ρ,hδ,hCn,hCr,hρ,hρ1,hh⟩:=source_actual_local_leverage p q m k truth D Ac Bc
    hmodelA hmodelB hAc hA hB hsize hTrueA hTrueB hmin S hS W
  refine ⟨δ,Cn,Cr,ρ,hδ,hCn,hCr,hρ,hρ1,?_⟩
  intro s₀ r w N c C L H D0 hI he hgain hc hC hL hH hD0 hprior hstop henergy
  let e:=canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w N).1.1 Ac Bc S W hbij
  let A0:=Γᵀ*s₀.1.2*Γ
  let M:=Γᵀ*(Paper002.closedRun p q truth s₀ r w N).1.2*Γ
  let φ:=fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j
  have hA0 : A0.PosDef:=rectangular_congruence_positive Γ s₀.1.2 hI
    (source_coordinate_bijective p q m k Ac Bc S W hbij).1
  have hM : M.PosDef:=source_closed_coordinate_positive p q m k truth Ac Bc S W hbij s₀ hI r w N
  have hcoords : perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)=
      (Paper002.closedRun p q truth s₀ r w N).1.1:=
    canonical_error_reconstruction p q m k truth _ Ac Bc S W hbij
  have hg : perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e) (Fin.natAdd p 0)≠0:=by
    rw [hcoords]
    exact hgain
  have hb:=hh e he r w (Paper002.closedTrajectory p q truth s₀ r w N) A0 M hA0 hM N c C L H D0
    hg hc hC hL hH hD0 hprior hstop henergy
  dsimp only at hb
  rw [hcoords] at hb
  have hi : M=Paper002.information A0 φ N:=source_closed_coordinate_information p q m k truth Ac Bc S W s₀ r w N
  rw [hi] at hb
  exact hb

end GramCov.LocalEnergy
