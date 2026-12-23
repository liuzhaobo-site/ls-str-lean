import Paper.SourceEnergyAbsorption
import Paper.LocalEnergyClosure
import Paper.StoppedNoiseConsequences
import Paper.SourceStoppedNoise
import Paper.SourceOrdinaryNoise

set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative GramCov.GrowthState
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking Paper002.Moment.BurstWindow

theorem source_actual_stopped_energy (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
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
    ∃δ Cη Cε E ρbase : ℝ,0<δ ∧ 0≤Cη ∧ 0≤Cε ∧ 0≤E ∧ 0<ρbase ∧ ρbase<1 ∧
      ∀(s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (N : ℕ)
        (L H D0 Cparam Closs c Aenv γ δtest ρ : ℝ),
      let e:=fun j=>canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij
      let A0:=Γᵀ*s₀.1.2*Γ
      let M:=fun j=>Γᵀ*(Paper002.closedRun p q truth s₀ r w j).1.2*Γ
      let φ:=fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j
      let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
      let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
      let K:=actualGain A0 φ
      let h:=fun j=>Paper002.leverage (Paper002.information A0 φ j) (φ j)
      let ε:=Paper002.closedResidual p q truth s₀ r w
      let η:=fun j=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth s₀ r w j-
        Paper002.closedPhi p q (fixedStateRun p q truth (Paper002.closedRun p q truth s₀ r w j).1.1 r w j) (r j))
      let ψ:=fun j=>coordinateSquare (η j)
      let g:=fun j=>coordinateSquare (coordinateScaling (e j)*ᵥK j)
      let keep:=sourceAdmissible (fun j (_ : Unit)=>e j)
        (fun j _=>Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w j))
        (fun j _=>referenceEnvelope A0 P rr H j) (fun j _=>M j)
        (fun _=>D0) (fun _=>H) δtest c Cparam
      let fW:=fun j=>retainedGainWeight (fun (_ : Unit)=>L) γ (fun j _=>ψ j) (fun j _=>g j) keep j ()*(w j)^2
      let Utotal:=∑'j,coordinateSquare (w j • K j)
      let Wtotal:=∑'j,fW j
      let v:=fun j=>∑i∈Finset.range j,ρ^(j-(i+1))*|w i|
      let B:=((Cparam/c)*Aenv*(D0+1)*(1+1/(1-γ)))*L^(γ-1)
      let Rw:=((c+Cparam)/c^2)*Aenv*Closs*(D0+1)*(1+1/((1-γ)/2))*
        (1+(2:ℝ)^((1-γ)/2)*(1-γ)*(1+1/((1-γ)-(1-γ)/2)))*L^(γ-1)
      let Rtotal:=2*Cη*(‖WithLp.toLp 2 (physicalHistory p q s₀)‖^2+
        2*Utotal+2*(Cε*(E+B)*((m+(k+1):ℕ):ℝ)/L)+2*(Aenv*Wtotal)+2*Rw)
      s₀.1.2.PosDef→1≤L→L≤H→0≤D0→D0≤L→0≤Cparam→0≤Closs→0<c→0≤Aenv→γ<1→ρbase≤ρ→
      (∀j,|r j|≤Y)→(∀x : Vec (m+(k+1)),L*coordinateSquare x≤x ⬝ᵥ(A0*ᵥx))→
      (∀j<N,‖e j‖≤min δ δtest)→(∀j<N,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w j)≠0)→
      (∀j<N,coordinateVector (e j) ⬝ᵥ(M j*ᵥcoordinateVector (e j))≤Cparam*(D0+Real.log (1+(j:ℝ)/H)))→
      (∀j<N,∀x : Vec (m+(k+1)),c*(x ⬝ᵥ(referenceEnvelope A0 P rr H j*ᵥx))≤x ⬝ᵥ(M j*ᵥx))→
      (∀j<N,(v j)^2≤Aenv*(L+(j:ℝ))^γ)→
      (∀j≤N-1,(∑i∈Finset.range j,(ε i)^2/(1+h i))≤Closs*(D0+Real.log (1+(j:ℝ)/H)))→
      Summable (fun j=>coordinateSquare (w j • K j))→Summable fW→Rtotal≤L→
      4*Cη*(Cε*E*((m+(k+1):ℕ):ℝ))≤L→
      (∀T≤N,(∑j∈Finset.range T,ψ j)≤Rtotal) ∧ (∀T≤N,(∑j∈Finset.range T,ψ j)≤L) := by
  dsimp only
  let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  obtain ⟨δ,Cη,Cε,E,ρbase,hδ,hCη,hCε,hE,hρbase,hρbase1,hab⟩:=source_actual_tracking_absorption p q m k truth D Ac Bc
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW Y hY
  refine ⟨δ,Cη,Cε,E,ρbase,hδ,hCη,hCε,hE,hρbase,hρbase1,?_⟩
  intro s₀ r w N L H D0 Cparam Closs c Aenv γ δtest ρ
    hI hL hH hD0 hD hCp hCl hc hAe hγ hρ hr hprior he hgain henergy hstop henv hloss hsU hsW hR hlarge
  let e:=fun j=>canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij
  let A0:=Γᵀ*s₀.1.2*Γ
  let M:=fun j=>Γᵀ*(Paper002.closedRun p q truth s₀ r w j).1.2*Γ
  let φ:=fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j
  let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
  let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
  let K:=actualGain A0 φ
  let h:=fun j=>Paper002.leverage (Paper002.information A0 φ j) (φ j)
  let ε:=Paper002.closedResidual p q truth s₀ r w
  let η:=fun j=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth s₀ r w j-
    Paper002.closedPhi p q (fixedStateRun p q truth (Paper002.closedRun p q truth s₀ r w j).1.1 r w j) (r j))
  let ψ:=fun j=>coordinateSquare (η j)
  let g:=fun j=>coordinateSquare (coordinateScaling (e j)*ᵥK j)
  let keep:=sourceAdmissible (fun j (_ : Unit)=>e j)
    (fun j _=>Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w j))
    (fun j _=>referenceEnvelope A0 P rr H j) (fun j _=>M j)
    (fun _=>D0) (fun _=>H) δtest c Cparam
  let fW:=fun j=>retainedGainWeight (fun (_ : Unit)=>L) γ (fun j _=>ψ j) (fun j _=>g j) keep j ()*(w j)^2
  let Utotal:=∑'j,coordinateSquare (w j • K j)
  let Wtotal:=∑'j,fW j
  let v:=fun j=>∑i∈Finset.range j,ρ^(j-(i+1))*|w i|
  let B:=((Cparam/c)*Aenv*(D0+1)*(1+1/(1-γ)))*L^(γ-1)
  let Rw:=((c+Cparam)/c^2)*Aenv*Closs*(D0+1)*(1+1/((1-γ)/2))*
    (1+(2:ℝ)^((1-γ)/2)*(1-γ)*(1+1/((1-γ)-(1-γ)/2)))*L^(γ-1)
  let Rtotal:=2*Cη*(‖WithLp.toLp 2 (physicalHistory p q s₀)‖^2+
    2*Utotal+2*(Cε*(E+B)*((m+(k+1):ℕ):ℝ)/L)+2*(Aenv*Wtotal)+2*Rw)
  have hclosed : ∀T≤N,(∑j∈Finset.range T,ψ j)≤Rtotal := by
    apply prefix_energy_crossing_excluded ψ N L Rtotal hR
    intro T hTN hbefore
    have heT (j : ℕ) (hj : j<T) : ‖e j‖≤δ:=(he j (by omega)).trans (min_le_left _ _)
    have henvT (j : ℕ) (hj : j<T) :
        (∑i∈Finset.range j,ρbase^(j-(i+1))*|w i|)^2≤Aenv*(L+(j:ℝ))^γ:=
      (finite_noise_envelope_square_monotone ρbase ρ hρbase.le hρ w j).trans (henv j (by omega))
    have hUn : (∑j∈Finset.range (T-1),coordinateSquare (K j)*(w j)^2)≤Utotal := by
      have heq : (fun j=>coordinateSquare (K j)*(w j)^2)=(fun j=>coordinateSquare (w j • K j)):=by
        funext j
        rw [Paper002.Moment.BurstWindow.coordinate_square_smul]
        ring
      rw [heq]
      exact hsU.sum_le_tsum (Finset.range (T-1)) (fun j hj=>Finset.sum_nonneg (fun i hi=>sq_nonneg _))
    have hWcommon : (∑j∈Finset.range (T-1),g j*(w j)^2*(v j)^2)≤Aenv*Wtotal:=by
      apply retained_noise_prefix_bound (fun (_ : Unit)=>L) γ (fun j _=>ψ j) (fun j _=>g j)
        (fun j _=>w j) (fun j _=>v j) keep Aenv (T-1) () hAe (zero_le_one.trans hL)
        (fun j=>Finset.sum_nonneg (fun i hi=>sq_nonneg _))
      · intro j hj
        exact ⟨(he j (by omega)).trans (min_le_right _ _),hgain j (by omega),hstop j (by omega),henergy j (by omega)⟩
      · exact hbefore
      · exact fun j hj=>henv j (by omega)
      · exact hsW
    have hWn : (∑j∈Finset.range (T-1),g j*(w j)^2*
        (∑i∈Finset.range j,ρbase^(j-(i+1))*|w i|)^2)≤Aenv*Wtotal := by
      apply LE.le.trans _ hWcommon
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (finite_noise_envelope_square_monotone ρbase ρ hρbase.le hρ w j)
        (mul_nonneg (Finset.sum_nonneg (fun i hi=>sq_nonneg _)) (sq_nonneg _))
    exact hab s₀ r w T L H D0 Cparam Closs c Aenv γ Utotal (Aenv*Wtotal)
      hI hL hH hD0 hD hCp hCl hc hAe hγ hr hprior heT
      (fun j hj=>hgain j (by omega)) (fun j hj=>henergy j (by omega))
      (fun j hj=>hstop j (by omega)) henvT (fun j hj=>hloss j (by omega)) hUn hWn hlarge
  exact ⟨hclosed,fun T hTN=>(hclosed T hTN).trans hR⟩

end GramCov.LocalEnergy
