import Paper.SourceUpdateEnergy
import Paper.SourceGainLoss
import Paper.SourceWeightedLoss
import Paper.EnvelopeComparison

set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative GramCov.GrowthState
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking Paper002.Moment.BurstWindow

theorem source_actual_tracking_absorption (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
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
    ∃δ Cη Cε E ρ : ℝ,0<δ ∧ 0≤Cη ∧ 0≤Cε ∧ 0≤E ∧ 0<ρ ∧ ρ<1 ∧
      ∀(s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (T : ℕ)
        (L H D0 Cparam Closs c Aenv γ Unoise Wnoise : ℝ),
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
      let v:=fun j=>∑i∈Finset.range j,ρ^(j-(i+1))*|w i|
      let B:=((Cparam/c)*Aenv*(D0+1)*(1+1/(1-γ)))*L^(γ-1)
      let R:=((c+Cparam)/c^2)*Aenv*Closs*(D0+1)*(1+1/((1-γ)/2))*
        (1+(2:ℝ)^((1-γ)/2)*(1-γ)*(1+1/((1-γ)-(1-γ)/2)))*L^(γ-1)
      s₀.1.2.PosDef→1≤L→L≤H→0≤D0→D0≤L→0≤Cparam→0≤Closs→0<c→0≤Aenv→γ<1→
      (∀j,|r j|≤Y)→(∀x : Vec (m+(k+1)),L*coordinateSquare x≤x ⬝ᵥ(A0*ᵥx))→
      (∀j<T,‖e j‖≤δ)→(∀j<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w j)≠0)→
      (∀j<T,coordinateVector (e j) ⬝ᵥ(M j*ᵥcoordinateVector (e j))≤Cparam*(D0+Real.log (1+(j:ℝ)/H)))→
      (∀j<T,∀x : Vec (m+(k+1)),c*(x ⬝ᵥ(referenceEnvelope A0 P rr H j*ᵥx))≤x ⬝ᵥ(M j*ᵥx))→
      (∀j<T,(v j)^2≤Aenv*(L+(j:ℝ))^γ)→
      (∀j≤T-1,(∑i∈Finset.range j,(ε i)^2/(1+h i))≤Closs*(D0+Real.log (1+(j:ℝ)/H)))→
      (∑j∈Finset.range (T-1),coordinateSquare (K j)*(w j)^2)≤Unoise→
      (∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j)*ᵥK j)*(w j)^2*(v j)^2)≤Wnoise→
      4*Cη*(Cε*E*((m+(k+1):ℕ):ℝ))≤L→
      (∑j∈Finset.range T,coordinateSquare (η j))≤
        2*Cη*(‖WithLp.toLp 2 (physicalHistory p q s₀)‖^2+
          2*Unoise+2*(Cε*(E+B)*((m+(k+1):ℕ):ℝ)/L)+2*Wnoise+2*R) := by
  dsimp only
  let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  obtain ⟨δt,Cη,ρt,hδt,hCη,hρt,hρt1,ht⟩:=source_tracking_update_energy p q m k truth D Ac Bc
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW Y hY
  obtain ⟨δe,Cε,ρe,hδe,hδe1,hCε,hρe,hρe1,heps⟩:=source_actual_gain_loss p q m k truth D Ac Bc
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW Y hY
  let δ:=min δt δe
  let ρ:=max ρt ρe
  refine ⟨δ,Cη,Cε,δe^2,ρ,lt_min hδt hδe,hCη,hCε,sq_nonneg _,
    lt_of_lt_of_le hρt (le_max_left _ _),max_lt hρt1 hρe1,?_⟩
  intro s₀ r w T L H D0 Cparam Closs c Aenv γ Unoise Wnoise
    hI hL hH hD0 hD hCp hCl hc hAe hγ hr hprior he hgain henergy hstop henv hloss hUn hWn hlarge
  let e:=fun j=>canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij
  let A0:=Γᵀ*s₀.1.2*Γ
  let φ:=fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j
  let K:=actualGain A0 φ
  let ε:=Paper002.closedResidual p q truth s₀ r w
  let η:=fun j=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth s₀ r w j-
    Paper002.closedPhi p q (fixedStateRun p q truth (Paper002.closedRun p q truth s₀ r w j).1.1 r w j) (r j))
  let v:=fun j=>∑i∈Finset.range j,ρ^(j-(i+1))*|w i|
  let B:=((Cparam/c)*Aenv*(D0+1)*(1+1/(1-γ)))*L^(γ-1)
  let R:=((c+Cparam)/c^2)*Aenv*Closs*(D0+1)*(1+1/((1-γ)/2))*
    (1+(2:ℝ)^((1-γ)/2)*(1-γ)*(1+1/((1-γ)-(1-γ)/2)))*L^(γ-1)
  let St:=∑j∈Finset.range T,coordinateSquare (η j)
  let A:=Cε*(δe^2+B)*((m+(k+1):ℕ):ℝ)/L
  let b:=Cε*δe^2*((m+(k+1):ℕ):ℝ)
  have hLp : 0<L:=lt_of_lt_of_le zero_lt_one hL
  have heT (j : ℕ) (hj : j<T) : ‖e j‖≤δt:=(he j hj).trans (min_le_left _ _)
  have heE (j : ℕ) (hj : j<T) : ‖e j‖≤δe:=(he j hj).trans (min_le_right _ _)
  have henvE (j : ℕ) (hj : j<T) :
      (∑i∈Finset.range j,ρe^(j-(i+1))*|w i|)^2≤Aenv*(L+(j:ℝ))^γ:=
    (finite_noise_envelope_square_monotone ρe ρ hρe.le (le_max_right _ _) w j).trans (henv j hj)
  have hordinary:=heps s₀ r w T L H D0 Cparam c Aenv γ hI hL hH hD0 hD hCp hc hAe hγ
    hr hprior heE hgain henergy hstop henvE
  have hweighted:=source_actual_weighted_gain_loss p q m k truth Ac Bc S W hbij s₀ hI r w T 0
    L H D0 Cparam Closs c Aenv ρ γ hL hH hD0 hD hCp hCl hc hAe hγ hprior
    (fun j hj=>henergy j (by omega)) (fun j hj=>hstop j (by omega))
    (fun j hj=>henv j (by omega)) hloss
  simp only [Nat.add_zero] at hweighted
  have htrack:=ht s₀ r w T hI hr heT hgain
  dsimp only at htrack hordinary hweighted
  simp only [shifted_noise_envelope_identity] at htrack
  have hmono (j : ℕ) :
      (∑i∈Finset.range j,ρt^(j-(i+1))*|w i|)^2≤(v j)^2:=
    finite_noise_envelope_square_monotone ρt ρ hρt.le (le_max_left _ _) w j
  have hg (j : ℕ) : 0≤coordinateSquare (coordinateScaling (e j)*ᵥK j):=
    Finset.sum_nonneg (fun i hi=>sq_nonneg _)
  have hwl : (∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j)*ᵥK j)*(ε j)^2*
      (∑i∈Finset.range j,ρt^(j-(i+1))*|w i|)^2)≤
      ∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j)*ᵥK j)*(ε j)^2*(v j)^2:=
    Finset.sum_le_sum (fun j hj=>mul_le_mul_of_nonneg_left (hmono j) (mul_nonneg (hg j) (sq_nonneg _)))
  have hwn : (∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j)*ᵥK j)*(w j)^2*
      (∑i∈Finset.range j,ρt^(j-(i+1))*|w i|)^2)≤
      ∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j)*ᵥK j)*(w j)^2*(v j)^2:=
    Finset.sum_le_sum (fun j hj=>mul_le_mul_of_nonneg_left (hmono j) (mul_nonneg (hg j) (sq_nonneg _)))
  have hfirst : (∑j∈Finset.range (T-1),coordinateSquare (K j)*(ε j)^2)≤A+b*St/L:=by
    exact hordinary.trans_eq (by dsimp only [A,b,St,B,e,η,K,ε,A0,φ,Γ];ring)
  have hlast : (∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j)*ᵥK j)*(ε j)^2*
      (∑i∈Finset.range j,ρt^(j-(i+1))*|w i|)^2)≤R:=hwl.trans hweighted
  have hnlast : (∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j)*ᵥK j)*(w j)^2*
      (∑i∈Finset.range j,ρt^(j-(i+1))*|w i|)^2)≤Wnoise:=hwn.trans hWn
  have hSt : 0≤St:=Finset.sum_nonneg (fun j hj=>Finset.sum_nonneg (fun i hi=>sq_nonneg _))
  have hb : St≤Cη*(‖WithLp.toLp 2 (physicalHistory p q s₀)‖^2+2*Unoise+2*(A+b*St/L)+2*Wnoise+2*R):=by
    exact htrack.trans (mul_le_mul_of_nonneg_left (by linarith only [hfirst,hUn,hlast,hnlast]) hCη)
  exact tracking_bootstrap_absorption St _ Unoise A Wnoise R Cη b L hSt hLp hb hlarge

end GramCov.LocalEnergy
