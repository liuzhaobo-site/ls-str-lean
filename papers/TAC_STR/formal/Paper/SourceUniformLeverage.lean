import Paper.SourceClosedLeverage
import Paper.LocalEnergyClosure
import Paper.StoppedPredictability

set_option autoImplicit false
set_option maxHeartbeats 3200000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking Paper002.Moment.BurstWindow

theorem source_closed_uniform_leverage (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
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
    ∃δ Cn Cr ρ Br : ℝ,0<δ ∧ 0≤Cn ∧ 0≤Cr ∧ 0<ρ ∧ ρ<1 ∧ 0≤Br ∧
      ∀(s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (T : ℕ) (c C L H D0 Aenv γ : ℝ),
      let e:=fun j=>canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij
      let A0:=Γᵀ*s₀.1.2*Γ
      let M:=fun j=>Γᵀ*(Paper002.closedRun p q truth s₀ r w j).1.2*Γ
      let φ:=fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j
      let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
      let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
      let ψ:=fun j=>coordinateSquare (Γᵀ*ᵥ(Paper002.closedTrajectory p q truth s₀ r w j-
        Paper002.closedPhi p q (fixedStateRun p q truth (Paper002.closedRun p q truth s₀ r w j).1.1 r w j) (r j)))
      let v:=fun j=>∑i∈Finset.range j,ρ^(j-(i+1))*|w i|
      s₀.1.2.PosDef→0<c→0≤C→1≤L→L≤H→D0≤L→0≤Aenv→γ<1→
      (∀j,|r j|≤Y)→(∀x : Vec (m+(k+1)),L*coordinateSquare x≤x ⬝ᵥ(A0*ᵥx))→
      (∀j<T,‖e j‖≤δ)→(∀j<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w j)≠0)→
      (∀j<T,∀x : Vec (m+(k+1)),c*(x ⬝ᵥ(referenceEnvelope A0 P rr H j*ᵥx))≤x ⬝ᵥ(M j*ᵥx))→
      (∀j<T,coordinateVector (e j) ⬝ᵥ(M j*ᵥcoordinateVector (e j))≤C*(D0+Real.log (1+(j:ℝ)/H)))→
      (∀j<T,(v j)^2≤Aenv*(L+(j:ℝ))^γ)→∀j<T,
      Paper002.leverage (Paper002.information A0 φ j) (φ j)≤
        (3*(2*((c+C)/c^2)*Cn+c⁻¹*Cr^2/(1-ρ)+c⁻¹))*
          (Aenv*L^(γ-1)+(Br/(1-ρ))/L+(∑i∈Finset.range T,ψ i)/L) := by
  dsimp only
  let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
  obtain ⟨δ,Cn,Cr,ρ,hδ,hCn,hCr,hρ,hρ1,hh⟩:=source_closed_leverage_bounds p q m k truth D Ac Bc
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW
  obtain ⟨Br,hBr,hrr⟩:=source_true_reference_coordinate_bound p q (m+(k+1)) truth
    (by simpa only [hmodelB] using hmin) Γ Y hY
  refine ⟨δ,Cn,Cr,ρ,Br,hδ,hCn,hCr,hρ,hρ1,hBr,?_⟩
  intro s₀ r w T c C L H D0 Aenv γ hI hc hC hL hH hD hAe hγ hr hprior he hgain hstop henergy henv
  let A0:=Γᵀ*s₀.1.2*Γ
  let φ:=fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j
  let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
  let ψ:=fun j=>coordinateSquare (Γᵀ*ᵥ(Paper002.closedTrajectory p q truth s₀ r w j-
    Paper002.closedPhi p q (fixedStateRun p q truth (Paper002.closedRun p q truth s₀ r w j).1.1 r w j) (r j)))
  let v:=fun j=>∑i∈Finset.range j,ρ^(j-(i+1))*|w i|
  let h:=fun j=>Paper002.leverage (Paper002.information A0 φ j) (φ j)
  let ell:=fun (j : ℕ)=>Real.log (1+(j:ℝ)/H)
  let Cu:=3*(2*((c+C)/c^2)*Cn+c⁻¹*Cr^2/(1-ρ)+c⁻¹)
  have hCu : 0≤Cu:=by dsimp only [Cu];have hd:=sub_pos.mpr hρ1;positivity
  have hLp : 0<L:=lt_of_lt_of_le zero_lt_one hL
  have hHp : 0<H:=hLp.trans_le hH
  have hA0 : A0.PosDef:=rectangular_congruence_positive Γ s₀.1.2 hI
    (source_coordinate_bijective p q m k Ac Bc S W hbij).1
  have hPs : Pᵀ=P:=by dsimp only [P];rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  have hPi : P*P=P:=by
    dsimp only [P]
    rw [Matrix.mul_assoc,←Matrix.mul_assoc (strongEmbedding m (k+1))ᵀ,strong_embedding_isometry,Matrix.one_mul]
  have hlam (j : ℕ) (_ : j<T) : referenceLeverage A0 P rr H ρ j≤(Br/(1-ρ))/L:=
    actual_reference_leverage_uniform A0 P hA0 hPs hPi rr H ρ L Br hHp hρ.le hρ1 hLp hBr hprior (hrr r hr) j
  have hg (j : ℕ) (hj : j<T) :
      h j≤Cu*((v j)^2/(L+(j:ℝ))+referenceLeverage A0 P rr H ρ j+ψ j/(L+ell j)):=
    (hh s₀ r w j c C L H D0 hI (he j hj) (hgain j hj) hc hC hL hH hD hprior
      (hstop j hj) (henergy j hj)).1
  exact stopped_leverage_uniform_bound h ψ v (fun j=>referenceLeverage A0 P rr H ρ j) T L Aenv
    (Br/(1-ρ)) Cu γ (∑j∈Finset.range T,ψ j) hLp hAe hCu hγ
    (fun j=>Finset.sum_nonneg (fun i hi=>sq_nonneg _)) le_rfl henv hlam ell
    (fun j=>Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hHp.le))) hg

end GramCov.LocalEnergy
