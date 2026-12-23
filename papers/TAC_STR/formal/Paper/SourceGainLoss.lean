import Paper.SourceResidualApplication
import Paper.LocalLossBudget
import Paper.StoppedBlockGain
import Paper.SourceCoordinateRLS

set_option autoImplicit false
set_option maxHeartbeats 3200000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking Paper002.Moment.BurstWindow

theorem source_actual_gain_loss (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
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
    ∃δ Cε ρ : ℝ,0<δ ∧ δ≤1 ∧ 0≤Cε ∧ 0<ρ ∧ ρ<1 ∧
      ∀(s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (T : ℕ) (L H D0 C c Aenv γ : ℝ),
      let e:=fun j=>canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij
      let A0:=Γᵀ*s₀.1.2*Γ
      let M:=fun j=>Γᵀ*(Paper002.closedRun p q truth s₀ r w j).1.2*Γ
      let φ:=fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j
      let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
      let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
      let v:=fun j=>∑i∈Finset.range j,ρ^(j-(i+1))*|w i|
      let ψ:=fun j=>coordinateSquare (Γᵀ*ᵥ(Paper002.closedTrajectory p q truth s₀ r w j-
        Paper002.closedPhi p q (fixedStateRun p q truth (Paper002.closedRun p q truth s₀ r w j).1.1 r w j) (r j)))
      let B:=((C/c)*Aenv*(D0+1)*(1+1/(1-γ)))*L^(γ-1)
      s₀.1.2.PosDef→1≤L→L≤H→0≤D0→D0≤L→0≤C→0<c→0≤Aenv→γ<1→
      (∀j,|r j|≤Y)→(∀x : Vec (m+(k+1)),L*coordinateSquare x≤x ⬝ᵥ(A0*ᵥx))→
      (∀j<T,‖e j‖≤δ)→(∀j<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w j)≠0)→
      (∀j<T,coordinateVector (e j) ⬝ᵥ(M j*ᵥcoordinateVector (e j))≤C*(D0+Real.log (1+(j:ℝ)/H)))→
      (∀j<T,∀x : Vec (m+(k+1)),c*(x ⬝ᵥ(referenceEnvelope A0 P rr H j*ᵥx))≤x ⬝ᵥ(M j*ᵥx))→
      (∀j<T,(v j)^2≤Aenv*(L+(j:ℝ))^γ)→
      (∑j∈Finset.range (T-1),coordinateSquare (actualGain A0 φ j)*(Paper002.closedResidual p q truth s₀ r w j)^2)≤
        Cε*(δ^2+B)*((m+(k+1):ℕ):ℝ)/L+
          Cε*δ^2*((m+(k+1):ℕ):ℝ)/L*(∑j∈Finset.range T,ψ j) := by
  dsimp only
  let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  obtain ⟨δ,Cε,ρ,hδ,hδ1,hCε,hρ,hρ1,hh⟩:=source_actual_ce_residual_bound p q m k truth D Ac Bc
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW Y hY
  refine ⟨δ,Cε,ρ,hδ,hδ1,hCε,hρ,hρ1,?_⟩
  intro s₀ r w T L H D0 C c Aenv γ hI hL hH hD0 hD hC hc hAenv hγ hr hprior he hgain henergy hstop henv
  let e:=fun j=>canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij
  let A0:=Γᵀ*s₀.1.2*Γ
  let M:=fun j=>Γᵀ*(Paper002.closedRun p q truth s₀ r w j).1.2*Γ
  let φ:=fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j
  let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
  let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
  let v:=fun j=>∑i∈Finset.range j,ρ^(j-(i+1))*|w i|
  let ψ:=fun j=>coordinateSquare (Γᵀ*ᵥ(Paper002.closedTrajectory p q truth s₀ r w j-
    Paper002.closedPhi p q (fixedStateRun p q truth (Paper002.closedRun p q truth s₀ r w j).1.1 r w j) (r j)))
  let g:=fun j=>coordinateSquare (actualGain A0 φ j)
  let b:=fun j=>‖(e j).1‖^2*(v j)^2
  let ε:=Paper002.closedResidual p q truth s₀ r w
  let B:=((C/c)*Aenv*(D0+1)*(1+1/(1-γ)))*L^(γ-1)
  have hLp : 0<L:=lt_of_lt_of_le zero_lt_one hL
  have hBnon : 0≤B:=by dsimp only [B];have hgm : 0<1-γ:=sub_pos.mpr hγ;positivity
  have hA0 : A0.PosDef:=rectangular_congruence_positive Γ s₀.1.2 hI
    (source_coordinate_bijective p q m k Ac Bc S W hbij).1
  have hψ (j : ℕ) : 0≤ψ j:=Finset.sum_nonneg (fun i hi=>sq_nonneg _)
  have hg (j : ℕ) : 0≤g j:=Finset.sum_nonneg (fun i hi=>sq_nonneg _)
  have hbudget : (∑j∈Finset.range (T-1),g j)≤((m+(k+1):ℕ):ℝ)/L:=
    (actual_gain_prefix_budget A0 φ hA0 (T-1)).trans (prior_inverse_trace_bound A0 hA0 L hLp hprior)
  have heta : (∑j∈Finset.range (T-1),ψ j)≤∑j∈Finset.range T,ψ j:=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le T 1)) (fun j hj hnot=>hψ j)
  have hce (j : ℕ) (hj : j<T-1) : (ε j)^2≤Cε*(δ^2+b j+δ^2*ψ j):=by
    exact hh (Paper002.closedRun p q truth s₀ r w j) r w j hr (he j (by omega)) (hgain j (by omega))
  have hb (j : ℕ) (hj : j<T-1) : b j≤B:=by
    have hMj : (M j).PosDef:=source_closed_coordinate_positive p q m k truth Ac Bc S W hbij s₀ hI r w j
    have hs:=actual_stopped_block_gain m (k+1) A0 (M j) hMj rr j (e j) (φ j) c C L H D0
      hc hC hLp hH hD hprior (hstop j (by omega)) (henergy j (by omega))
    have hβ : ‖(e j).1‖^2≤(C/c)*(D0+Real.log (1+(j:ℝ)/H))/(L+(j:ℝ)):=by
      exact hs.1.trans_eq (by simp only [div_eq_mul_inv,_root_.mul_inv_rev];ring)
    exact parameter_noise_uniform L H D0 (j:ℝ) γ (C/c) Aenv ‖(e j).1‖ (v j)
      hLp hH hD0 (Nat.cast_nonneg _) hγ (div_nonneg hC hc.le) hAenv hβ (henv j (by omega))
  have hout:=gain_loss_prefix_budget g ε b ψ (T-1) Cε δ B (((m+(k+1):ℕ):ℝ)/L)
    (∑j∈Finset.range T,ψ j) hCε hBnon hg hψ hbudget heta hce hb
  exact hout.trans_eq (by ring)

end GramCov.LocalEnergy
