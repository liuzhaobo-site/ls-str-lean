import Paper.SourceCoordinateRLS
import Paper.StoppedBlockGain
import Paper.LogWeightedLoss
import Paper.NoiseUpdate

set_option autoImplicit false
set_option maxHeartbeats 2400000
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking

theorem source_actual_weighted_gain_loss (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Paper002.ClosedState p q) (hI : s₀.1.2.PosDef) (r w : ℕ→ℝ) (T b : ℕ)
    (L H D0 Cparam Closs c Aenv ρ γ : ℝ)
    (hL : 1≤L) (hH : L≤H) (hD0 : 0≤D0) (hD : D0≤L)
    (hCp : 0≤Cparam) (hCl : 0≤Closs) (hc : 0<c) (hAe : 0≤Aenv) (hγ : γ<1) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let A0:=Γᵀ*s₀.1.2*Γ
    let M:=fun j=>Γᵀ*(Paper002.closedRun p q truth s₀ r w j).1.2*Γ
    let e:=fun j=>canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij
    let φ:=fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j
    let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
    let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
    let K:=actualGain A0 φ
    let h:=fun j=>Paper002.leverage (Paper002.information A0 φ j) (φ j)
    let ε:=Paper002.closedResidual p q truth s₀ r w
    let v:=fun j=>∑i∈Finset.range (j+b),ρ^(j+b-(i+1))*|w i|
    (∀x : Vec (m+(k+1)),L*coordinateSquare x≤x ⬝ᵥ(A0*ᵥx))→
    (∀j<T-1,coordinateVector (e j) ⬝ᵥ(M j*ᵥcoordinateVector (e j))≤Cparam*(D0+Real.log (1+(j:ℝ)/H)))→
    (∀j<T-1,∀x : Vec (m+(k+1)),c*(x ⬝ᵥ(referenceEnvelope A0 P rr H j*ᵥx))≤x ⬝ᵥ(M j*ᵥx))→
    (∀j<T-1,(v j)^2≤Aenv*(L+(j:ℝ))^γ)→
    (∀j≤T-1,(∑i∈Finset.range j,(ε i)^2/(1+h i))≤Closs*(D0+Real.log (1+(j:ℝ)/H)))→
    (∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j)*ᵥK j)*(ε j)^2*(v j)^2)≤
      ((c+Cparam)/c^2)*Aenv*Closs*(D0+1)*(1+1/((1-γ)/2))*
        (1+(2:ℝ)^((1-γ)/2)*(1-γ)*(1+1/((1-γ)-(1-γ)/2)))*L^(γ-1) := by
  dsimp only
  intro hprior henergy hstop henv hloss
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let A0:=Γᵀ*s₀.1.2*Γ
  let M:=fun j=>Γᵀ*(Paper002.closedRun p q truth s₀ r w j).1.2*Γ
  let e:=fun j=>canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij
  let φ:=fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j
  let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
  let K:=actualGain A0 φ
  let h:=fun j=>Paper002.leverage (Paper002.information A0 φ j) (φ j)
  let ε:=Paper002.closedResidual p q truth s₀ r w
  let v:=fun j=>∑i∈Finset.range (j+b),ρ^(j+b-(i+1))*|w i|
  let g:=fun j=>coordinateSquare (coordinateScaling (e j)*ᵥK j)
  have hLp : 0<L:=lt_of_lt_of_le zero_lt_one hL
  have hA0 : A0.PosDef:=rectangular_congruence_positive Γ s₀.1.2 hI
    (source_coordinate_bijective p q m k Ac Bc S W hbij).1
  have hh (j : ℕ) (hj : j<T-1) : 0≤h j:=
    Paper002.leverage_nonnegative _ _ (Paper002.information_positive_all A0 φ hA0 j)
  have hg (j : ℕ) (hj : j<T-1) : 0≤g j:=Finset.sum_nonneg (fun i hi=>sq_nonneg _)
  have hgb (j : ℕ) (hj : j<T-1) : g j≤((c+Cparam)/c^2)*h j/((L+(j:ℝ))*(1+h j)^2):=by
    have hMj : (M j).PosDef:=source_closed_coordinate_positive p q m k truth Ac Bc S W hbij s₀ hI r w j
    have hs:=actual_stopped_block_gain m (k+1) A0 (M j) hMj rr j (e j) (φ j) c Cparam L H D0
      hc hCp hLp hH hD hprior (hstop j hj) (henergy j hj)
    have hi : M j=Paper002.information A0 φ j:=source_closed_coordinate_information p q m k truth Ac Bc S W s₀ r w j
    have hb:=hs.2.2
    rw [hi] at hb
    exact hb.trans_eq (by simp only [div_eq_mul_inv,_root_.mul_inv_rev];ring)
  exact source_weighted_gain_loss L H γ Closs D0 ((c+Cparam)/c^2) Aenv hL hH hγ hCl hD0
    (by positivity) hAe ε h v g (T-1) hh hg hgb henv hloss

end GramCov.LocalEnergy
