import Paper.SourceResidual
import Paper.ActualReferenceUniform

set_option autoImplicit false
set_option maxHeartbeats 2400000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking Paper002.Moment.BurstWindow

theorem source_actual_ce_residual_bound (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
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
    ∃δ C ρ : ℝ,0<δ ∧ δ≤1 ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧
      ∀(s : Paper002.ClosedState p q) (r w : ℕ→ℝ) (N : ℕ),
      let e:=canonicalError p q m k truth s.1.1 Ac Bc S W hbij
      (∀j,|r j|≤Y)→‖e‖≤δ→Paper002.closedGain p q s≠0→
      let η:=Γᵀ*ᵥ(Paper002.closedPhi p q s (r N)-
        Paper002.closedPhi p q (fixedStateRun p q truth s.1.1 r w N) (r N))
      let v:=∑j∈Finset.range N,ρ^(N-(j+1))*|w j|
      (Paper002.closedPhi p q s (r N) ⬝ᵥtruth-r N)^2≤
        C*(δ^2+‖e.1‖^2*v^2+δ^2*coordinateSquare η) := by
  dsimp only
  let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  obtain ⟨δn,Cn,ρ,hδn,hCn,hρ,hρ1,hnoise⟩:=source_strong_weak_noise_bound p q m k D Ac Bc
    hAc hA hB hsize hTrueA hTrueB hmin S hS W
  obtain ⟨δr,Cr,hδr,hCr,href⟩:=source_frozen_reference_uniform p q m k (m+(k+1)) truth D Ac Bc
    hmodelA hmodelB hTrueA hTrueB hmin S W Γ
  let δ:=min δn (min δr 1)
  let R:=(Cr*Y)^2
  let C:=12*Cn+6*R+6
  have hδ : 0<δ:=lt_min hδn (lt_min hδr zero_lt_one)
  have hδ1 : δ≤1:=(min_le_right _ _).trans (min_le_right _ _)
  have hR : 0≤R:=sq_nonneg _
  refine ⟨δ,C,ρ,hδ,hδ1,by dsimp only [C];positivity,hρ,hρ1,?_⟩
  intro s r w N hr he hgain
  let e:=canonicalError p q m k truth s.1.1 Ac Bc S W hbij
  let φ:=Paper002.closedPhi p q s (r N)
  let n:=Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth s.1.1 0 w N) 0
  let ns : EuclideanSpace ℝ (Fin m):=WithLp.toLp 2 (fun i=>n (Fin.castAdd (k+1) i))
  let nw : EuclideanSpace ℝ (Fin (k+1)):=WithLp.toLp 2 (fun i=>n (Fin.natAdd m i))
  let ref:=Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth s.1.1 r 0 N) (r N)
  let η:=Γᵀ*ᵥ(φ-Paper002.closedPhi p q (fixedStateRun p q truth s.1.1 r w N) (r N))
  let v:=∑j∈Finset.range N,ρ^(N-(j+1))*|w j|
  have hcoords : perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)=s.1.1:=
    canonical_error_reconstruction p q m k truth s.1.1 Ac Bc S W hbij
  have hg : perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e) (Fin.natAdd p 0)≠0:=by
    rw [hcoords]
    exact hgain
  have hn:=hnoise e (he.trans (min_le_left _ _)) truth w hmodelA hmodelB hg N
  dsimp only at hn
  rw [hcoords] at hn
  have hr0:=href e (he.trans ((min_le_right _ _).trans (min_le_left _ _))) r Y hY hr hg N
  dsimp only at hr0
  rw [hcoords] at hr0
  have hrefsq : coordinateSquare ref≤R:=by
    rw [coordinate_square_euclidean]
    exact pow_le_pow_left₀ (norm_nonneg _) hr0 2
  have hsplit : coordinateVector (ns,nw)=n:=by
    ext i
    refine Fin.addCases (fun a=>?_) (fun a=>?_) i <;>
      simp only [coordinateVector,Fin.append_left,Fin.append_right,ns,nw]
    all_goals rfl
  have hφ : Γᵀ*ᵥφ=coordinateVector (ns,nw)+ref+η:=by
    rw [hsplit]
    dsimp only [n,ref,η]
    rw [Matrix.mulVec_sub,frozen_regressor_additive_split p q truth s.1.1 r w hgain N,Matrix.mulVec_add]
    abel
  have hb:=split_residual_square (Γᵀ*ᵥφ) ref η e ns nw Cn R v δ hCn hR hδ.le hδ1 he hn.1 hn.2 hrefsq hφ
  have hc:=source_ce_coordinate_residual p q m k truth Ac Bc S W hbij s (r N) hgain
  dsimp only at hc
  rw [hc,neg_sq]
  change ((Γᵀ*ᵥφ) ⬝ᵥcoordinateVector e)^2≤C*(δ^2+‖e.1‖^2*v^2+δ^2*coordinateSquare η)
  have heta : 0≤coordinateSquare η:=Finset.sum_nonneg (fun i hi=>sq_nonneg _)
  have ha:=mul_nonneg (show 0≤6*R+6 by positivity) (mul_nonneg (sq_nonneg ‖e.1‖) (sq_nonneg v))
  have hbb:=mul_nonneg (show 0≤12*Cn+6 by positivity) (sq_nonneg δ)
  have hcc:=mul_nonneg (show 0≤12*Cn+6*R by positivity) (mul_nonneg (sq_nonneg δ) heta)
  dsimp only [C]
  nlinarith only [hb,ha,hbb,hcc]

end GramCov.LocalEnergy
