import Paper.SourceCoordinateNoise
import Paper.StoppedBlockLeverage
import Paper.FrozenReferenceFilter

set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking Paper002.Moment.BurstWindow

theorem source_actual_local_leverage_with_coefficients (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) :
    ∃δ Cn Cr ρ : ℝ,0<δ ∧ 0≤Cn ∧ 0≤Cr ∧ 0<ρ ∧ ρ<1 ∧
      (∀e : Coordinates m (k+1),‖e‖≤δ→∀j : ℕ,
        |actualReferenceRatioCoefficient p q m k D Ac Bc S W j e|≤Cr*ρ^j) ∧
      ∀e : Coordinates m (k+1),‖e‖≤δ→
      ∀(r w : ℕ→ℝ) (φactual : Vec (p+(q+1))) (A0 M : Mat (m+(k+1)))
        (hA0 : A0.PosDef) (hM : M.PosDef) (N : ℕ) (c C L H D0 : ℝ),
      let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
      let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
      let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
      let θ:=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)
      let φ:=Γᵀ*ᵥφactual
      let η:=Γᵀ*ᵥ(φactual-Paper002.closedPhi p q (fixedStateRun p q truth θ r w N) (r N))
      let v:=∑j∈Finset.range N,ρ^(N-(j+1))*|w j|
      θ (Fin.natAdd p 0)≠0→0<c→0≤C→1≤L→L≤H→D0≤L→
      (∀x : Vec (m+(k+1)),L*coordinateSquare x≤x ⬝ᵥ(A0*ᵥx))→
      (∀x : Vec (m+(k+1)),c*(x ⬝ᵥ(referenceEnvelope A0 P rr H N*ᵥx))≤x ⬝ᵥ(M*ᵥx))→
      coordinateVector e ⬝ᵥ(M*ᵥcoordinateVector e)≤C*(D0+Real.log (1+(N:ℝ)/H))→
      let nz:=Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth θ 0 w N) 0
      (‖WithLp.toLp 2 (fun i : Fin m=>nz (Fin.castAdd (k+1) i))‖^2≤Cn*v^2 ∧
        ‖WithLp.toLp 2 (fun i : Fin (k+1)=>nz (Fin.natAdd m i))‖^2≤Cn*‖e.1‖^2*v^2) ∧
      (Paper002.leverage M φ≤
        (3*(2*((c+C)/c^2)*Cn+c⁻¹*Cr^2/(1-ρ)+c⁻¹))*
        (v^2/(L+(N:ℝ))+referenceLeverage A0 P rr H ρ N+
          coordinateSquare η/(L+Real.log (1+(N:ℝ)/H))) ∧
      coordinateSquare (coordinateScaling e*ᵥ((1+Paper002.leverage M φ)⁻¹ • (M⁻¹*ᵥφ)))≤
        ((c+C)/(c^2*(L+(N:ℝ))))*Paper002.leverage M φ/(1+Paper002.leverage M φ)^2) := by
  obtain ⟨δn,Cn,ρn,hδn,hCn,hρn,hρn1,hnoise⟩:=source_strong_weak_noise_bound p q m k D Ac Bc
    hAc hA hB hsize hTrueA hTrueB hmin S hS W
  obtain ⟨δr,Cr,ρr,hδr,hCr,hρr,hρr1,hcoef⟩:=actual_reference_ratio_uniform p q m k D Ac Bc
    hTrueA hTrueB hmin S W
  let ρ:=max ρn ρr
  have hρ : 0<ρ:=hρn.trans_le (le_max_left _ _)
  have hρ1 : ρ<1:=max_lt hρn1 hρr1
  have htruth : truth (Fin.natAdd p 0)≠0:=by
    have hh:=hmin 0 (by simp)
    have hc0 : (D*Bc).coeff 0≠0:=by simpa [←Polynomial.coeff_zero_eq_eval_zero] using hh
    rw [←hmodelB,input_polynomial_ofFn,Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.zero_lt_succ q)] at hc0
    exact hc0
  refine ⟨min δn δr,Cn,Cr,ρ,lt_min hδn hδr,hCn,hCr,hρ,hρ1,?_ ,?_⟩
  · intro e he j
    exact (hcoef e (he.trans (min_le_right _ _)) j).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρr.le (le_max_right _ _) j) hCr)
  intro e he r w φactual A0 M hA0 hM N c C L H D0
  dsimp only
  intro hgain hc hC hL hH hD0 hprior hstop henergy
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let θ:=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)
  let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
  let n:=Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth θ 0 w N) 0
  let ns : EuclideanSpace ℝ (Fin m):=WithLp.toLp 2 (fun i=>n (Fin.castAdd (k+1) i))
  let nw : EuclideanSpace ℝ (Fin (k+1)):=WithLp.toLp 2 (fun i=>n (Fin.natAdd m i))
  let η:=Γᵀ*ᵥ(φactual-Paper002.closedPhi p q (fixedStateRun p q truth θ r w N) (r N))
  let v:=∑j∈Finset.range N,ρ^(N-(j+1))*|w j|
  let vn:=∑j∈Finset.range N,ρn^(N-(j+1))*|w j|
  let g:=fun j=>actualReferenceRatioCoefficient p q m k D Ac Bc S W j e
  have hsplit : coordinateVector (ns,nw)=n:=by
    ext i
    refine Fin.addCases (fun a=>?_) (fun a=>?_) i <;>
      simp only [coordinateVector,Fin.append_left,Fin.append_right,ns,nw,PiLp.toLp_apply]
    all_goals rfl
  have hn:=hnoise e (he.trans (min_le_left _ _)) truth w hmodelA hmodelB hgain N
  have henv : vn≤v:=finite_noise_envelope_monotone ρn ρ hρn.le (le_max_left _ _) w N
  have hvn : 0≤vn:=Finset.sum_nonneg (fun j hj=>mul_nonneg (pow_nonneg hρn.le _) (abs_nonneg _))
  have hp : vn^2≤v^2:=pow_le_pow_left₀ hvn henv 2
  have hns : ‖ns‖^2≤Cn*v^2:=hn.1.trans (mul_le_mul_of_nonneg_left hp hCn)
  have hnw : ‖nw‖^2≤Cn*‖e.1‖^2*v^2:=hn.2.trans
    (mul_le_mul_of_nonneg_left hp (mul_nonneg hCn (sq_nonneg _)))
  have hg : ∀j,|g j|≤Cr*ρ^j:=by
    intro j
    exact (hcoef e (he.trans (min_le_right _ _)) j).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρr.le (le_max_right _ _) j) hCr)
  have hconv:=actual_projected_frozen_reference p q (m+(k+1)) truth θ Γ r htruth hgain N
  dsimp only at hconv
  have hAh : 1-impulseOutputPolynomial p q θ-1=
      D*Ac+outputIncrement p (actualParameterMap p (q+1) m k Ac Bc S W e).1:=by
    rw [show θ=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e) from rfl,
      perturbed_output_polynomial,hmodelA]
    ring
  rw [hmodelA,hmodelB,show θ=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e) from rfl,
    perturbed_input_polynomial,hmodelB,
    ←show θ=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e) from rfl,hAh] at hconv
  have hr : Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth θ r 0 N) (r N)=
      ∑j∈Finset.range (N+1),g (N-j) • rr j:=by
    simpa only [g,rr,actualReferenceRatioCoefficient,Polynomial.coe_mul] using hconv
  have hφ : Γᵀ*ᵥφactual=coordinateVector (ns,nw)+(∑j∈Finset.range (N+1),g (N-j) • rr j)+η:=by
    rw [hsplit,←hr]
    dsimp only [η,n]
    rw [Matrix.mulVec_sub,frozen_regressor_additive_split p q truth θ r w hgain N,Matrix.mulVec_add]
    abel
  refine ⟨⟨hns,hnw⟩,?_⟩
  exact actual_stopped_block_leverage m (k+1) A0 M hA0 hM rr N e (Γᵀ*ᵥφactual) η ns nw
    c C Cn Cr ρ L H D0 v hc hC hCn hCr hρ hρ1 hL hH hD0 hprior hstop henergy hns hnw g hg hφ

end GramCov.LocalEnergy
