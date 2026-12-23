import Paper.SourceLocalLeverageCoefficients
import Paper.ActualReferenceUniform
import Paper.StoppedNoiseConsequences
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators MatrixOrder
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking Paper002.Moment.BurstWindow

-- main.tex601–613: one actual Γ, one δ/ρ, genuine reference clock, frozen noise and actual stopped gain.
theorem source_original_reference_and_gain (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (Y : ℝ) (hY : 0≤Y) :
    ∃δ Cn Cr ρ Clev : ℝ,0<δ ∧ 0≤Cn ∧ 0≤Cr ∧ 0<ρ ∧ ρ<1 ∧ 0≤Clev ∧
      (∀e : Coordinates m (k+1),‖e‖≤δ→∀a : ℕ,
        |actualReferenceRatioCoefficient p q m k D Ac Bc S W a e|≤Cr*ρ^a) ∧
      ∀(r : ℕ→ℝ),(∀j,|r j|≤Y)→∀A0 : Mat (m+(k+1)),A0.PosDef→
        ∀H L : ℝ,1≤L→L≤H→(∀x : Vec (m+(k+1)),L*coordinateSquare x≤x⬝ᵥ(A0*ᵥx))→
        let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
        let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
        let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
        let lam:=referenceLeverage A0 P rr H ρ
        (∀N : ℕ,(∑'a : ℕ,ρ^a*((if a≤N then rr (N-a) else (0:Vec (m+(k+1))))⬝ᵥ
          ((referenceEnvelope A0 P rr H N)⁻¹*ᵥ(if a≤N then rr (N-a) else (0:Vec (m+(k+1)))))))=lam N ∧
          0≤lam N ∧ lam N≤Clev/L ∧ (∑j∈Finset.range N,lam j)≤Clev*Real.log (1+(N:ℝ)/L)) ∧
        (∀e : Coordinates m (k+1),‖e‖≤δ→
          let θ:=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)
          θ (Fin.natAdd p 0)≠0→
          (∀i : Fin (p+(q+1)),
            PowerSeries.mk (fun n=>Paper002.closedPhi p q (fixedStateRun p q truth θ r 0 n) (r n) i)=
              (((impulseInputPolynomial p q truth : PowerSeries ℝ)*
                (((1-impulseOutputPolynomial p q truth)*impulseInputPolynomial p q θ-
                  impulseInputPolynomial p q truth*((1-impulseOutputPolynomial p q θ)-1) : ℝ[X]) : PowerSeries ℝ)⁻¹))*
                PowerSeries.mk (fun n=>Paper002.closedPhi p q (fixedStateRun p q truth truth r 0 n) (r n) i)) ∧
          (∀N : ℕ,Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth θ r 0 N) (r N)=
            ∑j∈Finset.range (N+1),actualReferenceRatioCoefficient p q m k D Ac Bc S W (N-j) e • rr j) ∧
          (∀(w : ℕ→ℝ) (φactual : Vec (p+(q+1))) (M : Mat (m+(k+1))),M.PosDef→
            ∀(N : ℕ) (c C D0 : ℝ),0<c→0≤C→D0≤L→
            (∀x : Vec (m+(k+1)),c*(x⬝ᵥ(referenceEnvelope A0 P rr H N*ᵥx))≤x⬝ᵥ(M*ᵥx))→
            coordinateVector e⬝ᵥ(M*ᵥcoordinateVector e)≤C*(D0+Real.log (1+(N:ℝ)/H))→
            let φ:=Γᵀ*ᵥφactual
            let eta:=Γᵀ*ᵥ(φactual-Paper002.closedPhi p q (fixedStateRun p q truth θ r w N) (r N))
            let env:=∑j∈Finset.range N,ρ^(N-(j+1))*|w j|
            let nz:=Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth θ 0 w N) 0
            (‖WithLp.toLp 2 (fun i : Fin m=>nz (Fin.castAdd (k+1) i))‖^2≤Cn*env^2 ∧
              ‖WithLp.toLp 2 (fun i : Fin (k+1)=>nz (Fin.natAdd m i))‖^2≤Cn*‖e.1‖^2*env^2) ∧
            (Paper002.leverage M φ≤
              (3*(2*((c+C)/c^2)*Cn+c⁻¹*Cr^2/(1-ρ)+c⁻¹))*
              (env^2/(L+(N:ℝ))+lam N+coordinateSquare eta/(L+Real.log (1+(N:ℝ)/H))) ∧
            coordinateSquare (coordinateScaling e*ᵥ((1+Paper002.leverage M φ)⁻¹ • (M⁻¹*ᵥφ)))≤
              ((c+C)/(c^2*(L+(N:ℝ))))*Paper002.leverage M φ/(1+Paper002.leverage M φ)^2))) := by
  obtain ⟨δ,Cn,Cr,ρ,hδ,hCn,hCr,hρ,hρ1,hcoeff,hlocal⟩:=
    source_actual_local_leverage_with_coefficients p q m k truth D Ac Bc hmodelA hmodelB hAc hA hB hsize
      hTrueA hTrueB hmin S hS W
  obtain ⟨Ct,hCt,htrue⟩:=actual_true_reference_uniform p q truth (by simpa only [hmodelB] using hmin)
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
  have hPs : Pᵀ=P:=by simp only [P,Matrix.transpose_mul,Matrix.transpose_transpose]
  have hPi : P*P=P:=by
    dsimp only [P]
    rw [Matrix.mul_assoc,←Matrix.mul_assoc (strongEmbedding m (k+1))ᵀ,strong_embedding_isometry,Matrix.one_mul]
  let KΓ:=‖GramCov.euclideanOperator Γᵀ‖
  have hKΓ : 0≤KΓ:=norm_nonneg _
  let B:=(KΓ*Ct*Y)^2
  have hBb : 0≤B:=sq_nonneg _
  obtain ⟨Clog,hClog,hlog⟩:=source_reference_leverage_constants (m+(k+1)) ρ B hρ.le hρ1 hBb
  let Clev:=Clog+B/(1-ρ)+1
  have hden : 0<1-ρ:=sub_pos.mpr hρ1
  have hClev : 0≤Clev:=by dsimp [Clev];positivity
  have htruth : truth (Fin.natAdd p 0)≠0:=by
    have hh:=hmin 0 (by simp)
    have hc0 : (D*Bc).coeff 0≠0:=by simpa [←Polynomial.coeff_zero_eq_eval_zero] using hh
    rw [←hmodelB,input_polynomial_ofFn,Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.zero_lt_succ q)] at hc0
    exact hc0
  refine ⟨δ,Cn,Cr,ρ,Clev,hδ,hCn,hCr,hρ,hρ1,hClev,hcoeff,?_⟩
  intro r hr A0 hA0 H L hL hLH hprior
  dsimp only
  let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
  have hLp : 0<L:=by linarith
  have hHp : 0<H:=hLp.trans_le hLH
  have hrr (j : ℕ) : coordinateSquare (rr j)≤B := by
    have hop:=(GramCov.euclideanOperator Γᵀ).le_opNorm
      (WithLp.toLp 2 (Paper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)))
    rw [GramCov.euclidean_operator_apply] at hop
    have hb:=hop.trans (mul_le_mul_of_nonneg_left (htrue r Y hY hr j) hKΓ)
    rw [coordinate_square_euclidean]
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by dsimp [B];ring)
  have hAL : L • (1:Mat (m+(k+1)))≤A0:=prior_order_from_quadratic A0 hA0 L hprior
  constructor
  · intro N
    refine ⟨reference_leverage_zero_prehistory A0 P rr H ρ N,
      actual_reference_leverage_nonnegative A0 P hA0 hPs hPi rr H ρ hHp hρ.le N,?_ ,?_⟩
    · exact (actual_reference_leverage_uniform A0 P hA0 hPs hPi rr H ρ L B hHp hρ.le hρ1 hLp hBb hprior hrr N).trans
        (div_le_div_of_nonneg_right (by dsimp [Clev];linarith) hLp.le)
    · exact (hlog A0 P hA0 hPs hPi rr H L hL hLH hAL hprior hrr N).trans
        (mul_le_mul_of_nonneg_right (by dsimp [Clev];have hd:=div_nonneg hBb hden.le;linarith)
          (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hLp.le))))
  · intro e he hgain
    refine ⟨(fun i=>actual_frozen_reference_series p q truth _ r htruth hgain i),?_ ,?_⟩
    · intro N
      exact actual_parameter_reference_convolution p q m k (m+(k+1)) truth D Ac Bc hmodelA hmodelB S W Γ e r htruth hgain N
    · intro w φactual M hM N c C D0 hc hC hD0 hstop henergy
      exact hlocal e he r w φactual A0 M hA0 hM N c C L H D0 hgain hc hC hL hLH hD0 hprior hstop henergy

end GramCov.LocalEnergy
