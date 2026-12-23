import Paper.ActualReferenceUniform
import Paper.SourceReferenceLeverage
import Paper.StoppedNoiseConsequences
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators MatrixOrder
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking Paper002.Moment.BurstWindow

-- main.tex601–606: the same actual stable ratio controls zero-history frozen response and the actual reference leverage.
theorem source_original_reference_leverage (p q m k d : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hB : impulseInputPolynomial p q truth=D*Bc)
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (Γ : Matrix (Fin (p+(q+1))) (Fin d) ℝ) (Y : ℝ) (hY : 0≤Y) :
    ∃δ Cr ρ Clev : ℝ,0<δ ∧ 0≤Cr ∧ 0<ρ ∧ ρ<1 ∧ 0≤Clev ∧
      (∀e : Coordinates m (k+1),‖e‖≤δ→∀a : ℕ,
        |actualReferenceRatioCoefficient p q m k D Ac Bc S W a e|≤Cr*ρ^a) ∧
      ∀(A P : Mat d),A.PosDef→Pᵀ=P→P*P=P→∀(r : ℕ→ℝ),(∀j,|r j|≤Y)→
        ∀H L : ℝ,1≤L→L≤H→(∀x : Vec d,L*coordinateSquare x≤x⬝ᵥ(A*ᵥx))→
        let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
        let lam:=referenceLeverage A P rr H ρ
        (∀N : ℕ,(∑'a : ℕ,ρ^a*((if a≤N then rr (N-a) else (0:Vec d))⬝ᵥ
          ((referenceEnvelope A P rr H N)⁻¹*ᵥ(if a≤N then rr (N-a) else (0:Vec d)))))=lam N ∧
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
          (∀(M : Mat d),M.PosDef→∀c : ℝ,0<c→∀N : ℕ,
            (∀x : Vec d,c*(x⬝ᵥ(referenceEnvelope A P rr H N*ᵥx))≤x⬝ᵥ(M*ᵥx))→
            let zr:=Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth θ r 0 N) (r N)
            zr⬝ᵥ(M⁻¹*ᵥzr)≤(c⁻¹*Cr^2/(1-ρ))*lam N)) := by
  obtain ⟨δ,Cr,ρ,hδ,hCr,hρ,hρ1,hcoeff⟩:=actual_reference_ratio_uniform p q m k D Ac Bc hTrueA hTrueB hmin S W
  obtain ⟨Ct,hCt,htrue⟩:=actual_true_reference_uniform p q truth (by simpa only [hB] using hmin)
  let KΓ:=‖GramCov.euclideanOperator Γᵀ‖
  have hKΓ : 0≤KΓ:=norm_nonneg _
  let B:=(KΓ*Ct*Y)^2
  have hBb : 0≤B:=sq_nonneg _
  obtain ⟨Clog,hClog,hlog⟩:=source_reference_leverage_constants d ρ B hρ.le hρ1 hBb
  let Clev:=Clog+B/(1-ρ)+1
  have hden : 0<1-ρ:=sub_pos.mpr hρ1
  have hClev : 0≤Clev:=by dsimp [Clev];positivity
  have htruth : truth (Fin.natAdd p 0)≠0:=by
    have hh:=hmin 0 (by simp)
    have hc0 : (D*Bc).coeff 0≠0:=by simpa [←Polynomial.coeff_zero_eq_eval_zero] using hh
    rw [←hB,input_polynomial_ofFn,Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.zero_lt_succ q)] at hc0
    exact hc0
  refine ⟨δ,Cr,ρ,Clev,hδ,hCr,hρ,hρ1,hClev,hcoeff,?_⟩
  intro A P hAp hPs hPi r hr H L hL hLH hprior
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
  have hAL : L • (1:Mat d)≤A:=prior_order_from_quadratic A hAp L hprior
  constructor
  · intro N
    refine ⟨reference_leverage_zero_prehistory A P rr H ρ N,
      actual_reference_leverage_nonnegative A P hAp hPs hPi rr H ρ hHp hρ.le N,?_ ,?_⟩
    · exact (actual_reference_leverage_uniform A P hAp hPs hPi rr H ρ L B hHp hρ.le hρ1 hLp hBb hprior hrr N).trans
        (div_le_div_of_nonneg_right (by dsimp [Clev];linarith) hLp.le)
    · have hh:=hlog A P hAp hPs hPi rr H L hL hLH hAL hprior hrr N
      exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [Clev];have hd:=div_nonneg hBb hden.le;linarith)
        (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hLp.le))))
  · intro e he
    intro hgain
    refine ⟨(fun i=>actual_frozen_reference_series p q truth _ r htruth hgain i),?_ ,?_⟩
    · intro N
      exact actual_parameter_reference_convolution p q m k d truth D Ac Bc hA hB S W Γ e r htruth hgain N
    · intro M hM c hc N hstop
      have hz:=actual_parameter_reference_convolution p q m k d truth D Ac Bc hA hB S W Γ e r htruth hgain N
      dsimp only at hz
      rw [hz]
      exact stopped_reference_filter_quadratic A P M hAp hPs hPi hM rr H ρ Cr c hHp hρ hρ1 hCr hc
        (fun j=>actualReferenceRatioCoefficient p q m k D Ac Bc S W j e) (hcoeff e he) N hstop

end GramCov.LocalEnergy
