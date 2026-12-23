import Paper.BurstRegressorEndpoint
import LegacyPaper002.BurstKernelTransfer
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Real Matrix Polynomial Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.FrozenTracking
open GramCov.LocalEnergy GramCov.GrowthState GramCov.SourceWeak Paper002.Moment.BurstWindow

-- latex/main.tex:1034-1055. The actual q=Bc U-Ac Y is a fixed real coordinate pairing of the original regressor.
theorem actual_weak_input_pairing (p q : ℕ) (Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac.natDegree≤p) (hB : Bc.natDegree<q+1)
    (truth : Vec (p+(q+1))) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ) :
    let v : Vec (p+(q+1)):=Fin.append (fun i : Fin p=>-Ac.coeff (i.val+1)) (fun j : Fin (q+1)=>Bc.coeff j.val)
    (polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
      polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) (n:ℤ)=
        Paper002.closedTrajectory p q truth s₀ r w n ⬝ᵥv := by
  dsimp only
  let v : Vec (p+(q+1)):=Fin.append (fun i : Fin p=>-Ac.coeff (i.val+1)) (fun j : Fin (q+1)=>Bc.coeff j.val)
  have hI : impulseInputPolynomial p q v=Bc:=by
    rw [input_polynomial_ofFn]
    simpa only [v,Fin.append_right,Polynomial.toFn] using Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hB
  have hO : impulseOutputPolynomial p q v= -Ac:=by
    rw [output_polynomial_ofFn]
    ext j
    cases j with
    | zero=>simp [Polynomial.coeff_X_mul_zero,hAc]
    | succ j=>
      rw [Polynomial.coeff_X_mul,Polynomial.coeff_neg]
      by_cases hj : j<p
      · simp only [Polynomial.ofFn_coeff_eq_val_of_lt _ hj,v,Fin.append_left]
      · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hj),
          Polynomial.coeff_eq_zero_of_natDegree_lt (show Ac.natDegree<j+1 by omega),neg_zero]
  have hp:=actual_projection_filter_pairing p q truth v s₀ r w n
  rw [hI,hO,map_neg] at hp
  simpa only [Pi.add_apply,Pi.neg_apply,Pi.sub_apply,sub_eq_add_neg,add_comm] using hp.symm

theorem absolute_geometric_from_square (x A b H L : ℝ) (n : ℕ) (hA : 0≤A)
    (hb : 0≤b) (hH : 0≤H) (hL : 0≤L)
    (hx : x^2≤A*b^n*H^2+A*L^2) :
    |x|≤(1+A)*(Real.sqrt b)^n*H+(1+A)*L := by
  have hs : ((Real.sqrt b)^n)^2=b^n:=by rw [←pow_mul,Nat.mul_comm n 2,pow_mul,Real.sq_sqrt hb]
  have hcoef : A≤(1+A)^2:=by nlinarith [sq_nonneg A]
  have hm₀:=mul_le_mul_of_nonneg_right hcoef (mul_nonneg (pow_nonneg hb n) (sq_nonneg H))
  have hm₁:=mul_le_mul_of_nonneg_right hcoef (sq_nonneg L)
  have hpos₀ : 0≤(1+A)*(Real.sqrt b)^n*H:=by positivity
  have hpos₁ : 0≤(1+A)*L:=by positivity
  have hcross:=mul_nonneg hpos₀ hpos₁
  have hx' : x^2≤((1+A)*(Real.sqrt b)^n*H)^2+((1+A)*L)^2:=by
    rw [mul_pow,mul_pow,mul_pow,hs]
    nlinarith only [hx,hm₀,hm₁]
  nlinarith only [hx',hpos₀,hpos₁,hcross,sq_abs x]

theorem source_transition_weak_input_envelope (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (hA : Ac.natDegree≤p) (hBc : Bc.natDegree<q+1) :
    ∃ δ C ρ : ℝ,0<δ ∧ 0<C ∧ 0<ρ ∧ ρ<1 ∧
      ∀(s₀ : ClosedState p q) (r w : ℕ → ℝ) (T : ℕ) (H L : ℝ),0≤H → 0≤L →
      GuoBursts.physicalHistorySquare p q s₀≤H^2 →
      (∀j<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w j)≠0) →
      (∀j<T,‖WithLp.toLp 2 ((Paper002.closedRun p q truth s₀ r w j).1.1-truth)‖≤δ) →
      (∀j<T,(r j)^2+(w j)^2≤L^2) → ∀n<T,
      |(polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
        polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) (n:ℤ)|≤C*ρ^n*H+C*L := by
  obtain ⟨δ,C₀,ρ₀,hδ,hC₀,hρ₀,hρ₀1,hφ⟩:=source_transition_regressor_point_energy p q truth hB
  let v : Vec (p+(q+1)):=Fin.append (fun i : Fin p=>-Ac.coeff (i.val+1)) (fun j : Fin (q+1)=>Bc.coeff j.val)
  let K:=coordinateSquare v
  have hK : 0≤K:=Finset.sum_nonneg (fun i hi=>sq_nonneg _)
  let A:=K*C₀
  have hKA : 0≤A:=mul_nonneg hK hC₀.le
  refine ⟨δ,1+A,Real.sqrt ρ₀,hδ,by positivity,Real.sqrt_pos.mpr hρ₀,
    (Real.sqrt_lt hρ₀.le zero_le_one).mpr (by simpa using hρ₀1),?_⟩
  intro s₀ r w T H L hH hL hphysical hgain hclose hforce n hn
  have hpoint:=hφ s₀ r w T (H^2) (L^2) (sq_nonneg _) (sq_nonneg _) hphysical hgain hclose hforce n hn
  have hcs:=GramCov.dot_square_le_energy (Paper002.closedTrajectory p q truth s₀ r w n) v
  change _≤coordinateSquare (Paper002.closedTrajectory p q truth s₀ r w n)*K at hcs
  have hm:=mul_le_mul_of_nonneg_right hpoint hK
  have hbound : (Paper002.closedTrajectory p q truth s₀ r w n ⬝ᵥv)^2≤A*ρ₀^n*H^2+A*L^2:=by
    dsimp only [A]
    nlinarith only [hcs,hm]
  rw [actual_weak_input_pairing p q Ac Bc hAc hA hBc]
  exact absolute_geometric_from_square _ A ρ₀ H L n hKA hρ₀.le hH hL hbound

end GramCov.FrozenTracking
