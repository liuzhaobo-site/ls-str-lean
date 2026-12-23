import Paper.BurstCrossIncrement
import Paper.BurstCrossScales
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Real Matrix Polynomial PowerSeries Filter Asymptotics Paper002 Paper002.Moment
open scoped BigOperators Topology
namespace GramCov.RecordMeasure
open GramCov.SourceWeak GramCov.LocalEnergy Paper002.Moment.BurstWindow

-- latex/main.tex:995-1003. Original selected times and the same good burst event retain the entire prior Z.
theorem source_actual_after_burst_cross_small (p q m k d scaleOrder : ℕ) (Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (truth : Vec (p+(q+1))) (s₀ : ClosedState p q) (r w : ℕ → ℝ)
    (F : GramCov.RLS.Mat m) (c : Vec m) (hc : ∀i,Summable (fun j=>|((F^j)*ᵥc) i|))
    (γ γ₁ K τ : ℝ) (hγ : 0≤γ) (hγγ₁ : γ<γ₁) (hK : 0≤K) (hτ : 0≤τ) (hτ1 : τ≤1)
    (hw : ∀j,(w j)^2≤K*(1+(j:ℝ))^γ)
    (ξ : ℕ → Vec m) (Cξ : ℝ) (hCξ : 0≤Cξ) (hξ : ∀j,‖WithLp.toLp 2 (ξ j)‖≤Cξ*τ^j)
    (Zprior : Matrix (Fin m) (Fin (k+1)) ℝ) (B : ℝ) (hB0 : 0≤B)
    (l : Filter ℕ) (hl : l≤atTop) (Good : ℕ → ℝ → Prop) :
    let qsig:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
      polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
    let g:=fun j=>GramCov.linearNoiseRun F c (fun j (_ : Unit)=>w j) j ()+ξ j
    let Z:=fun N=>Zprior+crossPrefix g (fun j=>fun i : Fin (k+1)=>qsig ((j:ℤ)-(i:ℤ))) N
    (∀ε : ℝ,0<ε → ∀ᶠ(n : ℕ) in l,∀U : ℝ,(n:ℝ)^γ₁≤U →
      ‖GramCov.euclideanOperator (Z n)‖^2≤ε*(U/(Real.log (Real.exp 1+(n:ℝ)))^scaleOrder)^2) →
    (∀ᶠ(n : ℕ) in l,∀U : ℝ,(n:ℝ)^γ₁≤U → Good n U →
      let κ:=Real.log (Real.exp 1+(n:ℝ))
      (∑t∈Finset.range d,‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth s₀ r w (n+t))‖^2)≤
        B*(U/κ^scaleOrder)*κ^(2*scaleOrder)) →
    ∀ε : ℝ,0<ε → ∀ᶠ(n : ℕ) in l,∀U : ℝ,(n:ℝ)^γ₁≤U → Good n U →
      ‖GramCov.euclideanOperator (Z (n+d))‖^2≤ε*(U/(Real.log (Real.exp 1+(n:ℝ)))^scaleOrder)^2 := by
  dsimp only
  intro hpre hburst ε hε
  obtain ⟨C,hC,hinc⟩:=source_actual_burst_cross_increment p q m k d Ac Bc hAc hA hB truth s₀ r w F c hc
    γ K τ hγ hK hτ hτ1 hw ξ Cξ hCξ hξ Zprior B hB0
  have hsmall:=uniform_burst_power_log_small scaleOrder (2*scaleOrder) γ γ₁ hγγ₁ (ε/(4*C)) (by positivity)
  filter_upwards [hpre (ε/4) (by positivity),hburst,hsmall.filter_mono hl,
    (eventually_ge_atTop (1:ℕ)).filter_mono hl] with n hnpre hnburst hnsmall hn U hU hGood
  let κ:=Real.log (Real.exp 1+(n:ℝ))
  let J:=U/κ^scaleOrder
  let Λ:=κ^(2*scaleOrder)
  have hκ : 1≤κ:=by
    dsimp [κ]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) n))
  have hU0 : 0≤U:=(Real.rpow_nonneg (Nat.cast_nonneg n) γ₁).trans hU
  have hJ : 0≤J:=by dsimp [J];positivity
  have hΛ : 0≤Λ:=by dsimp [Λ];positivity
  have hφ:=hnburst U hU hGood
  have hi:=hinc n J Λ hn hJ hΛ hφ
  have hs : (n:ℝ)^γ*Λ≤(ε/(4*C))*J:=hnsmall U hU
  have hm:=mul_le_mul_of_nonneg_left hs (mul_nonneg hC.le hJ)
  have he : C*J*((ε/(4*C))*J)=(ε/4)*J^2:=by field_simp
  rw [he] at hm
  have hincrement : ‖GramCov.euclideanOperator
      ((Zprior+crossPrefix (fun j=>GramCov.linearNoiseRun F c (fun j (_ : Unit)=>w j) j ()+ξ j)
        (fun j=>fun i : Fin (k+1)=>(polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
          polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) ((j:ℤ)-(i:ℤ))) (n+d))-
      (Zprior+crossPrefix (fun j=>GramCov.linearNoiseRun F c (fun j (_ : Unit)=>w j) j ()+ξ j)
        (fun j=>fun i : Fin (k+1)=>(polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
          polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) ((j:ℤ)-(i:ℤ))) n))‖^2≤(ε/4)*J^2:=by
    exact hi.trans (by nlinarith only [hm])
  let Z:=fun t=>Zprior+crossPrefix (fun j=>GramCov.linearNoiseRun F c (fun j (_ : Unit)=>w j) j ()+ξ j)
    (fun j=>fun i : Fin (k+1)=>(polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
      polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) ((j:ℤ)-(i:ℤ))) t
  have heq : GramCov.euclideanOperator (Z (n+d))=
      GramCov.euclideanOperator (Z n)+GramCov.euclideanOperator (Z (n+d)-Z n):=by
    rw [GramCov.euclidean_operator_sub]
    abel
  change ‖GramCov.euclideanOperator (Z (n+d))‖^2≤ε*J^2
  have hsum : ‖GramCov.euclideanOperator (Z (n+d))‖^2≤
      2*(‖GramCov.euclideanOperator (Z n)‖^2+‖GramCov.euclideanOperator (Z (n+d)-Z n)‖^2):=by
    rw [heq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (add_sq_le)
  have hp:=hnpre U hU
  nlinarith only [hsum,hp,hincrement]

end GramCov.RecordMeasure
