import Paper.BurstGlobalWeakEnergy
import Paper.BurstActualTerminalCross
import Paper.IdealEnergy
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.FrozenTracking GramCov.SourceWeak GramCov.LocalEnergy GramCov.FrozenDerivative Paper002.Moment.BurstWindow

-- latex/main.tex:1041-1055. Every energy is obtained from the same actual q, CE error and future noise.
theorem source_global_terminal_cross_budget (p q m k l : ℕ) (truth : Vec (p+(q+1)))
    (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hD : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z D≠0) (hdk : D.natDegree≤k)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (F : GramCov.RLS.Mat l) (c : Vec l) (hc : ∀i,Summable (fun j=>|((F^j)*ᵥc) i|))
    (Ch ρ τ : ℝ) (hCh : 0≤Ch) (hρ : 0≤ρ) (hρ1 : ρ<1) (hτ : 0≤τ) (hτ1 : τ<1)
    (hdec : ∀(x : Vec l) (t : ℕ),‖WithLp.toLp 2 ((F^t)*ᵥx)‖≤Ch*ρ^t*‖WithLp.toLp 2 x‖)
    (A Y Dnoise Cφ Ko : ℝ) (hA : 0≤A) (hDn : 0≤Dnoise) (hCφ : 0≤Cφ) (hKo : 0≤Ko) :
    ∃(cD : ℕ → ℝ) (K : ℝ),Summable (fun n=>|cD n|) ∧
      (D:PowerSeries ℝ)*PowerSeries.mk cD=1 ∧ 0<K ∧
      ∀(s₀ : ClosedState p q) (r w : ℕ → ℝ) (ξ : ℕ → Vec l) (Cξ : ℝ),0≤Cξ →
      (∀j,‖WithLp.toLp 2 (ξ j)‖≤Cξ*τ^j) → ∀(N T : ℕ) (Apre J Λ Δ : ℝ),
      0≤Apre → 0<J → 0≤Λ → 0≤Δ → 1≤J*Λ → Apre≤J*Λ → (T:ℝ)≤2*J*Λ →
      let qglobal:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
        polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
      let qsig:=fun u : ℤ=>qglobal ((N:ℤ)+u)
      let ψd:=fun (t : ℕ)=>fun i : Fin (k+1)=>initialKnownWeakSignal D cD qsig
        (natInnovationSignal (fun j=>r (N+j))) ((t:ℤ)-(i:ℤ))
      let z:=fun t=>GramCov.linearNoiseRun F c (fun j (_ : Unit)=>w j) t ()
      let g0:=fun t=>GramCov.linearNoiseRun F c (fun j (_ : Unit)=>w (N+j)) t ()
      (∀n<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w (N+n))≠0) →
      (∀n<T,‖WithLp.toLp 2 (coordinateVector (canonicalError p q m k truth
        (Paper002.closedRun p q truth s₀ r w (N+n)).1.1 Ac Bc S W hbij))‖^2≤Δ) →
      (∑t∈Finset.range T,‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth s₀ r w (N+t))‖^2)≤Cφ*J*Λ →
      ‖WithLp.toLp 2 (weakEndState qglobal N k)‖^2≤A*J*Λ →
      (∀t<T,|r (N+t)|≤Y) → (∑t∈Finset.range T,(w (N+t))^2)≤Dnoise*((T:ℝ)+1) →
      ‖WithLp.toLp 2 (z N)‖^2+Cξ^2*τ^(2*N)≤A*Apre →
      (∑i : Fin l,∑j : Fin (k+1),(crossPrefix g0 ψd T i j)^2)≤
        Ko*((k+1:ℕ)+∑t∈Finset.range T,‖WithLp.toLp 2 (ψd t)‖^2) →
      ∀Zprior : Matrix (Fin l) (Fin (k+1)) ℝ,
      let Z:=fun n=>Zprior+crossPrefix (fun t=>z t+ξ t)
        (fun t=>fun i : Fin (k+1)=>qglobal ((t:ℤ)-(i:ℤ))) n
      ‖GramCov.euclideanOperator (Z (N+T))‖^2≤
        4*‖GramCov.euclideanOperator (Z N)‖^2+4*((l*(k+1):ℕ):ℝ)*K*J*Λ+
          4*((l*(k+1):ℕ):ℝ)*K^2*Apre*J*Λ+16*((l*(k+1):ℕ):ℝ)*K^2*Δ*J^2*Λ^2 := by
  obtain ⟨cD,Cw,hCw,hcD,hinv,hweak⟩:=source_global_weak_energy_decomposition p q m k truth
    D Ac Bc hmodelA hmodelB hD hdk S W hbij
  obtain ⟨H,hH,hh⟩:=homogeneous_transient_prefix_energy l F Ch ρ τ hCh hρ hρ1 hτ hτ1 hdec
  let Kn:=∑i : Fin l,(∑'j,|((F^j)*ᵥc) i|)^2
  have hKn : 0≤Kn:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  let Edc:=Cw*(A+2*Y^2)
  let Eec:=Cw*Cφ
  let E0c:=3*Kn*Dnoise
  let Ehc:=H*A
  let Ekc:=Ko*((k+1:ℕ)+Edc)
  let K:=1+Ehc+E0c+Edc+Eec+Ekc
  have hCw0 : 0≤Cw:=zero_le_one.trans hCw
  have hEdc : 0≤Edc:=by dsimp [Edc];positivity
  have hEec : 0≤Eec:=by dsimp [Eec];positivity
  have hE0c : 0≤E0c:=by dsimp [E0c];positivity
  have hEhc : 0≤Ehc:=by dsimp [Ehc];positivity
  have hEkc : 0≤Ekc:=by dsimp [Ekc];positivity
  have hK : 0<K:=by dsimp [K];positivity
  have hcK : Ehc≤K ∧ E0c≤K ∧ Edc≤K ∧ Eec≤K ∧ Ekc≤K:=by
    refine ⟨?_,?_,?_,?_,?_⟩ <;> dsimp only [K] <;> linarith
  refine ⟨cD,K,hcD,hinv,hK,?_⟩
  intro s₀ r w ξ Cξ hCξ hξ N T Apre J Λ Δ hApre hJ hΛ hΔ hJΛ hAJ hT
  dsimp only
  let qglobal:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
    polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
  let qsig:=fun u : ℤ=>qglobal ((N:ℤ)+u)
  let ψd:=fun (t : ℕ)=>fun i : Fin (k+1)=>initialKnownWeakSignal D cD qsig
    (natInnovationSignal (fun j=>r (N+j))) ((t:ℤ)-(i:ℤ))
  let ψe:=fun (t : ℕ)=>fun i : Fin (k+1)=>residualWeakSignal cD
    (actualWeakResidual D qsig (fun j=>r (N+j))) ((t:ℤ)-(i:ℤ))
  let z:=fun t=>GramCov.linearNoiseRun F c (fun j (_ : Unit)=>w j) t ()
  let g0:=fun t=>GramCov.linearNoiseRun F c (fun j (_ : Unit)=>w (N+j)) t ()
  let gh:=fun t=>(F^t)*ᵥz N+ξ (N+t)
  intro hgain hcan hraw hinit href hnoise hstate hknown Zprior
  have hweakE:=(hweak s₀ r w N T Δ hΔ).2 hgain hcan
  have hrenergy : (∑t∈Finset.range T,(r (N+t))^2)≤2*Y^2*J*Λ:=by
    have hs : (∑t∈Finset.range T,(r (N+t))^2)≤Y^2*(T:ℝ):=by
      calc
        _≤∑t∈Finset.range T,Y^2:=by
          apply Finset.sum_le_sum
          intro t ht
          have hh:=href t (Finset.mem_range.mp ht)
          nlinarith only [hh,abs_nonneg (r (N+t)),sq_abs (r (N+t))]
        _=_:=by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul];ring
    have ht:=mul_le_mul_of_nonneg_left hT (sq_nonneg Y)
    nlinarith only [hs,ht]
  have hEd : (∑t∈Finset.range T,‖WithLp.toLp 2 (ψd t)‖^2)≤Edc*J*Λ:=by
    have hm:=mul_le_mul_of_nonneg_left (add_le_add hinit hrenergy) hCw0
    exact hweakE.1.trans (by dsimp only [Edc];nlinarith only [hm])
  have hEe : (∑t∈Finset.range T,‖WithLp.toLp 2 (ψe t)‖^2)≤Eec*Δ*J*Λ:=by
    have hm:=mul_le_mul_of_nonneg_left hraw (mul_nonneg hCw0 hΔ)
    exact hweakE.2.trans (by dsimp only [Eec];nlinarith only [hm])
  have hE0 : (∑t∈Finset.range T,‖WithLp.toLp 2 (g0 t)‖^2)≤E0c*J*Λ:=by
    have hh0:=GramCov.ScoreComparison.actual_stable_noise_prefix_energy F c hc
      (fun j (_ : Unit)=>w (N+j)) T ()
    have hm:=mul_le_mul_of_nonneg_left hnoise hKn
    have ht:=mul_le_mul_of_nonneg_left (show (T:ℝ)+1≤3*(J*Λ) by linarith only [hT,hJΛ])
      (mul_nonneg hKn hDn)
    exact hh0.trans (by dsimp only [Kn,E0c] at *;nlinarith only [hm,ht])
  have hEh : (∑t∈Finset.range T,‖WithLp.toLp 2 (gh t)‖^2)≤Ehc*Apre:=by
    have hh0:=hh (z N) ξ Cξ hCξ hξ N T
    have hm:=mul_le_mul_of_nonneg_left hstate hH.le
    exact hh0.trans (by dsimp only [Ehc];nlinarith only [hm])
  have hknownJ : (∑i : Fin l,∑j : Fin (k+1),(crossPrefix g0 ψd T i j)^2)≤Ekc*J*Λ:=by
    have hh0:=mul_le_mul_of_nonneg_left hEd hKo
    have hk:=mul_le_mul_of_nonneg_left hJΛ (by positivity : 0≤Ko*(k+1:ℕ))
    exact hknown.trans (by dsimp only [Ekc];nlinarith only [hh0,hk])
  have hZeq:=source_actual_cross_restart_three_parts p q l k truth D Ac Bc cD hinv F c ξ s₀ r w Zprior N T
  dsimp only at hZeq
  have hZeq' : Zprior+crossPrefix (fun t=>z t+ξ t)
      (fun t=>fun i : Fin (k+1)=>qglobal ((t:ℤ)-(i:ℤ))) (N+T)=
      (Zprior+crossPrefix (fun t=>z t+ξ t)
        (fun t=>fun i : Fin (k+1)=>qglobal ((t:ℤ)-(i:ℤ))) N)+
          crossPrefix (fun t=>gh t+g0 t) (fun t=>ψd t+ψe t) T:=by
    rw [hZeq,cross_prefix_three_part_decomposition]
    abel
  rw [hZeq']
  have henergy:=terminal_cross_energy_reduction
    (Zprior+crossPrefix (fun t=>z t+ξ t) (fun t=>fun i : Fin (k+1)=>qglobal ((t:ℤ)-(i:ℤ))) N)
    gh g0 ψd ψe T (Ekc*J*Λ) hknownJ
  dsimp only at henergy
  apply terminal_cross_scale_reduction ((l*(k+1):ℕ):ℝ) K Apre J Λ Δ _ _
    (Nat.cast_nonneg _) hK.le hApre hJ hΛ hΔ hAJ
    (∑t∈Finset.range T,‖WithLp.toLp 2 (gh t)‖^2)
    (∑t∈Finset.range T,‖WithLp.toLp 2 (g0 t)‖^2)
    (∑t∈Finset.range T,‖WithLp.toLp 2 (ψd t)‖^2)
    (∑t∈Finset.range T,‖WithLp.toLp 2 (ψe t)‖^2)
    (Ekc*J*Λ) (by positivity) (by positivity) (by positivity) (by positivity)
  · exact hEh.trans (mul_le_mul_of_nonneg_right hcK.1 hApre)
  · exact hE0.trans (by nlinarith only [mul_le_mul_of_nonneg_right hcK.2.1 (mul_nonneg hJ.le hΛ)])
  · exact hEd.trans (by nlinarith only [mul_le_mul_of_nonneg_right hcK.2.2.1 (mul_nonneg hJ.le hΛ)])
  · exact hEe.trans (by nlinarith only [mul_le_mul_of_nonneg_right hcK.2.2.2.1 (mul_nonneg hΔ (mul_nonneg hJ.le hΛ))])
  · nlinarith only [mul_le_mul_of_nonneg_right hcK.2.2.2.2 (mul_nonneg hJ.le hΛ)]
  · exact henergy

end GramCov.RecordMeasure
