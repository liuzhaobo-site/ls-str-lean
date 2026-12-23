import Paper.SourceActualCrossPrefix
import Paper.SourcePreburstEnergyTools
set_option autoImplicit false
set_option maxHeartbeats 7000000
open Real Matrix Polynomial PowerSeries Filter Asymptotics Paper002 Paper002.Moment
open scoped BigOperators Topology
namespace GramCov.RecordMeasure
open GramCov.SourceWeak Paper002.Moment.BurstWindow

theorem source_actual_preburst_cross_rate (p q k : ℕ) (truth : Paper002.Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hD : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z D≠0) (hdk : D.natDegree≤k) :
    ∃cD : ℕ→ℝ,Summable (fun n=>|cD n|) ∧ (D:PowerSeries ℝ)*PowerSeries.mk cD=1 ∧
      ∀(m : ℕ) (Z : Matrix (Fin m) (Fin (k+1)) ℝ) (F : GramCov.RLS.Mat m) (cn : Paper002.Vec m)
      (hc : ∀i,Summable (fun j=>|((F^j)*ᵥcn) i|))
      (ξ : ℕ→Fin m→ℝ) (Cξ ρ : ℝ) (hCξ : 0≤Cξ) (hρ : 0≤ρ) (hρ1 : ρ<1)
      (hξ : ∀n,‖WithLp.toLp 2 (ξ n)‖≤Cξ*ρ^n)
      (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (Y γ a : ℝ) (l : Filter ℕ),
      let qsig:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
      let qd:=initialKnownWeakSignal D cD qsig (natInnovationSignal r)
      let z:=fun n=>GramCov.linearNoiseRun F cn (fun j (_ : Unit)=>w j) n ()
      l≤atTop → (∀n,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w n)≠0) →
      (∀n,|r n|≤Y) → 0≤γ →
      (∃Kw : ℝ,0≤Kw ∧ ∀ᶠN : ℕ in atTop,(∑t∈Finset.range N,(w t)^2)≤Kw*(N:ℝ)) →
      (∃Kr : ℝ,0≤Kr ∧ ∀ᶠN : ℕ in l,
        (∑t∈Finset.range N,(Paper002.closedResidual p q truth s₀ r w t)^2)≤Kr*(N:ℝ)^γ) →
      (∃Kd : ℝ,0≤Kd ∧ ∀ᶠN : ℕ in atTop,
        ‖GramCov.euclideanOperator (∑t∈Finset.range N,Matrix.vecMulVec (z t)
          (fun i : Fin (k+1)=>qd ((t:ℤ)-(i:ℤ))))‖^2≤Kd*(N:ℝ)^(1+2*a)) →
      ∃K : ℝ,0≤K ∧ ∀ᶠN : ℕ in l,
        ‖GramCov.euclideanOperator (Z+∑t∈Finset.range N,Matrix.vecMulVec (z t+ξ t)
          (fun i : Fin (k+1)=>qsig ((t:ℤ)-(i:ℤ))))‖^2≤K*(1+(N:ℝ)^(1+2*a)+(N:ℝ)^(1+γ)) := by
  obtain ⟨cD,C,hC,hcD,hinv,happly⟩:=source_actual_cross_prefix_energy p q k truth D Ac Bc hmodelA hmodelB hD hdk
  refine ⟨cD,hcD,hinv,?_⟩
  intro m Z F cn hc ξ Cξ ρ hCξ hρ hρ1 hξ s₀ r w Y γ a l
  dsimp only
  intro hl hgain hr hγ hw hres hknown
  obtain ⟨Kw,hKw,hw⟩:=hw
  obtain ⟨Kr,hKr,hres⟩:=hres
  obtain ⟨Kd,hKd,hknown⟩:=hknown
  obtain ⟨Kξ,hKξ,hξenergy⟩:=geometric_vector_prefix_energy ξ Cξ ρ hCξ hρ hρ1 hξ
  let z:=fun n=>GramCov.linearNoiseRun F cn (fun j (_ : Unit)=>w j) n ()
  let qsig:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
  let I:=‖WithLp.toLp 2 (weakEndState qsig 0 k)‖^2
  let Kimp:=∑i,(∑'j,|((F^j)*ᵥcn) i|)^2
  let Kz:=Kimp*Kw
  let Ke:=C*Kr
  let Kψ:=2*C*(I+Y^2+Kr)
  have hC0 : 0≤C:=by linarith
  have hI : 0≤I:=sq_nonneg _
  have hKimp : 0≤Kimp:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hKz : 0≤Kz:=mul_nonneg hKimp hKw
  have hKe : 0≤Ke:=mul_nonneg hC0 hKr
  have hKψ : 0≤Kψ:=by dsimp [Kψ];positivity
  let P:=‖GramCov.euclideanOperator Z‖^2
  let K:=4*(P+Kd+Kz*Ke+3*Kξ*Kψ)
  refine ⟨K,by dsimp [K,P];positivity,?_⟩
  filter_upwards [hw.filter_mono hl,hres,hknown.filter_mono hl,
    (eventually_ge_atTop (1:ℕ)).filter_mono hl] with N hw hres hknown hN
  have hzn:=GramCov.ScoreComparison.actual_stable_noise_prefix_energy F cn hc (fun j (_ : Unit)=>w j) N ()
  have hz : (∑t∈Finset.range N,‖WithLp.toLp 2 (z t)‖^2)≤Kz*(N:ℝ):=by
    exact hzn.trans ((mul_le_mul_of_nonneg_left hw hKimp).trans_eq (by dsimp [Kz];ring))
  have hrN : (∑t∈Finset.range N,(r t)^2)≤Y^2*(N:ℝ):=by
    calc
      _≤∑t∈Finset.range N,Y^2:=by
        apply Finset.sum_le_sum
        intro t ht
        exact (sq_abs (r t)) ▸ (pow_le_pow_left₀ (abs_nonneg _) (hr t) 2)
      _=_:=by simp [mul_comm]
  have hn0 : 0≤(N:ℝ):=Nat.cast_nonneg N
  have hpow : 0≤(N:ℝ)^γ:=Real.rpow_nonneg hn0 γ
  have hscalar : 2*C*(I+(∑t∈Finset.range N,(r t)^2)+
      (∑t∈Finset.range N,(Paper002.closedResidual p q truth s₀ r w t)^2))≤Kψ*(1+(N:ℝ)+(N:ℝ)^γ):=by
    have hb : I+Y^2*(N:ℝ)+Kr*(N:ℝ)^γ≤(I+Y^2+Kr)*(1+(N:ℝ)+(N:ℝ)^γ):=by
      nlinarith [mul_nonneg hI hn0,mul_nonneg hI hpow,mul_nonneg (sq_nonneg Y) hpow,mul_nonneg hKr hn0,sq_nonneg Y]
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left hrN I) hres) (by positivity : 0≤2*C)).trans
      ((mul_le_mul_of_nonneg_left hb (by positivity : 0≤2*C)).trans_eq (by dsimp [Kψ];ring))
  have hh:=happly m Z z ξ s₀ r w N (fun n hn=>hgain n)
  have he:=mul_le_mul_of_nonneg_left hres hC0
  have hzr:=mul_le_mul hz he (by positivity) (by positivity : 0≤Kz*(N:ℝ))
  have hξr:=mul_le_mul (hξenergy N) hscalar (by positivity) hKξ
  apply preburst_energy_power_bound N hN a γ P Kd Kz Ke Kξ Kψ _ hγ (sq_nonneg _) hKd hKz hKe hKξ hKψ
  change _≤4*(P+Kd*(N:ℝ)^(1+2*a)+(Kz*(N:ℝ))*(Ke*(N:ℝ)^γ)+Kξ*(Kψ*(1+(N:ℝ)+(N:ℝ)^γ)))
  dsimp only [Ke] at *
  nlinarith only [hh,hknown,hzr,hξr]

end GramCov.RecordMeasure
