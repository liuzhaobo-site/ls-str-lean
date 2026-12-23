import Paper.SourceCrossDecomposition
import Paper.IdealEnergy
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Real Matrix Filter Asymptotics
open scoped BigOperators Topology
namespace GramCov.RecordMeasure

theorem geometric_vector_prefix_energy {m : ℕ} (ξ : ℕ→Fin m→ℝ) (C ρ : ℝ)
    (hC : 0≤C) (hρ : 0≤ρ) (hρ1 : ρ<1)
    (hξ : ∀n,‖WithLp.toLp 2 (ξ n)‖≤C*ρ^n) :
    ∃K : ℝ,0≤K ∧ ∀N : ℕ,(∑t∈Finset.range N,‖WithLp.toLp 2 (ξ t)‖^2)≤K := by
  have hρsq : ρ^2<1:=by nlinarith
  have hg : Summable (fun n : ℕ=>C^2*(ρ^2)^n):=
    (summable_geometric_of_lt_one (sq_nonneg ρ) hρsq).mul_left (C^2)
  have hsum : Summable (fun n=>‖WithLp.toLp 2 (ξ n)‖^2):=by
    apply Summable.of_nonneg_of_le (fun n=>sq_nonneg _) ?_ hg
    intro n
    have hh:=pow_le_pow_left₀ (norm_nonneg _) (hξ n) 2
    have hp : (ρ^n)^2=(ρ^2)^n:=by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    simpa only [mul_pow,hp] using hh
  refine ⟨∑'n,‖WithLp.toLp 2 (ξ n)‖^2,tsum_nonneg (fun _=>sq_nonneg _),?_⟩
  intro N
  exact hsum.sum_le_tsum (Finset.range N) (fun _ _=>sq_nonneg _)

theorem preburst_energy_power_bound (N : ℕ) (hN : 1≤N) (a γ P Kd Kz Ke Kξ Kψ X : ℝ)
    (hγ : 0≤γ) (hP : 0≤P) (hKd : 0≤Kd) (hKz : 0≤Kz) (hKe : 0≤Ke)
    (hKξ : 0≤Kξ) (hKψ : 0≤Kψ)
    (hX : X≤4*(P+Kd*(N:ℝ)^(1+2*a)+(Kz*(N:ℝ))*(Ke*(N:ℝ)^γ)+
      Kξ*(Kψ*(1+(N:ℝ)+(N:ℝ)^γ)))) :
    X≤(4*(P+Kd+Kz*Ke+3*Kξ*Kψ))*(1+(N:ℝ)^(1+2*a)+(N:ℝ)^(1+γ)) := by
  have hn1 : (1:ℝ)≤(N:ℝ):=by exact_mod_cast hN
  have hn0 : 0<(N:ℝ):=by linarith
  have hp : (N:ℝ)*(N:ℝ)^γ=(N:ℝ)^(1+γ):=by rw [Real.rpow_add hn0,Real.rpow_one]
  have hnn : (N:ℝ)≤(N:ℝ)^(1+γ):=by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (show (1:ℝ)≤1+γ by linarith)
  have hgg : (N:ℝ)^γ≤(N:ℝ)^(1+γ):=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have htot : 1+(N:ℝ)+(N:ℝ)^γ≤3*(N:ℝ)^(1+γ):=by linarith
  have hb:=mul_le_mul_of_nonneg_left htot (mul_nonneg hKξ hKψ)
  have hA0 : 0≤(N:ℝ)^(1+2*a):=Real.rpow_nonneg hn0.le _
  have hB0 : 0≤(N:ℝ)^(1+γ):=Real.rpow_nonneg hn0.le _
  have h1 : P≤P*(1+(N:ℝ)^(1+2*a)+(N:ℝ)^(1+γ)):=by nlinarith
  have h2 : Kd*(N:ℝ)^(1+2*a)≤Kd*(1+(N:ℝ)^(1+2*a)+(N:ℝ)^(1+γ)):=by nlinarith
  have h3 : (Kz*Ke)*(N:ℝ)^(1+γ)≤(Kz*Ke)*(1+(N:ℝ)^(1+2*a)+(N:ℝ)^(1+γ)):=by
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hKz hKe)
  have h4 : (3*Kξ*Kψ)*(N:ℝ)^(1+γ)≤(3*Kξ*Kψ)*(1+(N:ℝ)^(1+2*a)+(N:ℝ)^(1+γ)):=by
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hprod : (Kz*(N:ℝ))*(Ke*(N:ℝ)^γ)=Kz*Ke*(N:ℝ)^(1+γ):=by rw [←hp];ring
  rw [hprod] at hX
  nlinarith only [hX,hb,h1,h2,h3,h4]

end GramCov.RecordMeasure
