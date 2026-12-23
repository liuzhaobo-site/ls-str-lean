import Paper.BurstCanonicalEndpoint
import Paper.BurstGeometricConvolution
import Paper.IdealEnergy
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.CanonicalNoise Paper002.Moment.BurstWindow

-- latex/main.tex:1049-1050. The actual global z_N is controlled only by past noise, independently of burst amplitude.
theorem actual_noise_global_power_bound (m : ℕ) (A : GramCov.RLS.Mat m) (c : Vec m)
    (hc : ∀i,Summable (fun j=>|((A^j)*ᵥc) i|)) :
    ∃C : ℝ,0<C ∧ ∀(w : ℕ → ℝ) (γ K : ℝ),0≤γ → 0≤K →
      (∀j,(w j)^2≤K*(1+(j:ℝ))^γ) → ∀N : ℕ,
      ‖WithLp.toLp 2 (GramCov.linearNoiseRun A c (fun j (_ : Unit)=>w j) N ())‖^2≤C*K*(1+(N:ℝ))^γ := by
  obtain ⟨C,hC,hbound⟩:=GramCov.linear_noise_prefix_bound A c hc
  refine ⟨C,hC,?_⟩
  intro w γ K hγ hK hw N
  have hp (j : ℕ) (hj : j<N) : (w j)^2≤K*(1+(N:ℝ))^γ:=by
    have hcast : (j:ℝ)≤(N:ℝ):=by exact_mod_cast hj.le
    exact (hw j).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity : 0≤1+(j:ℝ)) (by linarith) hγ) hK)
  have hh:=hbound w N (K*(1+(N:ℝ))^γ) (by positivity) hp
  nlinarith only [hh]

theorem homogeneous_transient_prefix_energy (m : ℕ) (A : GramCov.RLS.Mat m)
    (Ch ρ τ : ℝ) (hCh : 0≤Ch) (hρ : 0≤ρ) (hρ1 : ρ<1) (hτ : 0≤τ) (hτ1 : τ<1)
    (hdec : ∀(x : Vec m) (t : ℕ),‖WithLp.toLp 2 ((A^t)*ᵥx)‖≤Ch*ρ^t*‖WithLp.toLp 2 x‖) :
    ∃C : ℝ,0<C ∧ ∀(x : Vec m) (ξ : ℕ → Vec m) (Cξ : ℝ),0≤Cξ →
      (∀j,‖WithLp.toLp 2 (ξ j)‖≤Cξ*τ^j) → ∀N T : ℕ,
      (∑t∈Finset.range T,‖WithLp.toLp 2 ((A^t)*ᵥx+ξ (N+t))‖^2)≤
        C*(‖WithLp.toLp 2 x‖^2+Cξ^2*τ^(2*N)) := by
  have hρsq : ρ^2<1:=by nlinarith
  have hτsq : τ^2<1:=by nlinarith
  have hdρ : 0<1-ρ^2:=sub_pos.mpr hρsq
  have hdτ : 0<1-τ^2:=sub_pos.mpr hτsq
  let C:=1+2*Ch^2/(1-ρ^2)+2/(1-τ^2)
  have hC : 0<C:=by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro x ξ Cξ hCξ hξ N T
  have hp (t : ℕ) : ‖WithLp.toLp 2 ((A^t)*ᵥx+ξ (N+t))‖^2≤
      2*Ch^2*(ρ^2)^t*‖WithLp.toLp 2 x‖^2+2*Cξ^2*τ^(2*N)*(τ^2)^t:=by
    have hn : ‖WithLp.toLp 2 ((A^t)*ᵥx+ξ (N+t))‖≤
        Ch*ρ^t*‖WithLp.toLp 2 x‖+Cξ*τ^(N+t):=by
      rw [WithLp.toLp_add]
      exact (norm_add_le _ _).trans (add_le_add (hdec x t) (hξ (N+t)))
    have hs:=(pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (add_sq_le)
    have heρ : (ρ^t)^2=(ρ^2)^t:=by rw [←pow_mul,←pow_mul,Nat.mul_comm t 2]
    have heτ : (τ^(N+t))^2=τ^(2*N)*(τ^2)^t:=by
      rw [pow_add,mul_pow]
      have hN : (τ^N)^2=τ^(2*N):=by rw [←pow_mul];congr 1;omega
      have ht : (τ^t)^2=(τ^2)^t:=by rw [←pow_mul,←pow_mul,Nat.mul_comm t 2]
      rw [hN,ht]
    rw [mul_pow,mul_pow,mul_pow,heρ,heτ] at hs
    nlinarith only [hs]
  have hs:=Finset.sum_le_sum (s:=Finset.range T) (fun t _=>hp t)
  rw [Finset.sum_add_distrib] at hs
  have heρ : (∑t∈Finset.range T,2*Ch^2*(ρ^2)^t*‖WithLp.toLp 2 x‖^2)=
      (2*Ch^2*‖WithLp.toLp 2 x‖^2)*(∑t∈Finset.range T,(ρ^2)^t):=by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro t ht;ring
  have heτ : (∑t∈Finset.range T,2*Cξ^2*τ^(2*N)*(τ^2)^t)=
      (2*Cξ^2*τ^(2*N))*(∑t∈Finset.range T,(τ^2)^t):=by rw [Finset.mul_sum]
  rw [heρ,heτ] at hs
  have hρsum : (∑t∈Finset.range T,(ρ^2)^t)≤(1-ρ^2)⁻¹:=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ T)) (fun _ _ _=>by positivity)).trans
      (finite_geometric_sum_bound (ρ^2) (sq_nonneg _) hρsq T)
  have hτsum : (∑t∈Finset.range T,(τ^2)^t)≤(1-τ^2)⁻¹:=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ T)) (fun _ _ _=>by positivity)).trans
      (finite_geometric_sum_bound (τ^2) (sq_nonneg _) hτsq T)
  have hmρ:=mul_le_mul_of_nonneg_left hρsum (by positivity : 0≤2*Ch^2*‖WithLp.toLp 2 x‖^2)
  have hmτ:=mul_le_mul_of_nonneg_left hτsum (by positivity : 0≤2*Cξ^2*τ^(2*N))
  have hCx : 2*Ch^2/(1-ρ^2)≤C:=by dsimp [C];linarith [div_pos (by norm_num : (0:ℝ)<2) hdτ]
  have hCξb : 2/(1-τ^2)≤C:=by dsimp [C];linarith [div_nonneg (by positivity : (0:ℝ)≤2*Ch^2) hdρ.le]
  have hmx:=mul_le_mul_of_nonneg_right hCx (sq_nonneg ‖WithLp.toLp 2 x‖)
  have hmξ:=mul_le_mul_of_nonneg_right hCξb (by positivity : 0≤Cξ^2*τ^(2*N))
  simp only [div_eq_mul_inv] at hmx hmξ
  nlinarith only [hs,hmρ,hmτ,hmx,hmξ]

end GramCov.RecordMeasure
