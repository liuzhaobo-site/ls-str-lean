import Paper.BurstCrossHomogeneous
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.CanonicalNoise Paper002.Moment.BurstWindow

-- latex/main.tex:1049-1050. The real old z_N and the original geometric ξ are retained after restart.
theorem source_noise_transient_restart_energy {m : ℕ} (b : Vec (m+1))
    (hmin : ∀z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (m+1) b).map Complex.ofRealHom).eval z≠0)
    (U : GramCov.RLS.Mat (m+1)) (hU : IsUnit U) (τ : ℝ) (hτ : 0≤τ) (hτ1 : τ<1) :
    let A:=conjugateState U (companionMatrix b)
    let c:=U*ᵥinputImpulse b
    ∃C : ℝ,0<C ∧ ∀(w : ℕ → ℝ) (ξ : ℕ → Vec (m+1)) (Cξ : ℝ),0≤Cξ →
      (∀j,‖WithLp.toLp 2 (ξ j)‖≤Cξ*τ^j) → ∀N T : ℕ,
      (∀t : ℕ,GramCov.linearNoiseRun A c (fun j (_ : Unit)=>w j) (N+t) ()+ξ (N+t)=
        ((A^t)*ᵥGramCov.linearNoiseRun A c (fun j (_ : Unit)=>w j) N ()+ξ (N+t))+
          GramCov.linearNoiseRun A c (fun j (_ : Unit)=>w (N+j)) t ()) ∧
      (∑t∈Finset.range T,‖WithLp.toLp 2 ((A^t)*ᵥGramCov.linearNoiseRun A c
        (fun j (_ : Unit)=>w j) N ()+ξ (N+t))‖^2)≤
        C*(‖WithLp.toLp 2 (GramCov.linearNoiseRun A c (fun j (_ : Unit)=>w j) N ())‖^2+Cξ^2*τ^(2*N)) := by
  dsimp only
  obtain ⟨Ch,ρ,hCh,hρ,hρ1,hdec⟩:=companion_norm_geometric b hmin
  obtain ⟨K,hK,hconj⟩:=conjugate_norm_geometric (companionMatrix b) U hU Ch ρ hCh hρ hρ1 hdec
  obtain ⟨C,hC,hbound⟩:=homogeneous_transient_prefix_energy (m+1) (conjugateState U (companionMatrix b))
    K ρ τ hK.le hρ.le hρ1 hτ hτ1 hconj
  refine ⟨C,hC,?_⟩
  intro w ξ Cξ hCξ hξ N T
  refine ⟨?_,hbound _ ξ Cξ hCξ hξ N T⟩
  intro t
  rw [GramCov.AuxiliaryCovariance.linear_noise_after_history]
  abel

theorem source_noise_transient_global_power {m : ℕ} (b : Vec (m+1))
    (hmin : ∀z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (m+1) b).map Complex.ofRealHom).eval z≠0)
    (U : GramCov.RLS.Mat (m+1)) (hU : IsUnit U) (τ γ : ℝ)
    (hτ : 0≤τ) (hτ1 : τ<1) (hγ : 0≤γ)
    (w : ℕ → ℝ) (K : ℝ) (hK : 0≤K) (hw : ∀j,(w j)^2≤K*(1+(j:ℝ))^γ)
    (ξ : ℕ → Vec (m+1)) (Cξ : ℝ) (hCξ : 0≤Cξ) (hξ : ∀j,‖WithLp.toLp 2 (ξ j)‖≤Cξ*τ^j) :
    let A:=conjugateState U (companionMatrix b)
    let c:=U*ᵥinputImpulse b
    ∃C : ℝ,0<C ∧ ∀N T : ℕ,
      (∑t∈Finset.range T,‖WithLp.toLp 2 ((A^t)*ᵥGramCov.linearNoiseRun A c
        (fun j (_ : Unit)=>w j) N ()+ξ (N+t))‖^2)≤C*(1+(N:ℝ))^γ := by
  dsimp only
  let A:=conjugateState U (companionMatrix b)
  let c:=U*ᵥinputImpulse b
  have hc : ∀i,Summable (fun j=>|((A^j)*ᵥc) i|):=by
    intro i
    have hh:=transformed_impulse_summable (fun j : ℕ=>(companionMatrix b)^j*ᵥinputImpulse b)
      (companion_impulse_summable b hmin) U i
    simpa only [A,c,conjugate_power U (companionMatrix b) hU] using hh
  obtain ⟨Cz,hCz,hz⟩:=actual_noise_global_power_bound (m+1) A c hc
  obtain ⟨Ch,hCh,hh⟩:=source_noise_transient_restart_energy b hmin U hU τ hτ hτ1
  let C:=Ch*(Cz*K+Cξ^2+1)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro N T
  have hbase : 1≤(1+(N:ℝ))^γ:=Real.one_le_rpow (by have hn:=Nat.cast_nonneg (α:=ℝ) N;linarith) hγ
  have hτpow : τ^(2*N)≤1:=pow_le_one₀ hτ hτ1.le
  have hbound:=(hh w ξ Cξ hCξ hξ N T).2
  have hnoise:=hz w γ K hγ hK hw N
  have hξb:=mul_le_mul_of_nonneg_left hτpow (sq_nonneg Cξ)
  have hξbase:=mul_le_mul_of_nonneg_left hbase (sq_nonneg Cξ)
  have hsum : ‖WithLp.toLp 2 (GramCov.linearNoiseRun A c (fun j (_ : Unit)=>w j) N ())‖^2+Cξ^2*τ^(2*N)≤
      (Cz*K+Cξ^2+1)*(1+(N:ℝ))^γ:=by nlinarith only [hnoise,hξb,hξbase,hbase]
  have hm:=mul_le_mul_of_nonneg_left hsum hCh.le
  exact hbound.trans (by dsimp only [C];nlinarith only [hm])

end GramCov.RecordMeasure
