import Paper.SourceCoordinateMatrix
import Paper.SourceRegressorNoise
import Paper.SourceWeakVector

set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking Paper002.Moment.BurstWindow

theorem finite_noise_envelope_monotone (ρ σ : ℝ) (hρ : 0≤ρ) (hρσ : ρ≤σ) (w : ℕ→ℝ) (N : ℕ) :
    (∑j∈Finset.range N,ρ^(N-(j+1))*|w j|)≤∑j∈Finset.range N,σ^(N-(j+1))*|w j| := by
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ hρσ _) (abs_nonneg _)

theorem source_strong_weak_noise_bound (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) :
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧ ∀e : Coordinates m (k+1),‖e‖≤δ→
      ∀(truth : Vec (p+(q+1))) (w : ℕ→ℝ),
      1-impulseOutputPolynomial p q truth=1+D*Ac→impulseInputPolynomial p q truth=D*Bc→
      let θ:=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)
      θ (Fin.natAdd p 0)≠0→∀N : ℕ,
      let φ:=Paper002.closedPhi p q (fixedStateRun p q truth θ 0 w N) 0
      let n:=(sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*ᵥφ
      let v:=∑j∈Finset.range N,ρ^(N-(j+1))*|w j|
      ‖WithLp.toLp 2 (fun i : Fin m=>n (Fin.castAdd (k+1) i))‖^2≤C*v^2 ∧
      ‖WithLp.toLp 2 (fun i : Fin (k+1)=>n (Fin.natAdd m i))‖^2≤C*‖e.1‖^2*v^2 := by
  obtain ⟨δs,Cs,ρs,hδs,hCs,hρs,hρs1,hs⟩:=source_frozen_regressor_noise_bound p q m k D Ac Bc
    hAc hA hB hsize hTrueA hTrueB hmin S hS W
  obtain ⟨δw,Cw,ρw,hδw,hCw,hρw,hρw1,hw⟩:=source_frozen_weak_vector_bound p q m k D Ac Bc
    hAc hA hB hsize hTrueA hTrueB hmin S hS W
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let G : Matrix (Fin (p+(q+1))) (Fin m) ℝ:=fun a i=>Γ a (Fin.castAdd (k+1) i)
  let κ:=‖GramCov.euclideanOperator Gᵀ‖
  let K:=κ*Cs+Cw
  let ρ:=max ρs ρw
  have hκ : 0≤κ:=norm_nonneg _
  have hK : 0≤K:=add_nonneg (mul_nonneg hκ hCs) hCw
  have hρ : 0<ρ:=hρs.trans_le (le_max_left _ _)
  refine ⟨min δs δw,K^2,ρ,lt_min hδs hδw,sq_nonneg _,hρ,max_lt hρs1 hρw1,?_⟩
  intro e he truth w hmodelA hmodelB
  dsimp only
  intro hgain N
  let θ:=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)
  let φ:=Paper002.closedPhi p q (fixedStateRun p q truth θ 0 w N) 0
  let v:=∑j∈Finset.range N,ρ^(N-(j+1))*|w j|
  have hv : 0≤v:=Finset.sum_nonneg (fun j hj=>mul_nonneg (pow_nonneg hρ.le _) (abs_nonneg _))
  have hraw:=hs e (he.trans (min_le_left _ _)) truth w hmodelA hmodelB hgain N
  have hweak:=hw e (he.trans (min_le_right _ _)) truth w hmodelA hmodelB hgain N
  have hes:=finite_noise_envelope_monotone ρs ρ hρs.le (le_max_left _ _) w N
  have hew:=finite_noise_envelope_monotone ρw ρ hρw.le (le_max_right _ _) w N
  have hproj:=ContinuousLinearMap.le_opNorm (GramCov.euclideanOperator Gᵀ) (WithLp.toLp 2 φ)
  change ‖WithLp.toLp 2 (fun i : Fin m=>(Γᵀ*ᵥφ) (Fin.castAdd (k+1) i))‖≤κ*‖WithLp.toLp 2 φ‖ at hproj
  have hstrong : ‖WithLp.toLp 2 (fun i : Fin m=>(Γᵀ*ᵥφ) (Fin.castAdd (k+1) i))‖≤K*v:=by
    have hb:=mul_le_mul_of_nonneg_left (hraw.trans (mul_le_mul_of_nonneg_left hes hCs)) hκ
    have hk : κ*Cs≤K:=by dsimp only [K];linarith
    exact (hproj.trans hb).trans (by nlinarith [mul_le_mul_of_nonneg_right hk hv])
  have hweak' : ‖WithLp.toLp 2 (fun i : Fin (k+1)=>(Γᵀ*ᵥφ) (Fin.natAdd m i))‖≤K*‖e.1‖*v:=by
    change ‖WithLp.toLp 2 (fun i=>(Γᵀ*ᵥφ) (Fin.natAdd m i))‖≤_
    rw [source_coordinate_weak_action]
    have hk : Cw≤K:=by dsimp only [K];linarith [mul_nonneg hκ hCs]
    exact (hweak.trans (mul_le_mul_of_nonneg_left hew (mul_nonneg hCw (norm_nonneg _)))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (norm_nonneg _)) hv)
  have hsq1:=pow_le_pow_left₀ (norm_nonneg _) hstrong 2
  have hsq2:=pow_le_pow_left₀ (norm_nonneg _) hweak' 2
  constructor
  · simpa only [mul_pow] using hsq1
  · simpa only [mul_pow,mul_assoc] using hsq2

end GramCov.LocalEnergy
