import Paper.StableFrobenius
import Paper.StableSpectrum
import Paper.NoiseRecursion
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Real Matrix Finset Filter
open scoped BigOperators Topology
namespace GramCov.StableEstimates

theorem stable_power_entry_tendsto_zero {b : ℕ} (F : GramCov.RLS.Mat b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1) (i j : Fin b) :
    Tendsto (fun n : ℕ=>(F^n) i j) atTop (nhds 0) := by
  have hs:=GramCov.stable_matrix_impulse_summable F (Pi.single j (1:ℝ)) hF i
  have ht:=hs.tendsto_atTop_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,if_true,Real.norm_eq_abs] using ht

-- main.tex451: injectivity of the genuine stable Lyapunov map, proved from spectral stability.
theorem stable_lyapunov_kernel {b : ℕ} (F : GramCov.RLS.Mat b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (X : GramCov.RLS.Mat b) (hX : X=F*X*Fᵀ) : X=0 := by
  have he (n : ℕ) : X=(F^n)*X*(F^n)ᵀ := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        X=F*X*Fᵀ:=hX
        _=F*((F^n)*X*(F^n)ᵀ)*Fᵀ:=by rw [←ih]
        _=(F^(n+1))*X*(F^(n+1))ᵀ:=by
          simp only [pow_succ',Matrix.transpose_mul,Matrix.mul_assoc]
  ext i j
  have ht : Tendsto (fun n : ℕ=>((F^n)*X*(F^n)ᵀ) i j) atTop (nhds 0) := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    have hh:=tendsto_finset_sum Finset.univ (fun k _=>
      (tendsto_finset_sum Finset.univ (fun l _=>
        (stable_power_entry_tendsto_zero F hF i l).mul_const (X l k))).mul
        (stable_power_entry_tendsto_zero F hF j k))
    simpa only [zero_mul,mul_zero,sum_const_zero] using hh
  have hc : Tendsto (fun _ : ℕ=>X i j) atTop (nhds 0) := by simpa only [←he] using ht
  exact tendsto_nhds_unique tendsto_const_nhds hc

noncomputable def matrixFromEuclidean {b : ℕ} (x : EuclideanSpace ℝ (Fin b×Fin b)) : GramCov.RLS.Mat b := fun i j=>x (i,j)

noncomputable def lyapunovEuclidean {b : ℕ} (F : GramCov.RLS.Mat b) :
    EuclideanSpace ℝ (Fin b×Fin b) →ₗ[ℝ] EuclideanSpace ℝ (Fin b×Fin b) where
  toFun x:=matrixEuclidean (matrixFromEuclidean x-F*matrixFromEuclidean x*Fᵀ)
  map_add' x y:=by
    ext ij
    simp [matrixEuclidean,matrixFromEuclidean,Matrix.mul_apply,Finset.sum_add_distrib,mul_add,add_mul]
    ring
  map_smul' a x:=by
    ext ij
    simp only [matrixEuclidean,matrixFromEuclidean,PiLp.toLp_apply,PiLp.smul_apply,
      Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,smul_eq_mul]
    rw [mul_sub]
    congr 1
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    simp only [RingHom.id_apply]
    ring

theorem stable_lyapunov_norm_inverse {b : ℕ} (F : GramCov.RLS.Mat b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1) :
    ∃K : ℝ,0<K ∧ ∀X : GramCov.RLS.Mat b,
      ‖matrixEuclidean X‖≤K*‖matrixEuclidean (X-F*X*Fᵀ)‖ := by
  have hinj : Function.Injective (lyapunovEuclidean F) := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hmat : matrixFromEuclidean x=F*matrixFromEuclidean x*Fᵀ := by
      apply sub_eq_zero.mp
      ext i j
      exact congrArg (fun u=>u (i,j)) hx
    have hz:=stable_lyapunov_kernel F hF (matrixFromEuclidean x) hmat
    ext ij
    exact congrArg (fun A=>A ij.1 ij.2) hz
  obtain ⟨K,hK,hbound⟩:=(lyapunovEuclidean F).injective_iff_antilipschitz.mp hinj
  refine ⟨K,hK,?_⟩
  intro X
  have hh:=hbound.le_mul_dist (matrixEuclidean X) 0
  simpa only [map_zero,dist_zero_right,lyapunovEuclidean,matrixEuclidean,matrixFromEuclidean] using hh

end GramCov.StableEstimates
