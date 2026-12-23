import Paper.BurstCrossEnergy
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Real Matrix Polynomial Paper002
open scoped BigOperators
namespace GramCov.RecordMeasure

theorem cross_prefix_three_part_decomposition {m k : ℕ} (gh g0 : ℕ → Vec m) (ψd ψe : ℕ → Vec k) (T : ℕ) :
    crossPrefix (fun t=>gh t+g0 t) (fun t=>ψd t+ψe t) T=
      crossPrefix g0 ψd T+crossPrefix gh ψd T+crossPrefix (fun t=>gh t+g0 t) ψe T := by
  ext i j
  simp only [crossPrefix,Matrix.sum_apply,Matrix.add_apply,Matrix.vecMulVec_apply,Pi.add_apply]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  ring

-- latex/main.tex:1049-1055. Deterministic Cauchy bounds for all terms except the already proved noise×known event.
theorem terminal_cross_energy_reduction {m k : ℕ} (Z0 : Matrix (Fin m) (Fin k) ℝ)
    (gh g0 : ℕ → Vec m) (ψd ψe : ℕ → Vec k) (T : ℕ) (Xknown : ℝ)
    (hknown : (∑i,∑j,(crossPrefix g0 ψd T i j)^2)≤Xknown) :
    let Eh:=∑t∈Finset.range T,‖WithLp.toLp 2 (gh t)‖^2
    let E0:=∑t∈Finset.range T,‖WithLp.toLp 2 (g0 t)‖^2
    let Ed:=∑t∈Finset.range T,‖WithLp.toLp 2 (ψd t)‖^2
    let Ee:=∑t∈Finset.range T,‖WithLp.toLp 2 (ψe t)‖^2
    ‖GramCov.euclideanOperator (Z0+crossPrefix (fun t=>gh t+g0 t) (fun t=>ψd t+ψe t) T)‖^2≤
      4*‖GramCov.euclideanOperator Z0‖^2+4*((m*k:ℕ):ℝ)*(Xknown+Eh*Ed+2*(Eh+E0)*Ee) := by
  dsimp only
  rw [cross_prefix_three_part_decomposition]
  have hfour:=four_operator_square_le Z0 (crossPrefix g0 ψd T) (crossPrefix gh ψd T)
    (crossPrefix (fun t=>gh t+g0 t) ψe T)
  have hd : (0:ℝ)≤((m*k:ℕ):ℝ):=Nat.cast_nonneg _
  have hb:=(rectangular_operator_frobenius_square (crossPrefix g0 ψd T)).trans
    (mul_le_mul_of_nonneg_left hknown hd)
  have hc:=(rectangular_operator_frobenius_square (crossPrefix gh ψd T)).trans
    (mul_le_mul_of_nonneg_left (cross_prefix_frobenius_energy gh ψd T) hd)
  have hde:=(rectangular_operator_frobenius_square (crossPrefix (fun t=>gh t+g0 t) ψe T)).trans
    (mul_le_mul_of_nonneg_left (cross_prefix_frobenius_energy (fun t=>gh t+g0 t) ψe T) hd)
  have hsum:=vector_prefix_add_energy gh g0 T
  have heNon : 0≤∑t∈Finset.range T,‖WithLp.toLp 2 (ψe t)‖^2:=by positivity
  have hm:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum heNon) hd
  simp only [add_assoc] at hfour ⊢
  nlinarith only [hfour,hb,hc,hde,hm]

-- This scalar reduction retains the exact Z0; it is not an assumption that Z0 is zero or already negligible.
theorem terminal_cross_scale_reduction (d K A J Λ Δ Z0 X : ℝ)
    (hd : 0≤d) (hK : 0≤K) (hA : 0≤A) (hJ : 0<J) (hΛ : 0≤Λ) (hΔ : 0≤Δ) (hAJ : A≤J*Λ)
    (Eh E0 Ed Ee Xknown : ℝ) (hEh : 0≤Eh) (hE0 : 0≤E0) (hEd : 0≤Ed) (hEe : 0≤Ee)
    (hEhA : Eh≤K*A) (hE0J : E0≤K*J*Λ) (hEdJ : Ed≤K*J*Λ) (hEeJ : Ee≤K*Δ*J*Λ)
    (hknown : Xknown≤K*J*Λ)
    (hX : X≤4*Z0+4*d*(Xknown+Eh*Ed+2*(Eh+E0)*Ee)) :
    X≤4*Z0+4*d*K*J*Λ+4*d*K^2*A*J*Λ+16*d*K^2*Δ*J^2*Λ^2 := by
  have hprod:=mul_le_mul hEhA hEdJ hEd (by positivity : 0≤K*A)
  have hsum : Eh+E0≤2*K*J*Λ:=by
    have hm:=mul_le_mul_of_nonneg_left hAJ hK
    nlinarith only [hEhA,hE0J,hm]
  have hres:=mul_le_mul hsum hEeJ hEe (by positivity : 0≤2*K*J*Λ)
  have hm1:=mul_le_mul_of_nonneg_left hprod (by positivity : 0≤4*d)
  have hm2:=mul_le_mul_of_nonneg_left hres (by positivity : 0≤8*d)
  have hm3:=mul_le_mul_of_nonneg_left hknown (by positivity : 0≤4*d)
  nlinarith only [hX,hm1,hm2,hm3]

end GramCov.RecordMeasure
