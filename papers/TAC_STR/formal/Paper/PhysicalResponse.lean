import Paper.ActualWeakDerivative
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import LegacyPaper002.SeriesDecay
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace GramCov.FrozenDerivative
open Matrix Polynomial PowerSeries Real Paper002.Moment
open scoped BigOperators Topology

noncomputable def filteredCoefficient {m a q n : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q))
    (N : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (G : PowerSeries ℝ) (j : ℕ) (e : Coordinates m a) : ℝ :=
  PowerSeries.coeff j (G*PowerSeries.mk (fun n=>quotientCoefficient b D N n e))

theorem filtered_coefficient_differentiable {m a q n : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q))
    (N : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (G : PowerSeries ℝ) (j : ℕ) (e : Coordinates m a)
    (he : (affineDenominator b D e).coeff 0≠0) :
    DifferentiableAt ℝ (filteredCoefficient b D N G j) e := by
  unfold filteredCoefficient
  simp only [PowerSeries.coeff_mul,PowerSeries.coeff_mk]
  exact DifferentiableAt.fun_sum (fun i hi=>
    (quotient_coefficient_differentiable b D N e he i.2).const_mul _)

theorem filtered_coefficient_derivative {m a q n : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q))
    (N : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (G : PowerSeries ℝ) (j : ℕ) (e v : Coordinates m a)
    (he : (affineDenominator b D e).coeff 0≠0) :
    fderiv ℝ (filteredCoefficient b D N G j) e v=
      PowerSeries.coeff j (G*PowerSeries.mk (fun n=>fderiv ℝ (quotientCoefficient b D N n) e v)) := by
  have hd:=HasFDerivAt.fun_sum (u:=Finset.antidiagonal j) (fun i _=>
    ((quotient_coefficient_differentiable b D N e he i.2).hasFDerivAt.const_mul (PowerSeries.coeff i.1 G)))
  have hfun:filteredCoefficient b D N G j=
      fun x=>∑i∈Finset.antidiagonal j,PowerSeries.coeff i.1 G*quotientCoefficient b D N i.2 x:=by
    funext x
    simp only [filteredCoefficient,PowerSeries.coeff_mul,PowerSeries.coeff_mk]
  rw [hfun,hd.fderiv]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    PowerSeries.coeff_mul,PowerSeries.coeff_mk]

theorem filtered_derivative_bound {m a q n : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q))
    (N : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (G : PowerSeries ℝ) (e v : Coordinates m a)
    (he : (affineDenominator b D e).coeff 0≠0) (U C ρ σ M : ℝ)
    (hU : 0≤U) (hC : 0≤C) (hρ : 0≤ρ)
    (hG : ∀j,|PowerSeries.coeff j G|≤U*ρ^j)
    (hQ : ∀j,|fderiv ℝ (quotientCoefficient b D N j) e v|≤C*ρ^j*(‖v.1‖+‖e.1‖*‖v.2‖))
    (hMbound : ∀j : ℕ,(j+1)*ρ^j≤M*σ^j) (j : ℕ) :
    |fderiv ℝ (filteredCoefficient b D N G j) e v|≤
      (U*C*M)*σ^j*(‖v.1‖+‖e.1‖*‖v.2‖) := by
  rw [filtered_coefficient_derivative b D N G j e v he]
  let Q:=PowerSeries.mk (fun n=>fderiv ℝ (quotientCoefficient b D N n) e v)
  have hDir:0≤‖v.1‖+‖e.1‖*‖v.2‖:=by positivity
  have hh:=Paper002.power_series_product_exponential G Q U (C*(‖v.1‖+‖e.1‖*‖v.2‖)) ρ hU
    (mul_nonneg hC hDir) hρ hG (fun k=>by simpa only [Q,PowerSeries.coeff_mk,mul_assoc,mul_left_comm,mul_comm] using hQ k) j
  have hmul:=mul_le_mul_of_nonneg_right (hMbound j) (mul_nonneg (mul_nonneg hU hC) hDir)
  exact hh.trans (by nlinarith only [hmul])

theorem finite_polynomial_filter_bound {d : ℕ} (P : Fin d→ℝ[X])
    (G : PowerSeries ℝ) (U ρ σ : ℝ) (hU : 0≤U) (hρ : 0<ρ)
    (hσ : 0<σ) (hρσ : ρ<σ) (hG : ∀j,|PowerSeries.coeff j G|≤U*ρ^j) :
    ∃C : ℝ,0≤C ∧ ∀i : Fin d,∀j : ℕ,
      |PowerSeries.coeff j ((P i : PowerSeries ℝ)*G)|≤C*σ^j := by
  have hp:∀i : Fin d,∃C : ℝ,0≤C ∧ ∀j,|PowerSeries.coeff j (P i : PowerSeries ℝ)|≤C*ρ^j:=
    fun i=>Paper002.polynomial_exponential_bound (P i) ρ hρ
  choose C hC hcoeff using hp
  obtain ⟨M,hM,hMb⟩:=Paper002.polynomial_prefactor_decay ρ σ hρ.le hσ hρσ
  have hsum0 : 0≤∑i,C i:=Finset.sum_nonneg (fun i hi=>hC i)
  refine ⟨(∑i,C i)*U*M,mul_nonneg (mul_nonneg hsum0 hU) hM,?_⟩
  intro i j
  have hCi:C i≤∑k,C k:=Finset.single_le_sum (fun k hk=>hC k) (Finset.mem_univ i)
  have hprod:=Paper002.power_series_product_exponential (P i : PowerSeries ℝ) G (C i) U ρ
    (hC i) hU hρ.le (hcoeff i) hG j
  have hmul:=mul_le_mul_of_nonneg_right (hMb j) (mul_nonneg (hC i) hU)
  have hsum:=mul_le_mul_of_nonneg_right hCi (mul_nonneg (mul_nonneg hU hM) (pow_nonneg hσ.le j))
  exact hprod.trans ((by nlinarith only [hmul]):_≤C i*U*M*σ^j) |>.trans (by nlinarith only [hsum])

noncomputable def filteredVectorCoefficient {d m a q n : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q))
    (N : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (G0 G : Fin d→PowerSeries ℝ) (j : ℕ) (e : Coordinates m a) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i=>PowerSeries.coeff j (G0 i)+filteredCoefficient b D N (G i) j e)

theorem filtered_vector_derivative_coordinate {d m a q n : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q))
    (N : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (G0 G : Fin d→PowerSeries ℝ) (j : ℕ) (e v : Coordinates m a)
    (he : (affineDenominator b D e).coeff 0≠0) (i : Fin d) :
    (fderiv ℝ (filteredVectorCoefficient b D N G0 G j) e v) i=
      fderiv ℝ (filteredCoefficient b D N (G i) j) e v := by
  have hd:DifferentiableAt ℝ (filteredVectorCoefficient b D N G0 G j) e:=by
    apply (differentiableAt_piLp 2).2
    intro i
    exact (filtered_coefficient_differentiable b D N (G i) j e he).const_add _
  have hc:HasFDerivAt (fun x=>PowerSeries.coeff j (G0 i)+filteredCoefficient b D N (G i) j x)
      ((PiLp.proj 2 (fun _ : Fin d=>ℝ) i).comp (fderiv ℝ (filteredVectorCoefficient b D N G0 G j) e)) e:=by
    simpa only [Function.comp_apply,filteredVectorCoefficient,PiLp.toLp_apply] using
      (PiLp.hasFDerivAt_apply 2 (filteredVectorCoefficient b D N G0 G j e) i).comp e hd.hasFDerivAt
  have hh:=hc.unique ((filtered_coefficient_differentiable b D N (G i) j e he).hasFDerivAt.const_add _)
  exact congrArg (fun L=>L v) hh

theorem finite_coordinate_norm_bound {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (B : ℝ)
    (hB : 0≤B) (hx : ∀i,|x i|≤B) : ‖x‖≤(d+1:ℝ)*B := by
  have hs:‖x‖^2≤(d:ℝ)*B^2:=by
    rw [EuclideanSpace.norm_sq_eq]
    calc _≤∑i : Fin d,B^2:=Finset.sum_le_sum (fun i hi=>by simpa only [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx i) 2)
         _=_:=by simp
  have hd:0≤(d:ℝ):=Nat.cast_nonneg d
  have htarget:0≤(d+1:ℝ)*B:=by positivity
  have hsq:(d:ℝ)*B^2≤((d+1:ℝ)*B)^2:=by nlinarith [sq_nonneg B,mul_nonneg (sq_nonneg (d:ℝ)) (sq_nonneg B)]
  nlinarith [norm_nonneg x]

theorem uniform_filtered_vector_derivative {d m a q n : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q))
    (N : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hmin : ∀z : ℂ,‖z‖≤1→((parameterPolynomial b).map Complex.ofRealHom).eval z≠0)
    (G0 G : Fin d→PowerSeries ℝ) (U σ : ℝ) (hU : 0≤U) (hσ : 0<σ) (hσ1 : σ<1)
    (hG : ∀i j,|PowerSeries.coeff j (G i)|≤U*σ^j) :
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧
      ∀e : Coordinates m a,‖e‖≤δ→∀v : Coordinates m a,∀j : ℕ,
        DifferentiableAt ℝ (filteredVectorCoefficient b D N G0 G j) e ∧
        ‖fderiv ℝ (filteredVectorCoefficient b D N G0 G j) e v‖≤
          C*ρ^j*(‖v.1‖+‖e.1‖*‖v.2‖) := by
  obtain ⟨δ0,C0,ρ0,hδ0,hC0,hρ0,hρ01,hQ⟩:=uniform_quotient_derivative b D N hmin
  obtain ⟨δ1,U1,V1,ρ1,hδ1,hU1,hV1,hρ1,hρ11,hi⟩:=affine_inverse_uniform b D hmin
  let ρ:=max ρ0 σ
  let τ:=(ρ+1)/2
  have hρ:0<ρ:=lt_of_lt_of_le hρ0 (le_max_left _ _)
  have hρlt:ρ<1:=max_lt hρ01 hσ1
  have hτ:0<τ:=by dsimp only [τ];linarith
  have hρτ:ρ<τ:=by dsimp only [τ];linarith
  have hτ1:τ<1:=by dsimp only [τ];linarith
  obtain ⟨M,hM,hMb⟩:=Paper002.polynomial_prefactor_decay ρ τ hρ.le hτ hρτ
  refine ⟨min δ0 δ1,(d+1:ℝ)*(U*C0*M),τ,lt_min hδ0 hδ1,by positivity,hτ,hτ1,?_⟩
  intro e he v j
  have he0:‖e‖≤δ0:=he.trans (min_le_left _ _)
  have he1:‖e‖≤δ1:=he.trans (min_le_right _ _)
  have hz:=(hi e he1).1
  have hdir:0≤‖v.1‖+‖e.1‖*‖v.2‖:=by positivity
  have hGc (i : Fin d) (k : ℕ):|PowerSeries.coeff k (G i)|≤U*ρ^k:=
    (hG i k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ.le (le_max_right _ _) k) hU)
  have hQc (k : ℕ):|fderiv ℝ (quotientCoefficient b D N k) e v|≤C0*ρ^k*(‖v.1‖+‖e.1‖*‖v.2‖):=
    (hQ e he0 v k).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0.le (le_max_left _ _) k) hC0) hdir)
  constructor
  · apply (differentiableAt_piLp 2).2
    intro i
    exact (filtered_coefficient_differentiable b D N (G i) j e hz).const_add _
  · have hb:=finite_coordinate_norm_bound (fderiv ℝ (filteredVectorCoefficient b D N G0 G j) e v)
      ((U*C0*M)*τ^j*(‖v.1‖+‖e.1‖*‖v.2‖)) (by positivity) (fun i=>by
        rw [filtered_vector_derivative_coordinate b D N G0 G j e v hz i]
        exact filtered_derivative_bound b D N (G i) e v hz U C0 ρ τ M hU hC0 hρ.le (hGc i) hQc hMb j)
    exact hb.trans_eq (by ring)

end GramCov.FrozenDerivative
