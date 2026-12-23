import Paper.SourceCoordinateRLS
import Paper.ParameterMetric
import Paper.StoppedNoiseConsequences

set_option autoImplicit false
set_option maxHeartbeats 2400000
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators MatrixOrder
namespace GramCov.LocalEnergy

theorem physical_prior_from_coordinate_prior {n d : ℕ}
    (Γ : Matrix (Fin n) (Fin d) ℝ) (A : Mat n) (L K : ℝ)
    (hΓ : Function.Surjective (fun y : Vec d=>Γ*ᵥy))
    (hL : 0≤L) (hK : 0<K) (hsize : ‖GramCov.euclideanOperator Γ‖^2≤K)
    (hprior : ∀y : Vec d,L*coordinateSquare y≤y ⬝ᵥ((Γᵀ*A*Γ)*ᵥy)) :
    ∀x : Vec n,(L/K)*coordinateSquare x≤x ⬝ᵥ(A*ᵥx) := by
  intro x
  obtain ⟨y,rfl⟩:=hΓ x
  have hn:= (GramCov.euclideanOperator Γ).le_opNorm (WithLp.toLp 2 y)
  rw [GramCov.euclidean_operator_apply] at hn
  have hsq:=pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [mul_pow,←coordinate_square_euclidean,←coordinate_square_euclidean] at hsq
  have hx : coordinateSquare (Γ*ᵥy)≤K*coordinateSquare y :=
    hsq.trans (mul_le_mul_of_nonneg_right hsize (Finset.sum_nonneg (fun i _=>sq_nonneg _)))
  have hscaled:=mul_le_mul_of_nonneg_left hx (div_nonneg hL hK.le)
  have hpair:=rectangular_congruence_pairing Γ A y y
  have hbound:=hprior y
  rw [hpair] at hbound
  exact hscaled.trans (by simpa only [←mul_assoc,div_mul_cancel₀ _ hK.ne'] using hbound)

theorem source_physical_prior_scale (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W)) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    ∃K : ℝ,1≤K ∧ ∀(A : Mat (p+(q+1))) (L : ℝ),A.PosDef→K≤L→
      (∀y : Vec (m+(k+1)),L*coordinateSquare y≤y ⬝ᵥ((Γᵀ*A*Γ)*ᵥy))→
      1≤L/K ∧ L/K≤L ∧ (L/K) • (1 : Mat (p+(q+1)))≤A := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let K:=1+‖GramCov.euclideanOperator Γ‖^2
  have hK1 : 1≤K:=by dsimp only [K];linarith [sq_nonneg ‖GramCov.euclideanOperator Γ‖]
  have hK : 0<K:=zero_lt_one.trans_le hK1
  refine ⟨K,hK1,?_⟩
  intro A L hA hL hprior
  have hL0 : 0≤L:=hK.le.trans hL
  have hp:=physical_prior_from_coordinate_prior Γ A L K
    (source_coordinate_bijective p q m k Ac Bc S W hbij).2 hL0 hK
    (by dsimp only [K];linarith) hprior
  refine ⟨(le_div_iff₀ hK).mpr (by simpa using hL),?_,prior_order_from_quadratic A hA (L/K) hp⟩
  apply (div_le_iff₀ hK).mpr
  nlinarith only [mul_nonneg hL0 (sub_nonneg.mpr hK1)]

theorem source_canonical_ball_physical (p q m k : ℕ) (truth estimate : Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W)) (δ : ℝ)
    (he : ‖canonicalError p q m k truth estimate Ac Bc S W hbij‖≤
      δ/(1+‖parameterErrorEmbedding p q m k Ac Bc S W‖)) :
    ‖WithLp.toLp 2 (estimate-truth)‖≤δ := by
  have hh:=parameter_error_ball p q m k truth Ac Bc S W
    (canonicalError p q m k truth estimate Ac Bc S W hbij) δ he
  rw [canonical_error_reconstruction] at hh
  exact hh

theorem prior_scale_log_clock (L H K : ℝ) (hL : 0<L) (hH : 0<H) (hK : 0<K) :
    Real.log (H/(L/K))=Real.log (H/L)+Real.log K := by
  have he : H/(L/K)=(H/L)*K:=by field_simp
  rw [he,Real.log_mul (div_ne_zero hH.ne' hL.ne') hK.ne']

end GramCov.LocalEnergy
