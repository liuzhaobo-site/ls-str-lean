import Paper.PhysicalNoise
set_option autoImplicit false
namespace GramCov.RecordMeasure
open Polynomial Matrix GramCov.SourceWeak Paper002.Moment
open scoped BigOperators

theorem actual_gamma_strong_row (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (W : Matrix (Fin m) (Fin m) ℝ) (φ : Fin p ⊕ Fin q → ℝ) (i : Fin m) :
    let Γ:=LinearMap.toMatrix' ((fullCoordinateMap p q m k Ac Bc S).comp
      (Matrix.toLin' (strongWhiteningBlock m (k+1) W)))
    (Γᵀ*ᵥφ) (Sum.inl i)=signedParameterEquiv p q (S (Wᵀ*ᵥPi.single i (1:ℝ))) ⬝ᵥφ := by
  dsimp only
  rw [←whitened_coordinate_preimages]
  change (∑ a,(LinearMap.toMatrix' (fullCoordinateMap p q m k Ac Bc
    (S.comp (Matrix.toLin' Wᵀ)))) a (Sum.inl i)*φ a)=_
  simp_rw [full_coordinate_strong_columns]
  change (∑ a,(LinearMap.toMatrix' ((signedParameterEquiv p q).toLinearMap.comp
    (S.comp (Matrix.toLin' Wᵀ)))) a i*φ a)=_
  have he : (fun j : Fin m=>if j=i then (1:ℝ) else 0)=Pi.single i (1:ℝ) := by
    ext j
    simp only [Pi.single_apply]
  simp only [LinearMap.toMatrix'_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,Matrix.toLin'_apply,he]
  rfl

end GramCov.RecordMeasure
