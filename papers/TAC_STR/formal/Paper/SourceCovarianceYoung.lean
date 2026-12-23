import Paper.SourceCovarianceBlocks
import Paper.InformationWindows

set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators

/-- The unchanged source weak columns realize the same weak coefficient map. -/
theorem source_weak_direction_action (p q k : ℕ) (Ac Bc : ℝ[X]) (y : Fin (k+1)→ℝ) :
    weakDirectionMatrix p q k Ac Bc*ᵥy=signedParameterEquiv p q (weakCoefficientMap p q k Ac Bc y) := by
  let T:=fullCoordinateMap p q 0 k Ac Bc 0
  have he : weakDirectionMatrix p q k Ac Bc*ᵥy=LinearMap.toMatrix' T*ᵥSum.elim 0 y:=by
    ext a
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Pi.zero_apply,mul_zero,Finset.sum_const_zero,zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    rw [full_coordinate_weak_columns]
  rw [he,LinearMap.toMatrix'_mulVec]
  simp only [T,fullCoordinateMap,splitCoefficientMap,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    Prod.fst_zero,LinearMap.zero_apply,zero_add]
  congr 2

/-- The actual finite covariance splits into its strong and weak noise rows without changing Gamma. -/
theorem source_actual_covariance_action (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ))) (W : GramCov.RLS.Mat m)
    (f : Vec (m+(k+1))) (x : Vec m) (y : Vec (k+1)) :
    let T:=sourceFiniteParameterMap p q m k Ac Bc S W
    let raw:=chronologicalMatrix (rawNoiseMatrix (p+q-1) p q
      (1+D*Ac+outputIncrement p (T f).1) (D*Bc+Polynomial.ofFn q (T f).2))
    let Cs:=W*(strongDirectionMatrix p q m S)ᵀ*raw
    let Cw:=(weakDirectionMatrix p q k Ac Bc)ᵀ*raw
    (frozenComparisonNoise p q (m+(k+1)) (1+D*Ac) (D*Bc) T f)ᵀ*ᵥFin.append x y=
      Csᵀ*ᵥx+Cwᵀ*ᵥy := by
  dsimp only
  let T:=sourceFiniteParameterMap p q m k Ac Bc S W
  let raw:=chronologicalMatrix (rawNoiseMatrix (p+q-1) p q
    (1+D*Ac+outputIncrement p (T f).1) (D*Bc+Polynomial.ofFn q (T f).2))
  have ht : T (Fin.append x y)=S (Wᵀ*ᵥx)+weakCoefficientMap p q k Ac Bc y:=by
    change actualParameterMap p q m k Ac Bc S W (coordinatesOfVector m (k+1) (Fin.append x y))=_
    have hc : coordinatesOfVector m (k+1) (Fin.append x y)=(WithLp.toLp 2 x,WithLp.toLp 2 y):=by
      apply Prod.ext <;> ext i <;> simp [coordinatesOfVector]
    rw [hc]
    rfl
  change ((LinearMap.toMatrix' ((signedParameterEquiv p q).toLinearMap.comp T))ᵀ*raw)ᵀ*ᵥFin.append x y=_
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,←Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec]
  change rawᵀ*ᵥsignedParameterEquiv p q (T (Fin.append x y))=_
  rw [ht,map_add,Matrix.mulVec_add]
  congr 1
  · simp only [Matrix.transpose_mul,Matrix.transpose_transpose,←Matrix.mulVec_mulVec]
    change rawᵀ*ᵥsignedParameterEquiv p q (S (Wᵀ*ᵥx))=rawᵀ*ᵥ(strongDirectionMatrix p q m S*ᵥ(Wᵀ*ᵥx))
    rw [strongDirectionMatrix,LinearMap.toMatrix'_mulVec]
    rfl
  · rw [Matrix.transpose_mul,Matrix.transpose_transpose,←Matrix.mulVec_mulVec,source_weak_direction_action]

/-- Each actual varying covariance has the two complementary Young bounds needed by the original short-window argument. -/
theorem source_actual_covariance_young_bounds (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hD : D≠0) (hDdeg : D.natDegree≤k)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) :
    ∃δ a b B : ℝ,0<δ ∧ 0<a ∧ 0<b ∧ 0≤B ∧
      ∀(f : Vec (m+(k+1))),‖WithLp.toLp 2 f‖≤δ→
      let T:=sourceFiniteParameterMap p q m k Ac Bc S W
      let CC:=frozenComparisonNoise p q (m+(k+1)) (1+D*Ac) (D*Bc) T f
      let β:=WithLp.toLp 2 (fun i : Fin m=>f (Fin.castAdd (k+1) i))
      ∀(x : Vec m)(y : Vec (k+1)),
        a*‖WithLp.toLp 2 x‖^2-B*‖β‖^2*‖WithLp.toLp 2 y‖^2≤
          Fin.append x y ⬝ᵥ((CC*CCᵀ)*ᵥFin.append x y) ∧
        b*‖β‖^2*‖WithLp.toLp 2 y‖^2-B*‖WithLp.toLp 2 x‖^2≤
          Fin.append x y ⬝ᵥ((CC*CCᵀ)*ᵥFin.append x y) := by
  obtain ⟨δ,cs,Cs,hδ,hcs,hCs,hstrong⟩:=source_actual_strong_covariance_neighborhood p q m k D Ac Bc hD hDdeg hAc hA hB hsize S hS W hW
  obtain ⟨cw,Cw,hcw,hCw,hweak⟩:=source_actual_weak_covariance_gain p q m k D Ac Bc hAc hA hB hsize S hS W hW
  let B:=max Cs Cw
  refine ⟨δ,cs/2,cw/2,B,hδ,by positivity,by positivity,(hCs.le.trans (le_max_left _ _)),?_⟩
  intro f hf
  dsimp only
  let T:=sourceFiniteParameterMap p q m k Ac Bc S W
  let raw:=chronologicalMatrix (rawNoiseMatrix (p+q-1) p q
    (1+D*Ac+outputIncrement p (T f).1) (D*Bc+Polynomial.ofFn q (T f).2))
  let CS:=W*(strongDirectionMatrix p q m S)ᵀ*raw
  let CW:=(weakDirectionMatrix p q k Ac Bc)ᵀ*raw
  let β:=WithLp.toLp 2 (fun i : Fin m=>f (Fin.castAdd (k+1) i))
  intro x y
  have hs:=hstrong (WithLp.toLp 2 f) hf (WithLp.toLp 2 x)
  have hw:=hweak f (WithLp.toLp 2 y)
  dsimp only at hs hw
  rw [actual_matrix_gram_energy] at hs hw
  change cs*‖WithLp.toLp 2 x‖^2≤‖WithLp.toLp 2 (CSᵀ*ᵥx)‖^2 ∧
    ‖WithLp.toLp 2 (CSᵀ*ᵥx)‖^2≤Cs*‖WithLp.toLp 2 x‖^2 at hs
  change cw*‖β‖^2*‖WithLp.toLp 2 y‖^2≤‖WithLp.toLp 2 (CWᵀ*ᵥy)‖^2 ∧
    ‖WithLp.toLp 2 (CWᵀ*ᵥy)‖^2≤Cw*‖β‖^2*‖WithLp.toLp 2 y‖^2 at hw
  have hq:=actual_matrix_gram_energy (frozenComparisonNoise p q (m+(k+1)) (1+D*Ac) (D*Bc) T f)
    (WithLp.toLp 2 (Fin.append x y))
  simp only [WithLp.ofLp_toLp] at hq
  rw [source_actual_covariance_action] at hq
  change _=‖WithLp.toLp 2 (CSᵀ*ᵥx+CWᵀ*ᵥy)‖^2 at hq
  rw [hq]
  have htri1:=norm_add_le (WithLp.toLp 2 (CSᵀ*ᵥx+CWᵀ*ᵥy)) (-WithLp.toLp 2 (CWᵀ*ᵥy))
  have htri2:=norm_add_le (WithLp.toLp 2 (CSᵀ*ᵥx+CWᵀ*ᵥy)) (-WithLp.toLp 2 (CSᵀ*ᵥx))
  have hv1 : WithLp.toLp 2 (CSᵀ*ᵥx+CWᵀ*ᵥy)+(-WithLp.toLp 2 (CWᵀ*ᵥy))=WithLp.toLp 2 (CSᵀ*ᵥx):=by
    apply WithLp.ofLp_injective;change CSᵀ*ᵥx+CWᵀ*ᵥy+(-(CWᵀ*ᵥy))=_;abel
  have hv2 : WithLp.toLp 2 (CSᵀ*ᵥx+CWᵀ*ᵥy)+(-WithLp.toLp 2 (CSᵀ*ᵥx))=WithLp.toLp 2 (CWᵀ*ᵥy):=by
    apply WithLp.ofLp_injective;change CSᵀ*ᵥx+CWᵀ*ᵥy+(-(CSᵀ*ᵥx))=_;abel
  rw [hv1,norm_neg] at htri1
  rw [hv2,norm_neg] at htri2
  have hs1:=pow_le_pow_left₀ (norm_nonneg _) htri1 2
  have hs2:=pow_le_pow_left₀ (norm_nonneg _) htri2 2
  have hb1:=mul_le_mul_of_nonneg_right (le_max_left Cs Cw) (sq_nonneg ‖WithLp.toLp 2 x‖)
  have hb2:=mul_le_mul_of_nonneg_right (le_max_right Cs Cw) (mul_nonneg (sq_nonneg ‖β‖) (sq_nonneg ‖WithLp.toLp 2 y‖))
  change (cs/2)*‖WithLp.toLp 2 x‖^2-B*‖β‖^2*‖WithLp.toLp 2 y‖^2≤_ ∧
    (cw/2)*‖β‖^2*‖WithLp.toLp 2 y‖^2-B*‖WithLp.toLp 2 x‖^2≤_
  dsimp only [B] at *
  constructor <;> nlinarith [sq_nonneg (‖WithLp.toLp 2 (CSᵀ*ᵥx+CWᵀ*ᵥy)‖-‖WithLp.toLp 2 (CWᵀ*ᵥy)‖),
    sq_nonneg (‖WithLp.toLp 2 (CSᵀ*ᵥx+CWᵀ*ᵥy)‖-‖WithLp.toLp 2 (CSᵀ*ᵥx)‖)]

end GramCov.RecordMeasure
