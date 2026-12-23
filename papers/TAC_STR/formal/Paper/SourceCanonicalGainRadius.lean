import Paper.SourceCanonicalBall
import Paper.SourceFirOriginalHorizon
set_option autoImplicit false
open Matrix Polynomial
open GramCov.RLS GramCov.LocalEnergy GramCov.FrozenTracking
namespace GramCov.Nonexit

theorem source_canonical_gain_radius (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : Mat m) (hbij : Function.Bijective (GramCov.FrozenDerivative.actualParameterMap p (q+1) m k Ac Bc S W))
    (hb : truth (Fin.natAdd p 0)≠0) :
    ∃δ : ℝ,0<δ ∧ ∀s₀ : Paper002.ClosedState p q,
      ‖WithLp.toLp 2 (coordinateVector (canonicalError p q m k truth s₀.1.1 Ac Bc S W hbij))‖≤δ→Paper002.closedGain p q s₀≠0 := by
  let K:=‖euclideanOperator (sourceCoordinateMatrix p q m k Ac Bc S W)‖
  have hK : 0≤K:=norm_nonneg _
  let δ:=|truth (Fin.natAdd p 0)|/(2*(K+1))
  have hd : 0<δ:=div_pos (abs_pos.mpr hb) (by positivity)
  refine ⟨δ,hd,?_⟩
  intro s₀ hsmall hz
  have hphys:=source_canonical_error_physical_bound p q m k truth s₀.1.1 Ac Bc S W hbij
  have hco:=Paper002.Moment.euclidean_coordinate_abs_le (s₀.1.1-truth) (Fin.natAdd p 0)
  have hBound:=hco.trans (hphys.trans (mul_le_mul_of_nonneg_left hsmall hK))
  have hzero : s₀.1.1 (Fin.natAdd p 0)=0:=hz
  simp only [Pi.sub_apply,hzero,zero_sub,abs_neg] at hBound
  have heq : δ*(2*(K+1))=|truth (Fin.natAdd p 0)|:=div_mul_cancel₀ _ (by positivity)
  nlinarith only [hBound,heq,hd,hK]

end GramCov.Nonexit
