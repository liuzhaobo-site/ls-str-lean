import Paper.SourceAnnihilatorCompatibility
import Paper.SourceAnnihilatorCE
import Paper.SourceCovarianceYoung
set_option autoImplicit false
set_option maxHeartbeats 9000000
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators
namespace GramCov.LocalEnergy

theorem source_annihilator_covariance_blocks (p q m k : ℕ) (D Ac Bc : ℝ[X]) (hD : D≠0) (hDdeg : D.natDegree≤k)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1) (hsize : m+k+1=p+(q+1))
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id) (W : GramCov.RLS.Mat m) (hW : IsUnit W) :
    let T:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
    ∃δ cr Cr cs Cs cw Cw : ℝ,0<δ ∧ 0<cr ∧ 0<Cr ∧ 0<cs ∧ 0<Cs ∧ 0<cw ∧ 0<Cw ∧
      ∀e : Coordinates m (k+1),‖e‖≤δ→
      let f:=coordinateVector e
      let C:=frozenComparisonNoise p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T f
      let Q:=C*Cᵀ
      (cr*‖e.1‖^2≤f ⬝ᵥ(Q*ᵥf) ∧ f ⬝ᵥ(Q*ᵥf)≤Cr*‖e.1‖^2) ∧
      (∀x : EuclideanSpace ℝ (Fin m),cs*‖x‖^2≤Fin.append (WithLp.ofLp x) 0 ⬝ᵥ(Q*ᵥFin.append (WithLp.ofLp x) 0) ∧
        Fin.append (WithLp.ofLp x) 0 ⬝ᵥ(Q*ᵥFin.append (WithLp.ofLp x) 0)≤Cs*‖x‖^2) ∧
      (∀y : EuclideanSpace ℝ (Fin (k+1)),cw*‖e.1‖^2*‖y‖^2≤Fin.append 0 (WithLp.ofLp y) ⬝ᵥ(Q*ᵥFin.append 0 (WithLp.ofLp y)) ∧
        Fin.append 0 (WithLp.ofLp y) ⬝ᵥ(Q*ᵥFin.append 0 (WithLp.ofLp y))≤Cw*‖e.1‖^2*‖y‖^2) := by
  dsimp only
  let T:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
  obtain ⟨cr,Cr,hcr,hCr,hres⟩:=GramCov.RecordMeasure.source_actual_frozen_residual_gain p (q+1) m k D Ac Bc hD hDdeg hAc hA hB hsize S hS W hW
  obtain ⟨δ,cs,Cs,hδ,hcs,hCs,hstrong⟩:=GramCov.RecordMeasure.source_actual_strong_covariance_neighborhood p (q+1) m k D Ac Bc hD hDdeg hAc hA hB hsize S hS W hW
  obtain ⟨cw,Cw,hcw,hCw,hweak⟩:=GramCov.RecordMeasure.source_actual_weak_covariance_gain p (q+1) m k D Ac Bc hAc hA hB hsize S hS W hW
  refine ⟨δ/2,cr,Cr,cs,Cs,cw,Cw,by positivity,hcr,hCr,hcs,hCs,hcw,hCw,?_⟩
  intro e he
  let f:=coordinateVector e
  let raw:=chronologicalMatrix (rawNoiseMatrix (p+(q+1)-1) p (q+1)
    (1+D*Ac+outputIncrement p (T f).1) (D*Bc+Polynomial.ofFn (q+1) (T f).2))
  let CC:=frozenComparisonNoise p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T f
  let CS:=W*(strongDirectionMatrix p (q+1) m S)ᵀ*raw
  let CW:=(weakDirectionMatrix p (q+1) k Ac Bc)ᵀ*raw
  have hnorm : ‖WithLp.toLp 2 f‖≤δ:=(coordinate_vector_euclidean_bound m (k+1) e).trans (by linarith)
  have hβ : WithLp.toLp 2 (fun i : Fin m=>f (Fin.castAdd (k+1) i))=e.1:=by ext i;simp [f,coordinateVector]
  have hres':=hres f
  rw [hβ] at hres'
  refine ⟨hres',?_,?_⟩
  · intro x
    have hs:=hstrong (WithLp.toLp 2 f) hnorm x
    change cs*‖x‖^2≤WithLp.ofLp x ⬝ᵥ((CS*CSᵀ)*ᵥWithLp.ofLp x) ∧
      WithLp.ofLp x ⬝ᵥ((CS*CSᵀ)*ᵥWithLp.ofLp x)≤Cs*‖x‖^2 at hs
    have hfull:=actual_matrix_gram_energy CC (WithLp.toLp 2 (Fin.append (WithLp.ofLp x) 0))
    simp only [WithLp.ofLp_toLp] at hfull
    have hAction:=GramCov.RecordMeasure.source_actual_covariance_action p (q+1) m k D Ac Bc S W f (WithLp.ofLp x) 0
    change CCᵀ*ᵥFin.append (WithLp.ofLp x) 0=CSᵀ*ᵥWithLp.ofLp x+CWᵀ*ᵥ0 at hAction
    rw [hAction,Matrix.mulVec_zero,add_zero] at hfull
    have hpart:=actual_matrix_gram_energy CS x
    have heq:=hfull.trans hpart.symm
    change cs*‖x‖^2≤Fin.append (WithLp.ofLp x) 0 ⬝ᵥ((CC*CCᵀ)*ᵥFin.append (WithLp.ofLp x) 0) ∧
      Fin.append (WithLp.ofLp x) 0 ⬝ᵥ((CC*CCᵀ)*ᵥFin.append (WithLp.ofLp x) 0)≤Cs*‖x‖^2
    rw [heq]
    exact hs
  · intro y
    have hw:=hweak f y
    rw [hβ] at hw
    change cw*‖e.1‖^2*‖y‖^2≤WithLp.ofLp y ⬝ᵥ((CW*CWᵀ)*ᵥWithLp.ofLp y) ∧
      WithLp.ofLp y ⬝ᵥ((CW*CWᵀ)*ᵥWithLp.ofLp y)≤Cw*‖e.1‖^2*‖y‖^2 at hw
    have hfull:=actual_matrix_gram_energy CC (WithLp.toLp 2 (Fin.append 0 (WithLp.ofLp y)))
    simp only [WithLp.ofLp_toLp] at hfull
    have hAction:=GramCov.RecordMeasure.source_actual_covariance_action p (q+1) m k D Ac Bc S W f 0 (WithLp.ofLp y)
    change CCᵀ*ᵥFin.append 0 (WithLp.ofLp y)=CSᵀ*ᵥ0+CWᵀ*ᵥWithLp.ofLp y at hAction
    rw [hAction,Matrix.mulVec_zero,zero_add] at hfull
    have hpart:=actual_matrix_gram_energy CW y
    have heq:=hfull.trans hpart.symm
    change cw*‖e.1‖^2*‖y‖^2≤Fin.append 0 (WithLp.ofLp y) ⬝ᵥ((CC*CCᵀ)*ᵥFin.append 0 (WithLp.ofLp y)) ∧
      Fin.append 0 (WithLp.ofLp y) ⬝ᵥ((CC*CCᵀ)*ᵥFin.append 0 (WithLp.ofLp y))≤Cw*‖e.1‖^2*‖y‖^2
    rw [heq]
    exact hw
end GramCov.LocalEnergy
