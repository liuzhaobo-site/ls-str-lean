import Paper.SourceCovarianceYoung
import Paper.SourceInformationWindows

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators

/-- The actual varying covariance sum supplies strong linear and weak logarithmic information on every finite stopped prefix. All leading constants are chosen before the trajectory and its remainder. -/
theorem source_actual_covariance_information (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hD : D≠0) (hDdeg : D.natDegree≤k)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) :
    ∃δ : ℝ,0<δ ∧ ∀U l : ℝ,0≤U→0<l→∃cs cw CE : ℝ,0<cs ∧ 0<cw ∧ 0≤CE ∧
      ∀(f : ℕ→Vec (m+(k+1)))(H E : ℝ)(N : ℕ),1≤H→0≤E→
      let T:=sourceFiniteParameterMap p q m k Ac Bc S W
      let CC:=fun t=>frozenComparisonNoise p q (m+(k+1)) (1+D*Ac) (D*Bc) T (f t)
      let β:=fun t=>WithLp.toLp 2 (fun i : Fin m=>f t (Fin.castAdd (k+1) i))
      (∀t<N,‖WithLp.toLp 2 (f t)‖≤δ)→
      (∀M≤N,(∑t∈Finset.range M,‖β t‖^2)≤U*Real.log (1+(M:ℝ)/H)+E)→
      (∀M≤N,l*Real.log (1+(M:ℝ)/H)-E≤∑t∈Finset.range M,‖β t‖^2)→
      ∀(x : Vec m)(y : Vec (k+1)),
        cs*(N:ℝ)*‖WithLp.toLp 2 x‖^2+cw*Real.log (1+(N:ℝ)/H)*‖WithLp.toLp 2 y‖^2-
          CE*(E+1)*‖WithLp.toLp 2 y‖^2≤
          Fin.append x y ⬝ᵥ((∑t∈Finset.range N,CC t*(CC t)ᵀ)*ᵥFin.append x y) := by
  obtain ⟨δ,a,b,B,hδ,ha,hb,hB0,hgain⟩:=source_actual_covariance_young_bounds p q m k D Ac Bc hD hDdeg hAc hA hB hsize S hS W hW
  refine ⟨δ,hδ,?_⟩
  intro U l hU hl
  obtain ⟨d,hd,cs,cw,CE,hcs,hcw,hCE,hwindow⟩:=integer_two_window_information a b B U l ha hb hB0 hU hl
  refine ⟨cs,cw,CE,hcs,hcw,hCE,?_⟩
  intro f H E N hH hE
  dsimp only
  let T:=sourceFiniteParameterMap p q m k Ac Bc S W
  let CC:=fun t=>frozenComparisonNoise p q (m+(k+1)) (1+D*Ac) (D*Bc) T (f t)
  let β:=fun t=>WithLp.toLp 2 (fun i : Fin m=>f t (Fin.castAdd (k+1) i))
  intro hf hupper hlower x y
  let qf:=fun t=>Fin.append x y ⬝ᵥ((CC t*(CC t)ᵀ)*ᵥFin.append x y)
  have hq (t : ℕ) : 0≤qf t:=by
    have hh:=actual_matrix_gram_energy (CC t) (WithLp.toLp 2 (Fin.append x y))
    change qf t=_ at hh
    rw [hh]
    exact sq_nonneg _
  have hh:=hwindow qf (fun t=>‖β t‖^2) H E (‖WithLp.toLp 2 x‖^2) (‖WithLp.toLp 2 y‖^2) N
    hH hE (sq_nonneg _) (sq_nonneg _) (fun t ht=>hq t)
    (fun t ht=>(hgain (f t) (hf t ht) x y).1) (fun t ht=>(hgain (f t) (hf t ht) x y).2)
    hupper hlower
  rw [Matrix.sum_mulVec,dotProduct_sum]
  exact hh

end GramCov.RecordMeasure
