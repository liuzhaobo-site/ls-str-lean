import Paper.SourceTransientPast
import Paper.SourceGlobalRecord
import Paper.SourceNoiseBoundary
import LegacyPaper002.BurstKernelTransfer
import Paper.SourceRecordAdapted
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.RecordMeasure
open Paper002.Moment.BurstWindow Paper002.Moment.GuoBursts
open scoped BigOperators
namespace GramCov.InitialTransient

noncomputable def actualTransientRow (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (cP : Fin m→ℕ→ℝ) (s_init : Paper002.ClosedState p q) (r w : ℕ→ℝ) (n : ℕ) : Paper002.Vec m:=
  fun i=>((sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*ᵥPaper002.closedTrajectory p q truth s_init r w n) (Fin.castAdd (k+1) i)
    -linearNoiseRun (sourceNoiseMatrix m Bc W) (sourceNoiseImpulse m Bc W) (fun j (_ : Unit)=>w j) n () i-
    preservedResponse (-(k:ℤ)) (polynomialFilter Bc (actualInputSignal p q truth s_init r w)-
      polynomialFilter Ac (actualOutputSignal p q truth s_init r w)) (cP i) (n:ℤ)

-- main.tex:230,234. The actual transient is independent of all future reference/control/noise values.
theorem source_actual_transient_row_independent (p q a k : ℕ) (truth : Paper002.Vec (p+(q+1))) (D Ac Bc : ℝ[X]) (hp : 1≤p)
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z Bc≠0)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : (a+1)+k+1=p+(q+1))
    (S : (Fin (a+1)→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) (a+1) Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat (a+1)) (hW : IsUnit W) (cP : Fin (a+1)→ℕ→ℝ)
    (hcP : ∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=(sourceWhitenedTransferNumerator p (q+1) (a+1) D S W i:PowerSeries ℝ))
    (s_init : Paper002.ClosedState p q) (r w r' w' : ℕ→ℝ) :
    ∀n : ℕ,actualTransientRow p q (a+1) k truth Ac Bc S W cP s_init r w n=
      actualTransientRow p q (a+1) k truth Ac Bc S W cP s_init r' w' n := by
  let Y:=actualOutputSignal p q truth s_init r w
  let U:=actualInputSignal p q truth s_init r w
  let Y':=actualOutputSignal p q truth s_init r' w'
  let U':=actualInputSignal p q truth s_init r' w'
  let ws:=actualNoiseSignal w
  let ws':=actualNoiseSignal w'
  have hY : ∀t : ℤ,t<0→Y t=Y' t:=by
    intro t ht
    obtain ⟨j,rfl⟩:=Int.eq_negSucc_of_lt_zero ht
    rfl
  have hU : ∀t : ℤ,t<0→U t=U' t:=by
    intro t ht
    obtain ⟨j,rfl⟩:=Int.eq_negSucc_of_lt_zero ht
    rfl
  have hw : ∀t : ℤ,t<0→ws t=ws' t:=by
    intro t ht
    obtain ⟨j,rfl⟩:=Int.eq_negSucc_of_lt_zero ht
    rfl
  have hplant (n : ℕ) : polynomialFilter (1+D*Ac) Y (n:ℤ)=polynomialFilter (D*Bc) U (n:ℤ)+ws (n:ℤ):=by
    simpa only [hmodelA,hmodelB] using actual_signal_plant_equation p q truth s_init r w n
  have hplant' (n : ℕ) : polynomialFilter (1+D*Ac) Y' (n:ℤ)=polynomialFilter (D*Bc) U' (n:ℤ)+ws' (n:ℤ):=by
    simpa only [hmodelA,hmodelB] using actual_signal_plant_equation p q truth s_init r' w' n
  have hh:=source_strong_transient_past p (q+1) a k D Ac Bc hp hmin hAc hA hB hsize S hS W hW cP hcP
    Y U ws Y' U' ws' hY hU hw hplant hplant'
  intro n
  funext i
  have hrow:=source_actual_regressor_coordinate_reindex p q (a+1) k truth Ac Bc S W s_init r w n
  have hrow':=source_actual_regressor_coordinate_reindex p q (a+1) k truth Ac Bc S W s_init r' w' n
  dsimp only at hrow hrow' hh
  simp only [actualTransientRow,hrow,hrow',finSumFinEquiv_symm_apply_castAdd,sourceNoiseMatrix,sourceNoiseImpulse]
  exact hh n i
end GramCov.InitialTransient
