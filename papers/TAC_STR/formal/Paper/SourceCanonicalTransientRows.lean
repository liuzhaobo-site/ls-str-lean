import Paper.SourceFixedTransientData
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace GramCov.GlobalActual
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.RecordMeasure GramCov.InitialTransient
open Paper002.Moment.BurstWindow
open scoped BigOperators

-- main.tex230,234,325–329: the deterministic zero-future representative is the actual transient for every real trajectory.
theorem source_canonical_transient_actual_rows (p q a k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (D Ac Bc : ℝ[X]) (hp : 1≤p)
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z Bc≠0)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : (a+1)+k+1=p+(q+1))
    (S : (Fin (a+1)→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) (a+1) Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat (a+1)) (hW : IsUnit W) (cP : Fin (a+1)→ℕ→ℝ)
    (hcP : ∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=
      (sourceWhitenedTransferNumerator p (q+1) (a+1) D S W i:PowerSeries ℝ))
    (s_init : Paper002.ClosedState p q) (r w : ℕ→ℝ) :
    actualTransientRows p q (a+1) k truth Ac Bc S W cP s_init r w
      (fun n=>actualTransientRow p q (a+1) k truth Ac Bc S W cP s_init 0 0 n) := by
  intro n i
  have hh:=source_actual_transient_row_independent p q a k truth D Ac Bc hp hmodelA hmodelB hmin
    hAc hA hB hsize S hS W hW cP hcP s_init r w 0 0 n
  have hi:=congrFun hh i
  dsimp only [actualTransientRow] at hi
  dsimp only [actualTransientRow]
  linarith only [hi]
end GramCov.GlobalActual
