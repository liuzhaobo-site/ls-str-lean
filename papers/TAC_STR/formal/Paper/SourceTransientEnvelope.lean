import Paper.SourceActualTransient
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.RecordMeasure
open Paper002.Moment.BurstWindow
open scoped BigOperators
namespace GramCov.InitialTransient

noncomputable def actualTransientRows (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (cP : Fin m→ℕ→ℝ) (s_init : Paper002.ClosedState p q) (r w : ℕ→ℝ) (ξ : ℕ→Paper002.Vec m) : Prop:=
  ∀n : ℕ,∀i : Fin m,
    ((sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*ᵥPaper002.closedTrajectory p q truth s_init r w n) (Fin.castAdd (k+1) i)=
    linearNoiseRun (sourceNoiseMatrix m Bc W) (sourceNoiseImpulse m Bc W) (fun j (_ : Unit)=>w j) n () i+
      preservedResponse (-(k:ℤ)) (polynomialFilter Bc (actualInputSignal p q truth s_init r w)-
        polynomialFilter Ac (actualOutputSignal p q truth s_init r w)) (cP i) (n:ℤ)+ξ n i

-- The same true row decomposition fixes the transient uniquely.
theorem actual_transient_rows_identity (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (cP : Fin m→ℕ→ℝ) (s_init : Paper002.ClosedState p q) (r w : ℕ→ℝ) (ξ : ℕ→Paper002.Vec m)
    (hrows : actualTransientRows p q m k truth Ac Bc S W cP s_init r w ξ) :
    ∀n : ℕ,actualTransientRow p q m k truth Ac Bc S W cP s_init r w n=ξ n := by
  intro n
  funext i
  have hh:=hrows n i
  dsimp only [actualTransientRow]
  linarith only [hh]

theorem source_actual_transient_family_deterministic (p q a k : ℕ) (truth : Paper002.Vec (p+(q+1))) (D Ac Bc : ℝ[X]) (hp : 1≤p)
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z Bc≠0)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : (a+1)+k+1=p+(q+1))
    (S : (Fin (a+1)→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) (a+1) Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat (a+1)) (hW : IsUnit W) (cP : Fin (a+1)→ℕ→ℝ)
    (hcP : ∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=(sourceWhitenedTransferNumerator p (q+1) (a+1) D S W i:PowerSeries ℝ))
    (s_init : Paper002.ClosedState p q) {Ω : Type*} (r w : ℕ→Ω→ℝ) (ξ : ℕ→Ω→Paper002.Vec (a+1))
    (hrows : ∀ω,actualTransientRows p q (a+1) k truth Ac Bc S W cP s_init (fun j=>r j ω) (fun j=>w j ω) (fun n=>ξ n ω)) :
    ∀n : ℕ,∀ω,ξ n ω=actualTransientRow p q (a+1) k truth Ac Bc S W cP s_init 0 0 n := by
  intro n ω
  have hh:=actual_transient_rows_identity p q (a+1) k truth Ac Bc S W cP s_init
    (fun j=>r j ω) (fun j=>w j ω) (fun n=>ξ n ω) (hrows ω) n
  have hi:=source_actual_transient_row_independent p q a k truth D Ac Bc hp hmodelA hmodelB hmin hAc hA hB hsize S hS W hW cP hcP s_init
    (fun j=>r j ω) (fun j=>w j ω) 0 0 n
  exact hh.symm.trans hi

theorem source_actual_transient_uniform_envelope (p q a k : ℕ) (truth : Paper002.Vec (p+(q+1))) (D Ac Bc : ℝ[X]) (hp : 1≤p)
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z Bc≠0)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : (a+1)+k+1=p+(q+1))
    (S : (Fin (a+1)→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) (a+1) Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat (a+1)) (hW : IsUnit W) (cP : Fin (a+1)→ℕ→ℝ)
    (hcP : ∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=(sourceWhitenedTransferNumerator p (q+1) (a+1) D S W i:PowerSeries ℝ))
    (s_init : Paper002.ClosedState p q) {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r w : ℕ→Ω→ℝ) (ξ : ℕ→Ω→Paper002.Vec (a+1))
    (ρ : ℝ) (Cξ : Ω→ℝ) (hCξ : ∀ω,0≤Cξ ω) (hgeom : ∀n ω,‖WithLp.toLp 2 (ξ n ω)‖≤Cξ ω*ρ^n)
    (hrows : ∀ω,actualTransientRows p q (a+1) k truth Ac Bc S W cP s_init (fun j=>r j ω) (fun j=>w j ω) (fun n=>ξ n ω)) :
    ∃C : ℝ,0≤C ∧
      (∀n : ℕ,‖WithLp.toLp 2 (actualTransientRow p q (a+1) k truth Ac Bc S W cP s_init 0 0 n)‖≤C*ρ^n) ∧
      (∀n : ℕ,∀ω,ξ n ω=actualTransientRow p q (a+1) k truth Ac Bc S W cP s_init 0 0 n) ∧
      ∀{Ω' : Type*} (r' w' : ℕ→Ω'→ℝ) (ξ' : ℕ→Ω'→Paper002.Vec (a+1)),
      (∀ω',actualTransientRows p q (a+1) k truth Ac Bc S W cP s_init (fun j=>r' j ω') (fun j=>w' j ω') (fun n=>ξ' n ω'))→
      ∀n : ℕ,∀ω',ξ' n ω'=actualTransientRow p q (a+1) k truth Ac Bc S W cP s_init 0 0 n ∧
        ‖WithLp.toLp 2 (ξ' n ω')‖≤C*ρ^n := by
  have hdet:=source_actual_transient_family_deterministic p q a k truth D Ac Bc hp hmodelA hmodelB hmin hAc hA hB hsize S hS W hW cP hcP s_init r w ξ hrows
  obtain ⟨ω₀,hω₀⟩:=(ae_of_all μ (fun _=>True.intro)).exists
  have hb (n : ℕ) : ‖WithLp.toLp 2 (actualTransientRow p q (a+1) k truth Ac Bc S W cP s_init 0 0 n)‖≤Cξ ω₀*ρ^n:=by
    rw [←hdet n ω₀]
    exact hgeom n ω₀
  refine ⟨Cξ ω₀,hCξ ω₀,hb,hdet,?_⟩
  intro Ω' r' w' ξ' hrows' n ω'
  have hh:=source_actual_transient_family_deterministic p q a k truth D Ac Bc hp hmodelA hmodelB hmin hAc hA hB hsize S hS W hW cP hcP s_init r' w' ξ' hrows' n ω'
  exact ⟨hh,by rw [hh];exact hb n⟩
end GramCov.InitialTransient
