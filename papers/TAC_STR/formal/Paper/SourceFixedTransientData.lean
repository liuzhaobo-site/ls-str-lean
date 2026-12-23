import Paper.SourceTransientEnvelope
import Paper.TransientKernelUnique
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.RecordMeasure
open Paper002.Moment.BurstWindow
open scoped BigOperators
namespace GramCov.InitialTransient

-- main.tex:101,230,234. Fixed initial histories supply one actual transient and one deterministic envelope before every noise/reference process.
theorem source_actual_transient_fixed_data (p q a k : ℕ) (truth : Paper002.Vec (p+(q+1))) (D Ac Bc : ℝ[X]) (hp : 1≤p)
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z (D*Bc)≠0)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : (a+1)+k+1=p+(q+1))
    (S : (Fin (a+1)→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) (a+1) Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat (a+1)) (hW : IsUnit W) (cP : Fin (a+1)→ℕ→ℝ)
    (hcP : ∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=(sourceWhitenedTransferNumerator p (q+1) (a+1) D S W i:PowerSeries ℝ))
    (s_init : Paper002.ClosedState p q) :
    ∃ρ C : ℝ,0<ρ ∧ ρ<1 ∧ 0≤C ∧
      (∀n : ℕ,‖WithLp.toLp 2 (actualTransientRow p q (a+1) k truth Ac Bc S W cP s_init 0 0 n)‖≤C*ρ^n) ∧
      ∀{Ω : Type*} (r w : ℕ→Ω→ℝ) (ξ : ℕ→Ω→Paper002.Vec (a+1)),
      (∀ω,actualTransientRows p q (a+1) k truth Ac Bc S W cP s_init (fun j=>r j ω) (fun j=>w j ω) (fun n=>ξ n ω))→
      ∀n : ℕ,∀ω,ξ n ω=actualTransientRow p q (a+1) k truth Ac Bc S W cP s_init 0 0 n ∧
        ‖WithLp.toLp 2 (ξ n ω)‖≤C*ρ^n := by
  have hBc:=(factored_minimum_phase (D*Bc) D Bc rfl hmin).2
  obtain ⟨ρ,hρ,hρ1,hdec⟩:=source_actual_strong_decomposition p (q+1) a k D Ac Bc (D*Bc) hp rfl hmin hAc hA hB hsize S hS W hW cP hcP
  let Y:=actualOutputSignal p q truth s_init 0 0
  let U:=actualInputSignal p q truth s_init 0 0
  let ws:=actualNoiseSignal (0:ℕ→ℝ)
  have hplant (n : ℕ) : polynomialFilter (1+D*Ac) Y (n:ℤ)=polynomialFilter (D*Bc) U (n:ℤ)+ws (n:ℤ):=by
    simpa only [hmodelA,hmodelB] using actual_signal_plant_equation p q truth s_init 0 0 n
  obtain ⟨ξ,C,hC,hrow,hgeom⟩:=hdec Y U ws hplant
  have hrows : actualTransientRows p q (a+1) k truth Ac Bc S W cP s_init 0 0 ξ:=by
    intro n i
    have hr:=source_actual_regressor_coordinate_reindex p q (a+1) k truth Ac Bc S W s_init 0 0 n
    dsimp only at hr hrow
    simp only [hr,finSumFinEquiv_symm_apply_castAdd,sourceNoiseMatrix,sourceNoiseImpulse]
    exact hrow n i
  have hi:=actual_transient_rows_identity p q (a+1) k truth Ac Bc S W cP s_init 0 0 ξ hrows
  have hb (n : ℕ) : ‖WithLp.toLp 2 (actualTransientRow p q (a+1) k truth Ac Bc S W cP s_init 0 0 n)‖≤C*ρ^n:=by
    rw [hi n]
    exact hgeom n
  refine ⟨ρ,C,hρ,hρ1,hC,hb,?_⟩
  intro Ω r w ξ' hrows' n ω
  have hh:=source_actual_transient_family_deterministic p q a k truth D Ac Bc hp hmodelA hmodelB hBc hAc hA hB hsize S hS W hW cP hcP s_init r w ξ' hrows' n ω
  exact ⟨hh,by rw [hh];exact hb n⟩
end GramCov.InitialTransient
