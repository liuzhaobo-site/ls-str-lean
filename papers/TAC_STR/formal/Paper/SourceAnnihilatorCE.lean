import Paper.SourceAnnihilatorCoordinates
import LegacyPaper002.BurstKernelTransfer
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators
namespace GramCov.LocalEnergy
open Paper002.Moment.BurstWindow

theorem coordinate_vector_euclidean_bound (m a : ℕ) (e : Coordinates m a) :
    ‖WithLp.toLp 2 (coordinateVector e)‖≤2*‖e‖ := by
  have h1 : ‖e.1‖≤‖e‖:=norm_fst_le e
  have h2 : ‖e.2‖≤‖e‖:=norm_snd_le e
  have hs:=coordinate_vector_square e
  rw [coordinate_square_euclidean] at hs
  nlinarith only [hs,norm_nonneg e,norm_nonneg e.1,norm_nonneg e.2,
    norm_nonneg (WithLp.toLp 2 (coordinateVector e)),sq_nonneg ‖e‖,
    pow_le_pow_left₀ (norm_nonneg e.1) h1 2,pow_le_pow_left₀ (norm_nonneg e.2) h2 2]

theorem source_actual_annihilator_ce (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (n : ℕ)
    (hg : Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w n)≠0) :
    let e:=canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w n).1.1 Ac Bc S W hbij
    let T:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
    polynomialFilter (D*Bc+Polynomial.ofFn (q+1) (T (coordinateVector e)).2) (actualInputSignal p q truth s₀ r w) (n:ℤ)-
      polynomialFilter (1+D*Ac+outputIncrement p (T (coordinateVector e)).1-1) (actualOutputSignal p q truth s₀ r w) (n:ℤ)=r n := by
  dsimp only
  let θ:=(Paper002.closedRun p q truth s₀ r w n).1.1
  let e:=canonicalError p q m k truth θ Ac Bc S W hbij
  have he:=canonical_error_reconstruction p q m k truth θ Ac Bc S W hbij
  have ha:=perturbed_output_polynomial p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)
  have hb:=perturbed_input_polynomial p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)
  rw [he,hmodelA] at ha
  rw [he,hmodelB] at hb
  rw [source_annihilator_parameter_vector,←hb,←ha]
  have hc:=Paper002.closed_ce p q (Paper002.closedRun p q truth s₀ r w n) (r n) hg
  have hp:=actual_projection_filter_pairing p q truth θ s₀ r w n
  have hpoly : 1-impulseOutputPolynomial p q θ-1= -impulseOutputPolynomial p q θ:=by ring
  rw [hpoly,map_neg]
  simp only [Pi.add_apply] at hp
  change polynomialFilter (impulseInputPolynomial p q θ) (actualInputSignal p q truth s₀ r w) (n:ℤ)-
    -polynomialFilter (impulseOutputPolynomial p q θ) (actualOutputSignal p q truth s₀ r w) (n:ℤ)=r n
  change Paper002.closedTrajectory p q truth s₀ r w n ⬝ᵥθ=r n at hc
  linarith

end GramCov.LocalEnergy
