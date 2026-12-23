import Paper.FrozenParameter
import Paper.FullHistoryVariation
import Paper.HistorySeminorm

set_option autoImplicit false
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.FrozenTracking
open Paper002.Moment.BurstWindow

theorem actual_parameter_history_response (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (D Ac Bc : ℝ[X])
    (hA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hB : impulseInputPolynomial p q truth=D*Bc)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (e : Coordinates m (k+1)) (r w : ℕ → ℝ)
    (hgain : perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e) (Fin.natAdd p 0)≠0)
    (n : ℕ) :
    WithLp.toLp 2 (historyVector p q (frozenHistory p q truth
      (perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)) r w (n+1)))=
      frozenResponse (actualHistoryReferenceCoefficient p q m k D Ac Bc S W)
        (actualHistoryNoiseCoefficient p q m k D Ac Bc S W)
        (fun j=>r (j-1)) (fun j=>w (j-1)) (n+1) e := by
  rw [actual_parameter_history_convolution p q m k truth D Ac Bc hA hB S W e r w hgain n]
  simp only [frozenResponse,Nat.add_sub_cancel]

theorem actual_history_variation (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hAtruth : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hBtruth : impulseInputPolynomial p q truth=D*Bc)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) :
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧
      ∀e f : Coordinates m (k+1),‖e‖≤δ→‖f‖≤δ→
      perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e) (Fin.natAdd p 0)≠0→
      perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W f) (Fin.natAdd p 0)≠0→
      ∀r w : ℕ→ℝ,∀Y : ℝ,0≤Y→(∀j,|r j|≤Y)→∀n : ℕ,
      ‖WithLp.toLp 2 (historyVector p q (frozenHistory p q truth
          (perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W f)) r w (n+1)))-
        WithLp.toLp 2 (historyVector p q (frozenHistory p q truth
          (perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)) r w (n+1)))‖≤
        C*(Y*‖f-e‖+(‖(f-e).1‖+‖e.1‖*‖(f-e).2‖)*noiseEnvelope ρ (fun j=>w (j-1)) n) := by
  obtain ⟨δ,C,ρ,hδ,hC,hρ,hρ1,hvar⟩:=actual_frozen_history_response_variation p q m k D Ac Bc
    hAc hA hB hsize hTrueA hTrueB hmin S hS W
  refine ⟨δ,C,ρ,hδ,hC,hρ,hρ1,?_⟩
  intro e f he hf hge hgf r w Y hY hr n
  rw [actual_parameter_history_response p q m k truth D Ac Bc hAtruth hBtruth S W f r w hgf n,
    actual_parameter_history_response p q m k truth D Ac Bc hAtruth hBtruth S W e r w hge n]
  exact hvar e f he hf (fun j=>r (j-1)) (fun j=>w (j-1)) Y hY (fun j=>by simpa only [Nat.add_sub_cancel] using hr j) n

theorem weighted_direction_square {m a : ℕ} (e v : Coordinates m a) :
    (‖v.1‖+‖e.1‖*‖v.2‖)^2≤2*(‖v.1‖^2+‖e.1‖^2*‖v.2‖^2) := by
  nlinarith [sq_nonneg (‖v.1‖-‖e.1‖*‖v.2‖)]

theorem history_variation_energy_step (p q m a : ℕ) (S : Seminorm ℝ (FiniteHistory p q))
    (Cs C Y v : ℝ) (hCs : 0≤Cs) (hC : 0≤C)
    (hS : ∀h : FiniteHistory p q,S h≤Cs*‖WithLp.toLp 2 (historyVector p q h)‖)
    (e f : Coordinates m a) (h g : FiniteHistory p q)
    (hvar : ‖WithLp.toLp 2 (historyVector p q h)-WithLp.toLp 2 (historyVector p q g)‖≤
      C*(Y*‖f-e‖+(‖(f-e).1‖+‖e.1‖*‖(f-e).2‖)*v)) :
    (S (h-g))^2≤4*(Cs*C)^2*(Y^2*‖f-e‖^2+
      (‖(f-e).1‖^2+‖e.1‖^2*‖(f-e).2‖^2)*v^2) := by
  have hh:=history_change_seminorm_square p q S Cs C (Y*‖f-e‖)
    ((‖(f-e).1‖+‖e.1‖*‖(f-e).2‖)*v) hCs hC hS h g hvar
  have hw:=weighted_direction_square e (f-e)
  have hm:=mul_le_mul_of_nonneg_right hw (sq_nonneg v)
  have hc:=sq_nonneg (Cs*C)
  have hy:=sq_nonneg (Y*‖f-e‖)
  nlinarith [mul_le_mul_of_nonneg_left hm hc,mul_nonneg hc hy]

end GramCov.FrozenTracking
