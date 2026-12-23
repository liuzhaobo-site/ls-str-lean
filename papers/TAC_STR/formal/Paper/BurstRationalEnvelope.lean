import Paper.BurstFiniteEnvelopes
import Paper.BurstRecordExtraState
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.SourceWeak Paper002.Moment.BurstWindow

-- latex/main.tex:325-329,1034-1055. The same actually retained rational kernels automatically have compatible geometric bounds.
theorem actual_rational_family_geometric {m : ℕ} (P : Fin m → ℝ[X]) (B : ℝ[X])
    (hmin : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0)
    (c : Fin m → ℕ → ℝ) (hc : ∀i,(B:PowerSeries ℝ)*PowerSeries.mk (c i)=(P i:PowerSeries ℝ)) :
    ∃a K : ℝ,0<a ∧ a<1 ∧ 0<K ∧ ∀i j,|c i j|≤K*a^j := by
  classical
  choose cg hs hg hseries using fun i : Fin m=>minimum_phase_rational_real_kernel (P i) B hmin
  choose ai Ki hai hai1 hKi hgeom using hg
  have hcg : ∀i,(B:PowerSeries ℝ)*PowerSeries.mk (cg i)=(P i:PowerSeries ℝ):=by
    intro i
    exact rational_kernel_formal_series (P i) B (cg i) (hs i) hmin (hseries i)
  have hB : B≠0:=by
    intro hz
    have hh:=hmin 0 (by simp)
    exact hh (by simp only [hz,map_zero])
  have he:=fixed_record_kernel_unique P B hB c cg hc hcg
  obtain ⟨K,a,hK,ha,ha1,huniform⟩:=finite_geometric_envelope_constants Ki ai hKi hai hai1
  refine ⟨a,K,ha,ha1,hK,?_⟩
  intro i j
  rw [he]
  exact (hgeom i j).trans (mul_le_mul (huniform i).1
    (pow_le_pow_left₀ (hai i).le (huniform i).2 j) (pow_nonneg (hai i).le j) hK.le)

end GramCov.RecordMeasure
