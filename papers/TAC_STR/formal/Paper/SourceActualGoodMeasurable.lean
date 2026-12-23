import Paper.SourceFirstExit
import Paper.SourceB3Conditional
set_option autoImplicit false
set_option maxHeartbeats 16000000
open Matrix MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators MatrixOrder
namespace GramCov.Nonexit
open GramCov.RLS GramCov.LocalEnergy GramCov.FrozenTracking Paper002.Moment

/-- Actual first failure of the Euclidean parameter ball or original information lower comparison; every event is tested at its own original filtration time. -/
theorem source_actual_local_good_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (Smap : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : Mat m) (hbij : Function.Bijective (GramCov.FrozenDerivative.actualParameterMap p (q+1) m k Ac Bc Smap W))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
    (H : Ω→ℝ) (hH : Measurable[F 0] H) (δ c0 : ℝ) (N : ℕ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc Smap W
    let run:=fun n ω=>Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
    let e:=fun n ω=>GramCov.FrozenTracking.coordinateVector (GramCov.FrozenTracking.canonicalError p q m k truth (run n ω).1.1 Ac Bc Smap W hbij)
    let M:=fun n ω=>Γᵀ*(run n ω).1.2*Γ
    let rr:=fun n ω=>Γᵀ*ᵥPaper002.closedPhi p q (GramCov.FrozenTracking.fixedStateRun p q truth truth (fun j=>r j ω) 0 n) (r n ω)
    let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
    let B:=fun n ω=>referenceEnvelope (Γᵀ*(s₀ ω).1.2*Γ) P (fun j=>rr j ω) (H ω) n
    MeasurableSet[F N] {ω|‖WithLp.toLp 2 (e N ω)‖<δ ∧ ∀x : Vec (m+(k+1)),c0*(x ⬝ᵥ(B N ω*ᵥx))≤x ⬝ᵥ(M N ω*ᵥx)} := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc Smap W
  have hsN:Measurable[F N] (fun ω=>Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N):=source_closed_run_adapted F p q truth s₀ hs r w hr hw N
  have he:=@coordinate_vector_measurable Ω (F N) _ _ _ (source_coordinate_error_adapted F p q m k truth Ac Bc Smap W hbij s₀ hs r w hr hw N)
  have hM:=@fixed_congruence_measurable Ω (F N) _ _ Γ _ hsN.fst.snd
  have hA:=@fixed_congruence_measurable Ω (F 0) _ _ Γ _ hs.fst.snd
  have hrr:=fun j=>@source_true_reference_initial_measurable Ω (F 0) p q (m+(k+1)) truth Γ r hr j
  have hB:=(@reference_envelope_measurable Ω (F 0) _ _ (strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ) _ H hA hrr hH N).mono (F.mono (Nat.zero_le N)) le_rfl
  exact (measurableSet_lt (@euclidean_norm_measurable Ω (F N) _ _ he) measurable_const).inter
    (@quadratic_domination_measurable Ω (F N) _ _ _ c0 hB hM)


end GramCov.Nonexit
