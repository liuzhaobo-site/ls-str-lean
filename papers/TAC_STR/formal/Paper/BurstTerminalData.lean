import Paper.SourceBurstData
import Paper.EuclideanOperator
import Paper.OuterSource
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.GlobalActual
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy Paper002.Moment.BurstWindow
local instance terminalMatrixMeasurable (m a : ℕ) : MeasurableSpace (Matrix (Fin m) (Fin a) ℝ):=
  inferInstanceAs (MeasurableSpace (Fin m→Fin a→ℝ))
local instance terminalMatrixBorel (m a : ℕ) : BorelSpace (Matrix (Fin m) (Fin a) ℝ):=
  inferInstanceAs (BorelSpace (Fin m→Fin a→ℝ))

-- latex/main.tex:1034-1055. Actual original Entry at a fixed terminal slice, including the complete retained state and the entire prior cross block.
noncomputable def sourceTerminalData {Ω : Type*} (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (Γ : Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ)
    (Ac Bc : ℝ[X]) (Tfilter : Fin m→ℝ[X]) (cP : Fin m→ℕ→ℝ)
    (A : GramCov.RLS.Mat m) (cnoise : Paper002.Vec m)
    (V : Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ)
    (s_init : Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ)
    (ξ : ℕ→Ω→Paper002.Vec m) (Zprior : Matrix (Fin m) (Fin (k+1)) ℝ)
    (L : Ω→ℝ) (Lstar ζ : ℝ) (n j : ℕ) (ω : Ω) : Prop:=
  let N:=n+(p+(q+1))+j
  let run:=Paper002.closedRun p q truth s_init (fun t=>r t ω) (fun t=>w t ω) N
  let M:=Γᵀ*run.1.2*Γ
  let qglobal:=polynomialFilter Bc (actualInputSignal p q truth s_init (fun t=>r t ω) (fun t=>w t ω))-
    polynomialFilter Ac (actualOutputSignal p q truth s_init (fun t=>r t ω) (fun t=>w t ω))
  let z:=fun t=>GramCov.linearNoiseRun A cnoise (fun t (_ : Unit)=>w t ω) t ()
  Lstar≤L ω ∧ L ω≤1+‖GramCov.euclideanOperator M‖ ∧
    (∀x : Paper002.Vec (m+(k+1)),L ω*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M*ᵥx)) ∧
    (Paper002.energy run.1.2 (run.1.1-truth)+
      ‖WithLp.toLp 2 (actualFullExpandedState p q m k (m+(k+1)) truth Ac Bc Tfilter cP A cnoise V
        s_init (fun t=>r t ω) (fun t=>w t ω) N)‖^2+
      1+Real.log (1+(1+‖GramCov.euclideanOperator M‖)/L ω))/L ω≤ζ ∧
    ‖GramCov.euclideanOperator (Zprior+crossPrefix (fun t=>z t+ξ t ω)
      (fun t=>fun i : Fin (k+1)=>qglobal ((t:ℤ)-(i:ℤ))) N)‖≤L ω

-- The quadratic lower test is a closed set, with every real test direction retained.
theorem source_scalar_information_data_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (L : Ω→ℝ) (M : Ω→GramCov.RLS.Mat d) (hL : Measurable L) (hM : Measurable M) :
    MeasurableSet {ω | ∀x : Paper002.Vec d,L ω*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M ω*ᵥx)} := by
  have hc : IsClosed {z : ℝ×GramCov.RLS.Mat d | ∀x : Paper002.Vec d,z.1*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(z.2*ᵥx)}:=by
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro x
    apply isClosed_le <;> fun_prop
  exact hc.measurableSet.preimage (hL.prodMk hM)

-- Entry is known at n+d+j; no event involving the entire future is claimed to be known there.
theorem source_terminal_data_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (Γ : Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ)
    (Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (Tfilter : Fin m→ℝ[X]) (cP : Fin m→ℕ→ℝ)
    (A : GramCov.RLS.Mat m) (cnoise : Paper002.Vec m)
    (V : Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ)
    (s_init : Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ)
    (hr : ∀t,Measurable[F 0] (r t)) (hw : ∀t,Measurable[F (t+1)] (w t))
    (ξ : ℕ→Ω→Paper002.Vec m) (hξ : ∀t,Measurable[F t] (ξ t))
    (Zprior : Matrix (Fin m) (Fin (k+1)) ℝ) (L : Ω→ℝ) (Lstar ζ : ℝ) (n j : ℕ)
    (hL : Measurable[F (n+(p+(q+1)))] L) :
    MeasurableSet[F (n+(p+(q+1))+j)] {ω | sourceTerminalData p q m k truth Γ Ac Bc Tfilter cP A cnoise V
      s_init r w ξ Zprior L Lstar ζ n j ω} := by
  classical
  let N:=n+(p+(q+1))+j
  have hLm : Measurable[F N] L:=hL.mono (F.mono (by dsimp [N];omega)) le_rfl
  have hrun:=source_closed_run_adapted F p q truth (fun _=>s_init) measurable_const r w hr hw N
  let M:=fun ω=>Γᵀ*(Paper002.closedRun p q truth s_init (fun t=>r t ω) (fun t=>w t ω) N).1.2*Γ
  have hM : Measurable[F N] M:=by
    letI : MeasurableSpace Ω:=F N
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    simp only [M,Matrix.mul_apply,Matrix.transpose_apply]
    apply Finset.measurable_fun_sum
    intro a ha
    apply Measurable.mul_const
    apply Finset.measurable_fun_sum
    intro b hb
    exact (((measurable_pi_apply a).comp ((measurable_pi_apply b).comp hrun.fst.snd)).const_mul _)
  have hH : Measurable[F N] (fun ω=>1+‖GramCov.euclideanOperator (M ω)‖):=by
    letI : MeasurableSpace Ω:=F N
    exact (((source_rectangular_operator_continuous (m+(k+1)) (m+(k+1))).measurable.comp hM).norm).const_add 1
  have hV:=GramCov.FirCooling.source_energy_adapted F p q truth (fun _=>s_init) measurable_const r w hr hw N
  have ha:=source_actual_full_state_adapted F p q m k (m+(k+1)) truth (fun _=>s_init) measurable_const r w hr hw
    Ac Bc hAc Tfilter cP A cnoise V N (by dsimp [N];omega)
  have haNorm : Measurable[F N] (fun ω=>‖WithLp.toLp 2 (actualFullExpandedState p q m k (m+(k+1)) truth Ac Bc Tfilter cP A cnoise V
      s_init (fun t=>r t ω) (fun t=>w t ω) N)‖^2):=by
    letI : MeasurableSpace Ω:=F N
    exact (((PiLp.continuous_toLp 2 (fun _ : ExpandedStateIndex p q m k (m+(k+1)) truth Tfilter Bc V=>ℝ)).measurable.comp ha).norm).pow_const 2
  have hZ:=source_original_cross_block_adapted F p q m k truth (fun _=>s_init) measurable_const r w hr hw Ac Bc hAc A cnoise ξ hξ
    (fun _=>Zprior) (fun _ _=>measurable_const) N
  have hZNorm : Measurable[F N] (fun ω=>‖GramCov.euclideanOperator (Zprior+∑t∈Finset.range N,Matrix.vecMulVec
      (GramCov.linearNoiseRun A cnoise (fun t (_ : Unit)=>w t ω) t ()+ξ t ω)
      (fun i : Fin (k+1)=>(polynomialFilter Bc (actualInputSignal p q truth s_init (fun t=>r t ω) (fun t=>w t ω))-
        polynomialFilter Ac (actualOutputSignal p q truth s_init (fun t=>r t ω) (fun t=>w t ω))) ((t:ℤ)-(i:ℤ))))‖):=by
    letI : MeasurableSpace Ω:=F N
    exact (((source_rectangular_operator_continuous m (k+1)).measurable.comp
      (measurable_pi_iff.mpr (fun i=>measurable_pi_iff.mpr (fun j=>hZ i j)))).norm)
  letI : MeasurableSpace Ω:=F N
  exact (measurableSet_le measurable_const hLm).inter ((measurableSet_le hLm hH).inter
    ((source_scalar_information_data_measurable L M hLm hM).inter
    ((measurableSet_le (((((hV.add haNorm).add_const 1).add ((hH.div hLm).const_add 1).log).div hLm)) measurable_const).inter
      (measurableSet_le hZNorm hLm))))

-- A genuine event proving Entry can be enlarged to the finite terminal slice on an initially known good-data event.
theorem source_terminal_probability_on_known_data {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m≤mΩ)
    (G E T : Set Ω) (hG : MeasurableSet[m] G) (hE : MeasurableSet[mΩ] E) (hT : MeasurableSet[mΩ] T)
    (c : ℝ) (hp : (fun _=>c)≤ᵐ[μ]μ[E.indicator (fun _=>(1:ℝ))|m])
    (hsub : E∩G⊆T) :
    ∀ᵐω∂μ,ω∈G→c≤μ[T.indicator (fun _=>(1:ℝ))|m] ω := by
  classical
  have hGm : MeasurableSet[mΩ] G:=hm _ hG
  have heq : (E∩G).indicator (fun _=>(1:ℝ))=G.indicator (E.indicator (fun _=>(1:ℝ))):=by
    funext ω
    by_cases hg : ω∈G <;> by_cases he : ω∈E <;> simp [hg,he]
  have hce:=condExp_indicator (μ:=μ) ((integrable_const (1:ℝ)).indicator hE) hG
  rw [←heq] at hce
  have hpoint : (E∩G).indicator (fun _=>(1:ℝ))≤ᵐ[μ]T.indicator (fun _=>(1:ℝ)):=by
    filter_upwards [] with ω
    by_cases he : ω∈E∩G
    · simp [he,hsub he]
    · simp only [Set.indicator_of_notMem he]
      by_cases ht : ω∈T <;> simp [ht]
  have hmono:=condExp_mono (m:=m) ((integrable_const (1:ℝ)).indicator (hE.inter hGm))
    ((integrable_const (1:ℝ)).indicator hT) hpoint
  filter_upwards [hp,hce,hmono] with ω hp hce hm
  intro hg
  rw [hce,Set.indicator_of_mem hg] at hm
  exact hp.trans hm
-- A nonempty real information space turns a scalar lower bound into the original H=1+operator-norm admissibility condition.
theorem source_information_lower_le_norm (d : ℕ) (hd : 0<d) (M : GramCov.RLS.Mat d) {L : ℝ}
    (hlower : ∀x : Paper002.Vec d,L*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M*ᵥx)) :
    L≤‖GramCov.euclideanOperator M‖ := by
  let i : Fin d:=⟨0,hd⟩
  have hx : ‖WithLp.toLp 2 (Pi.single i (1:ℝ):Paper002.Vec d)‖=1:=GramCov.euclidean_coordinate_vector_norm i
  have hh:=hlower (Pi.single i 1)
  have hdiag : L≤M i i:=by simpa [hx,Matrix.mulVec] using hh
  exact hdiag.trans ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using GramCov.euclidean_matrix_entry_bound M i i))
end GramCov.GlobalActual
