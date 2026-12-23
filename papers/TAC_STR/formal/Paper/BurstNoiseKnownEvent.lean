import Paper.BurstKnownCross
import Paper.B2ResidueUnion
import Paper.SourceSelectedConditional
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ProbabilityTheory ENNReal BigOperators Topology
namespace GramCov.RecordMeasure

-- latex/main.tex:1049-1055. This is the actual zero-state noise run, with arbitrary initially known weights.
theorem actual_initial_noise_cross_event {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (v : ℝ) (hv : 0≤v)
    (hw : ∀i,StronglyMeasurable[F (i+1)] (w i)) (hL2 : ∀i,MemLp (w i) 2 μ)
    (hmean : ∀i,μ[w i|F i]=ᵐ[μ]fun _=>0)
    (hvar : ∀i,μ[(fun ω=>w i ω*w i ω)|F i]=ᵐ[μ]fun _=>v)
    (m : ℕ) (A : GramCov.RLS.Mat m) (c : Vec m)
    (hc : ∀i,Summable (fun j=>|((A^j)*ᵥc) i|))
    (N : ℕ) (a : ℕ → Ω → ℝ) (ha : ∀j,Measurable[F 0] (a j))
    (η : ℝ) (hη : 0<η) :
    ∃G : Set Ω,MeasurableSet G ∧ ((fun _=>1-η)≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|F 0]) ∧
      ∀ω∈G,(∑i : Fin m,(∑t∈Finset.range N,GramCov.linearNoiseRun A c w t ω i*a t ω)^2)≤
        ((1+v*∑i : Fin m,(∑'j,|((A^j)*ᵥc) i|)^2)/η)*(1+∑t∈Finset.range N,(a t ω)^2) := by
  obtain ⟨G,hG,hp,hbound⟩:=stable_initial_cross_event μ F w v hv hw hL2 hmean hvar
    (fun i j=>((A^j)*ᵥc) i) hc N (fun j=>a j.val) (fun j=>ha j.val) η hη
  refine ⟨G,hG,hp,?_⟩
  intro ω hω
  have hh:=hbound ω hω
  have he (j : Fin N) (r : Fin m) :
      (∑i : Fin N,GramCov.causalKernel (fun n=>((A^n)*ᵥc) r) i j*w i.val ω)=GramCov.linearNoiseRun A c w j.val ω r:=by
    exact congrFun (GramCov.finite_noise_state_is_actual_run A c w N j ω) r
  simp_rw [he] at hh
  have hfin (i : Fin m) : (∑t : Fin N,GramCov.linearNoiseRun A c w t.val ω i*a t.val ω)=
      ∑t∈Finset.range N,GramCov.linearNoiseRun A c w t ω i*a t ω:=
    Fin.sum_univ_eq_sum_range (fun t : ℕ=>GramCov.linearNoiseRun A c w t ω i*a t ω) N
  simp_rw [hfin] at hh
  unfold initialWeightEnergy at hh
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ=>(a t ω)^2) N] at hh
  exact hh

-- The whole matrix cross term uses one common event for all original k+1 weak coordinates.
theorem actual_initial_noise_matrix_cross_event {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (v : ℝ) (hv : 0≤v)
    (hw : ∀i,StronglyMeasurable[F (i+1)] (w i)) (hL2 : ∀i,MemLp (w i) 2 μ)
    (hmean : ∀i,μ[w i|F i]=ᵐ[μ]fun _=>0)
    (hvar : ∀i,μ[(fun ω=>w i ω*w i ω)|F i]=ᵐ[μ]fun _=>v)
    (m k : ℕ) (A : GramCov.RLS.Mat m) (c : Vec m)
    (hc : ∀i,Summable (fun j=>|((A^j)*ᵥc) i|))
    (N : ℕ) (a : ℕ → Ω → Vec (k+1)) (ha : ∀t,Measurable[F 0] (a t))
    (η : ℝ) (hη : 0<η) :
    ∃G : Set Ω,MeasurableSet G ∧ ((fun _=>1-η)≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|F 0]) ∧
      ∀ω∈G,(∑j : Fin (k+1),∑i : Fin m,(∑t∈Finset.range N,GramCov.linearNoiseRun A c w t ω i*a t ω j)^2)≤
        (((k+1:ℕ)*(1+v*∑i : Fin m,(∑'j,|((A^j)*ᵥc) i|)^2))/η)*
          ((k+1:ℕ)+∑t∈Finset.range N,‖WithLp.toLp 2 (a t ω)‖^2) := by
  classical
  have hk : (0:ℝ)<(k+1:ℕ):=by positivity
  choose G hG hp hbound using fun j : Fin (k+1)=>actual_initial_noise_cross_event μ F w v hv hw hL2 hmean hvar m A c hc N
    (fun t ω=>a t ω j) (fun t=>(measurable_pi_apply j).comp (ha t)) (η/(k+1:ℕ)) (by positivity)
  let E : Set Ω:={ω|∀j,ω∈G j}
  have hE : MeasurableSet E:=by
    simpa only [E,Set.setOf_forall,Set.setOf_mem_eq] using MeasurableSet.iInter (fun j=>hG j)
  have hP:=GramCov.SourceWeak.conditional_finite_residue_intersection μ (F 0) (F.le 0)
    (k+1) (by omega) η G hG hp
  refine ⟨E,hE,hP,?_⟩
  intro ω hω
  have hs:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hbound j ω (hω j))
  have he : (1+v*∑i : Fin m,(∑'j,|((A^j)*ᵥc) i|)^2)/(η/(k+1:ℕ))=
      ((k+1:ℕ)*(1+v*∑i : Fin m,(∑'j,|((A^j)*ᵥc) i|)^2))/η:=by field_simp
  rw [he] at hs
  rw [←Finset.mul_sum] at hs
  have hsum : (∑j : Fin (k+1),(1+∑t∈Finset.range N,(a t ω j)^2))=
      (k+1:ℕ)+∑t∈Finset.range N,‖WithLp.toLp 2 (a t ω)‖^2:=by
    rw [Finset.sum_add_distrib,Finset.sum_comm]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      EuclideanSpace.norm_sq_eq,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
  rwa [hsum] at hs

-- An F_0-measurable ceil horizon selects the same conditional event, with no bounded-time or initial-moment assumption.
theorem actual_initial_noise_random_matrix_cross_event {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (v : ℝ) (hv : 0≤v)
    (hw : ∀i,StronglyMeasurable[F (i+1)] (w i)) (hL2 : ∀i,MemLp (w i) 2 μ)
    (hmean : ∀i,μ[w i|F i]=ᵐ[μ]fun _=>0)
    (hvar : ∀i,μ[(fun ω=>w i ω*w i ω)|F i]=ᵐ[μ]fun _=>v)
    (m k : ℕ) (A : GramCov.RLS.Mat m) (c : Vec m)
    (hc : ∀i,Summable (fun j=>|((A^j)*ᵥc) i|))
    (a : ℕ → Ω → Vec (k+1)) (ha : ∀t,Measurable[F 0] (a t))
    (T : Ω → ℕ) (hT : Measurable[F 0] T) (η : ℝ) (hη : 0<η) :
    ∃G : Set Ω,MeasurableSet G ∧ ((fun _=>1-η)≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|F 0]) ∧
      ∀ω∈G,(∑j : Fin (k+1),∑i : Fin m,(∑t∈Finset.range (T ω),GramCov.linearNoiseRun A c w t ω i*a t ω j)^2)≤
        (((k+1:ℕ)*(1+v*∑i : Fin m,(∑'j,|((A^j)*ᵥc) i|)^2))/η)*
          ((k+1:ℕ)+∑t∈Finset.range (T ω),‖WithLp.toLp 2 (a t ω)‖^2) := by
  classical
  choose E hE hp hbound using fun N : ℕ=>actual_initial_noise_matrix_cross_event μ F w v hv hw hL2 hmean hvar m k A c hc N a ha η hη
  have hs:=GramCov.GlobalActual.conditional_selected_event_identity (F 0) μ (F.le 0) E hE T hT
  refine ⟨{ω|ω∈E (T ω)},hs.1,?_,fun ω hω=>hbound (T ω) ω hω⟩
  filter_upwards [hs.2,ae_all_iff.mpr hp] with ω hs hp
  rw [hs]
  exact hp (T ω)

end GramCov.RecordMeasure
