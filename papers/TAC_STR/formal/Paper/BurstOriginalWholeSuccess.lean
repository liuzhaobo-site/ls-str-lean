import Paper.BurstTerminalData
import Paper.SmallestEigenvalueMeasurable
import Paper.StoppedPredictability
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.GlobalActual
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy GramCov.FrozenDerivative GramCov.FrozenTracking
open Paper002.Moment.BurstWindow
local instance wholeMatrixMeasurable (m a : ℕ) : MeasurableSpace (Matrix (Fin m) (Fin a) ℝ):=
  inferInstanceAs (MeasurableSpace (Fin m→Fin a→ℝ))
local instance wholeMatrixBorel (m a : ℕ) : BorelSpace (Matrix (Fin m) (Fin a) ℝ):=
  inferInstanceAs (BorelSpace (Fin m→Fin a→ℝ))

noncomputable def sourceWholeTransitionSlice {Ω : Type*} (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (Tfilter : Fin m→ℝ[X]) (cP : Fin m→ℕ→ℝ) (A : GramCov.RLS.Mat m) (cn : Paper002.Vec m)
    (Vk : Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ)
    (s_init : Paper002.ClosedState p q) (hI : s_init.1.2.PosDef) (r w : ℕ→Ω→ℝ)
    (χ : ℕ→Paper002.Vec m) (Zprior : Matrix (Fin m) (Fin (k+1)) ℝ)
    (δphysical Lstar ζ : ℝ) (n j : ℕ) (ω : Ω) : Prop:=
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let N:=n+(p+(q+1))
  let run:=fun t x=>Paper002.closedRun p q truth s_init (fun l=>r l x) (fun l=>w l x) (N+t)
  let MM:=fun x=>Γᵀ*(run j x).1.2*Γ
  let hMM:=fun x=>actual_rectangular_information_hermitian p q (m+(k+1)) truth Γ s_init hI
    (fun l=>r l x) (fun l=>w l x) (N+j)
  let ell:=fun x=>smallestEigenvalue (show 0<m+(k+1) by omega) (MM x) (hMM x)
  (∀t≤j,‖WithLp.toLp 2 (coordinateVector (canonicalError p q m k truth (run t ω).1.1 Ac Bc S W hbij))‖<
      δphysical/(‖GramCov.euclideanOperator Γ‖+1) ∧
    Paper002.closedGain p q (run t ω)≠0 ∧ ‖WithLp.toLp 2 ((run t ω).1.1-truth)‖≤δphysical) ∧
  sourceTerminalData p q m k truth Γ Ac Bc Tfilter cP A cn Vk s_init r w (fun t _=>χ t) Zprior ell Lstar ζ n j ω

noncomputable def sourceWholeTransitionSuccess {Ω : Type*} (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (Tfilter : Fin m→ℝ[X]) (cP : Fin m→ℕ→ℝ) (A : GramCov.RLS.Mat m) (cn : Paper002.Vec m)
    (Vk : Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ)
    (s_init : Paper002.ClosedState p q) (hI : s_init.1.2.PosDef) (r w : ℕ→Ω→ℝ)
    (χ : ℕ→Paper002.Vec m) (Zprior : Matrix (Fin m) (Fin (k+1)) ℝ)
    (δphysical Lstar ζ γ₁ : ℝ) (n : ℕ) (ω : Ω) : Prop:=
  let κ:=Real.log (Real.exp 1+(n:ℝ))
  let U:=(Paper002.closedInput p q (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) n) (r n ω))^2
  let T:=Nat.ceil ((U/κ^((p+(q+1))-1))*κ^(2*((p+(q+1))-1)))
  sourceWholeTransitionSlice p q m k truth Ac Bc S W hbij Tfilter cP A cn Vk s_init hI r w χ Zprior δphysical Lstar ζ n T ω

theorem source_whole_transition_slice_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (Tfilter : Fin m→ℝ[X]) (cP : Fin m→ℕ→ℝ) (A : GramCov.RLS.Mat m) (cn : Paper002.Vec m)
    (Vk : Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ)
    (s_init : Paper002.ClosedState p q) (hI : s_init.1.2.PosDef) (r w : ℕ→Ω→ℝ)
    (hr : ∀t,Measurable[F 0] (r t)) (hw : ∀t,Measurable[F (t+1)] (w t))
    (χ : ℕ→Paper002.Vec m) (Zprior : Matrix (Fin m) (Fin (k+1)) ℝ)
    (δphysical Lstar ζ : ℝ) (n j : ℕ) :
    MeasurableSet[F (n+(p+(q+1))+j)] {ω | sourceWholeTransitionSlice p q m k truth Ac Bc S W hbij Tfilter cP A cn Vk
      s_init hI r w χ Zprior δphysical Lstar ζ n j ω} := by
  classical
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let N:=n+(p+(q+1))
  let MM:=fun ω=>Γᵀ*(Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) (N+j)).1.2*Γ
  let hMM:=fun ω=>actual_rectangular_information_hermitian p q (m+(k+1)) truth Γ s_init hI
    (fun l=>r l ω) (fun l=>w l ω) (N+j)
  let ell:=fun ω=>smallestEigenvalue (show 0<m+(k+1) by omega) (MM ω) (hMM ω)
  have hrun:=source_closed_run_adapted F p q truth (fun _=>s_init) measurable_const r w hr hw (N+j)
  have hM : Measurable[F (N+j)] MM:=@fixed_congruence_measurable Ω (F (N+j)) _ _ Γ _ hrun.fst.snd
  have hell : Measurable[F (N+j)] ell:=@GramCov.FirCooling.smallest_eigenvalue_measurable Ω (F (N+j)) _ (by omega) MM hM hMM
  have hNeq : n+j+(p+(q+1))=N+j:=by dsimp [N];omega
  have hTerm:=source_terminal_data_adapted F p q m k truth Γ Ac Bc hAc Tfilter cP A cn Vk s_init r w hr hw
    (fun t _=>χ t) (fun _=>measurable_const) Zprior ell Lstar ζ (n+j) 0 (by rw [hNeq];exact hell)
  have hTerm' : MeasurableSet[F (N+j)] {ω | sourceTerminalData p q m k truth Γ Ac Bc Tfilter cP A cn Vk
      s_init r w (fun t _=>χ t) Zprior ell Lstar ζ n j ω}:=by
    simpa only [sourceTerminalData,Nat.add_zero,hNeq] using hTerm
  have hPrefix : MeasurableSet[F (N+j)] {ω | ∀t≤j,
      ‖WithLp.toLp 2 (coordinateVector (canonicalError p q m k truth
        (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) (N+t)).1.1 Ac Bc S W hbij))‖<
        δphysical/(‖GramCov.euclideanOperator Γ‖+1) ∧
      Paper002.closedGain p q (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) (N+t))≠0 ∧
      ‖WithLp.toLp 2 ((Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) (N+t)).1.1-truth)‖≤δphysical}:=by
    simp only [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro t
    apply MeasurableSet.iInter
    intro ht
    have hrt:=(source_closed_run_adapted F p q truth (fun _=>s_init) measurable_const r w hr hw (N+t)).mono
      (F.mono (show N+t≤N+j by omega)) le_rfl
    have hct:=source_coordinate_error_adapted F p q m k truth Ac Bc S W hbij (fun _=>s_init) measurable_const r w hr hw (N+t)
    have hcv:=(@GramCov.LocalEnergy.coordinate_vector_measurable Ω (F (N+t)) _ _ _ hct).mono (F.mono (show N+t≤N+j by omega)) le_rfl
    letI : MeasurableSpace Ω:=F (N+j)
    have hcn:=Paper002.Moment.euclidean_norm_measurable _ hcv
    have hgain:=((measurable_pi_apply (Fin.natAdd p 0)).comp hrt.fst.fst)
    have hphysical:=Paper002.Moment.euclidean_norm_measurable _ (hrt.fst.fst.sub (measurable_const (a:=truth)))
    exact (measurableSet_lt hcn measurable_const).inter
      ((measurableSet_eq_fun hgain measurable_const).compl.inter (measurableSet_le hphysical measurable_const))
  exact hPrefix.inter hTerm'

-- main.tex340-347: the whole interval event at the actual integer clock is ambient measurable.
theorem source_whole_transition_success_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (Tfilter : Fin m→ℝ[X]) (cP : Fin m→ℕ→ℝ) (A : GramCov.RLS.Mat m) (cn : Paper002.Vec m)
    (Vk : Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ)
    (s_init : Paper002.ClosedState p q) (hI : s_init.1.2.PosDef) (r w : ℕ→Ω→ℝ)
    (hr : ∀t,Measurable[F 0] (r t)) (hw : ∀t,Measurable[F (t+1)] (w t))
    (χ : ℕ→Paper002.Vec m) (Zprior : Matrix (Fin m) (Fin (k+1)) ℝ)
    (δphysical Lstar ζ γ₁ : ℝ) (n : ℕ) :
    MeasurableSet[mΩ] {ω | sourceWholeTransitionSuccess p q m k truth Ac Bc S W hbij Tfilter cP A cn Vk
      s_init hI r w χ Zprior δphysical Lstar ζ γ₁ n ω} := by
  classical
  let κ:=Real.log (Real.exp 1+(n:ℝ))
  let U:=fun ω=>(Paper002.closedInput p q (Paper002.closedRun p q truth s_init
    (fun l=>r l ω) (fun l=>w l ω) n) (r n ω))^2
  let T:=fun ω=>Nat.ceil ((U ω/κ^((p+(q+1))-1))*κ^(2*((p+(q+1))-1)))
  have hrun:=source_closed_run_adapted F p q truth (fun _=>s_init) measurable_const r w hr hw n
  have hU : Measurable[F n] U:=(@Paper002.measurable_closed_input Ω (F n) p q _ _ hrun
    ((hr n).mono (F.mono (Nat.zero_le _)) le_rfl)).pow_const 2
  have hTF : Measurable[F n] T:=by
    letI : MeasurableSpace Ω:=F n
    exact ((hU.div_const _).mul_const _).nat_ceil
  have hT : Measurable[mΩ] T:=hTF.mono (F.le n) le_rfl
  have hslice (j : ℕ) : MeasurableSet[mΩ] {ω | sourceWholeTransitionSlice p q m k truth Ac Bc S W hbij
      Tfilter cP A cn Vk s_init hI r w χ Zprior δphysical Lstar ζ n j ω}:=
    (F.le _) _ (source_whole_transition_slice_adapted F p q m k truth Ac Bc hAc S W hbij Tfilter cP A cn Vk
      s_init hI r w hr hw χ Zprior δphysical Lstar ζ n j)
  have heq : {ω | sourceWholeTransitionSuccess p q m k truth Ac Bc S W hbij Tfilter cP A cn Vk
      s_init hI r w χ Zprior δphysical Lstar ζ γ₁ n ω}=
      ⋃j : ℕ,{ω | T ω=j}∩{ω | sourceWholeTransitionSlice p q m k truth Ac Bc S W hbij Tfilter cP A cn Vk
        s_init hI r w χ Zprior δphysical Lstar ζ n j ω}:=by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨T ω,rfl,h⟩
    · rintro ⟨j,hj,h⟩
      simpa only [sourceWholeTransitionSuccess,←hj] using h
  rw [heq]
  exact MeasurableSet.iUnion (fun j=>(hT (measurableSet_singleton j)).inter (hslice j))

-- The whole event uses the real future signals, so global path agreement transfers every assertion.
theorem source_whole_transition_success_path_agrees {Ω Ξ : Type*}
    (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (Tfilter : Fin m→ℝ[X]) (cP : Fin m→ℕ→ℝ) (A : GramCov.RLS.Mat m) (cn : Paper002.Vec m)
    (Vk : Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ)
    (s_init : Paper002.ClosedState p q) (hI : s_init.1.2.PosDef) (r w : ℕ→Ω→ℝ) (rc wc : ℕ→Ξ→ℝ)
    (χ : ℕ→Paper002.Vec m) (Zprior : Matrix (Fin m) (Fin (k+1)) ℝ)
    (δphysical Lstar ζ γ₁ : ℝ) (n : ℕ) (ω : Ω) (z : Ξ)
    (hr : ∀t,rc t z=r t ω) (hw : ∀t,wc t z=w t ω) :
    sourceWholeTransitionSuccess p q m k truth Ac Bc S W hbij Tfilter cP A cn Vk s_init hI rc wc χ Zprior
      δphysical Lstar ζ γ₁ n z ↔
    sourceWholeTransitionSuccess p q m k truth Ac Bc S W hbij Tfilter cP A cn Vk s_init hI r w χ Zprior
      δphysical Lstar ζ γ₁ n ω := by
  simp only [sourceWholeTransitionSuccess,sourceWholeTransitionSlice,sourceTerminalData,hr,hw]
end GramCov.GlobalActual

