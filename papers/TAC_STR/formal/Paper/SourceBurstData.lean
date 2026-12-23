import Paper.SourceExpandedAdapted
import Paper.SourceCoolingEnergy
import Paper.SourceComparisonEvent
import Paper.BurstCrossEnergy
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace GramCov.GlobalActual
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy Paper002.Moment.BurstWindow GramCov.FrozenTracking
open scoped BigOperators Topology

local instance rectangularMatrixMeasurable (m a : ℕ) : MeasurableSpace (Matrix (Fin m) (Fin a) ℝ):=
  inferInstanceAs (MeasurableSpace (Fin m→Fin a→ℝ))
local instance rectangularMatrixBorel (m a : ℕ) : BorelSpace (Matrix (Fin m) (Fin a) ℝ):=
  inferInstanceAs (BorelSpace (Fin m→Fin a→ℝ))

-- Source main.tex298–317,325–329,995–1003: all actual endpoint data, in the original coordinates and with the original record.
noncomputable def sourceBurstData {Ω : Type*} (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (P : Matrix (Fin (m+(k+1))) (Fin (m+(k+1))) ℝ)
    (Γphysical : Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ)
    (Ac Bc : ℝ[X]) (Tfilter : Fin m→ℝ[X]) (cP : Fin m→ℕ→ℝ)
    (A : GramCov.RLS.Mat m) (cnoise : GramCov.RLS.Vec m)
    (s_init : Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ)
    (ξ : ℕ→Ω→Paper002.Vec m) (Cξ : Ω→ℝ) (ρ γ : ℝ)
    (Zprior : Matrix (Fin m) (Fin (k+1)) ℝ) (clower Cupper ε : ℝ) (n : ℕ) (ω : Ω) : Prop:=
  let N:=n+(p+(q+1))
  let run:=Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) N
  let κ:=Real.log (Real.exp 1+(n:ℝ))
  let U:=Paper002.closedInput p q (Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) n) (r n ω)
  let J:=U^2/κ^((p+(q+1))-1)
  let Λ:=κ^(2*((p+(q+1))-1))
  let M:=Γphysicalᵀ*run.1.2*Γphysical
  let VK:=Γphysical*(1-P)
  let qglobal:=polynomialFilter Bc (actualInputSignal p q truth s_init (fun j=>r j ω) (fun j=>w j ω))-
    polynomialFilter Ac (actualOutputSignal p q truth s_init (fun j=>r j ω) (fun j=>w j ω))
  let z:=fun t=>GramCov.linearNoiseRun A cnoise (fun j (_ : Unit)=>w j ω) t ()
  (∀v : Paper002.Vec (m+(k+1)),clower*(min (n:ℝ) J*‖WithLp.toLp 2 v‖^2+J*‖WithLp.toLp 2 (P*ᵥv)‖^2)≤v⬝ᵥ(M*ᵥv)) ∧
  Paper002.energy run.1.2 (run.1.1-truth)≤Cupper*κ ∧
  Matrix.trace M≤Cupper*((n:ℝ)+J*Λ) ∧
  ‖WithLp.toLp 2 (actualFullExpandedState p q m k (m+(k+1)) truth Ac Bc Tfilter cP A cnoise VK
    s_init (fun j=>r j ω) (fun j=>w j ω) N)‖^2≤Cupper*J*Λ ∧
  ‖WithLp.toLp 2 (actualFullKernelState p q (m+(k+1)) truth VK s_init (fun j=>r j ω) (fun j=>w j ω) N)‖^2≤ε*min (n:ℝ) J ∧
  ‖WithLp.toLp 2 (z N)‖^2+(Cξ ω)^2*ρ^(2*N)≤Cupper*(n:ℝ)^γ ∧
  ‖GramCov.euclideanOperator (Zprior+crossPrefix (fun t=>z t+ξ t ω)
    (fun t=>fun i : Fin (k+1)=>qglobal ((t:ℤ)-(i:ℤ))) N)‖^2≤ε*J^2

-- The lower-information condition is closed, even though its test directions are uncountable.
theorem source_anisotropic_data_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : GramCov.RLS.Mat d) (J : Ω→ℝ) (M : Ω→GramCov.RLS.Mat d)
    (hJ : Measurable J) (hM : Measurable M) (n : ℕ) (clower : ℝ) :
    MeasurableSet {ω | ∀v : Paper002.Vec d,
      clower*(min (n:ℝ) (J ω)*‖WithLp.toLp 2 v‖^2+J ω*‖WithLp.toLp 2 (P*ᵥv)‖^2)≤v⬝ᵥ(M ω*ᵥv)} := by
  have hc : IsClosed {z : ℝ×GramCov.RLS.Mat d | ∀v : Paper002.Vec d,
      clower*(min (n:ℝ) z.1*‖WithLp.toLp 2 v‖^2+z.1*‖WithLp.toLp 2 (P*ᵥv)‖^2)≤v⬝ᵥ(z.2*ᵥv)}:=by
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro v
    apply isClosed_le <;> fun_prop
  exact hc.measurableSet.preimage (hJ.prodMk hM)

theorem source_rectangular_operator_continuous (m a : ℕ) :
    Continuous (fun M : Matrix (Fin m) (Fin a) ℝ=>GramCov.euclideanOperator M) := by
  let f : Matrix (Fin m) (Fin a) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    { toFun:=GramCov.euclideanOperator
      map_add':=GramCov.euclidean_operator_add
      map_smul':=GramCov.euclidean_operator_smul }
  exact f.continuous_of_finiteDimensional

-- Actual data tests are F_(n+d) known; no future stratum or desired probability is assumed known there.
theorem source_burst_data_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (P : Matrix (Fin (m+(k+1))) (Fin (m+(k+1))) ℝ)
    (Γphysical : Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ)
    (Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (Tfilter : Fin m→ℝ[X]) (cP : Fin m→ℕ→ℝ)
    (A : GramCov.RLS.Mat m) (cnoise : GramCov.RLS.Vec m)
    (s_init : Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ)
    (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
    (ξ : ℕ→Ω→Paper002.Vec m) (hξ : ∀j,Measurable[F j] (ξ j))
    (Cξ : Ω→ℝ) (hCξ : Measurable[F 0] Cξ) (ρ γ : ℝ)
    (Zprior : Matrix (Fin m) (Fin (k+1)) ℝ) (clower Cupper ε : ℝ) (n : ℕ) :
    MeasurableSet[F (n+(p+(q+1)))] {ω | sourceBurstData p q m k truth P Γphysical Ac Bc Tfilter cP A cnoise
      s_init r w ξ Cξ ρ γ Zprior clower Cupper ε n ω} := by
  classical
  let N:=n+(p+(q+1))
  let J:=fun ω=>(Paper002.closedInput p q (Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) n)
    (r n ω))^2/(Real.log (Real.exp 1+(n:ℝ)))^((p+(q+1))-1)
  let Λ:=(Real.log (Real.exp 1+(n:ℝ)))^(2*((p+(q+1))-1))
  have hrun:=source_closed_run_adapted F p q truth (fun _=>s_init) measurable_const r w hr hw N
  have hrunn:=source_closed_run_adapted F p q truth (fun _=>s_init) measurable_const r w hr hw n
  have hJ : Measurable[F N] J:=by
    exact (((@Paper002.measurable_closed_input Ω (F n) p q _ _ hrunn
      ((hr n).mono (F.mono (Nat.zero_le n)) le_rfl)).pow_const 2).div_const _).mono (F.mono (by dsimp [N];omega)) le_rfl
  let M:=fun ω=>Γphysicalᵀ*(Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) N).1.2*Γphysical
  have hM : Measurable[F N] M:=by
    apply @measurable_pi_lambda _ _ _ (F N)
    intro i
    apply @measurable_pi_lambda _ _ _ (F N)
    intro j
    simp only [M,Matrix.mul_apply,Matrix.transpose_apply]
    apply Finset.measurable_fun_sum
    intro l hl
    apply Measurable.mul_const
    apply Finset.measurable_fun_sum
    intro a ha
    exact (((measurable_pi_apply l).comp ((measurable_pi_apply a).comp hrun.fst.snd)).const_mul _)
  have hlow:=@source_anisotropic_data_measurable Ω (F N) _ P J M hJ hM n clower
  have hV:=GramCov.FirCooling.source_energy_adapted F p q truth (fun _=>s_init) measurable_const r w hr hw N
  have htrace : Measurable[F N] (fun ω=>Matrix.trace (M ω)):=by
    simp only [Matrix.trace]
    exact Finset.measurable_fun_sum _ (fun i _=>(measurable_pi_apply i).comp ((measurable_pi_apply i).comp hM))
  have ha:=source_actual_full_state_adapted F p q m k (m+(k+1)) truth (fun _=>s_init) measurable_const r w hr hw
    Ac Bc hAc Tfilter cP A cnoise (Γphysical*(1-P)) N (by dsimp [N];omega)
  have haNorm : Measurable[F N] (fun ω=>‖WithLp.toLp 2 (actualFullExpandedState p q m k (m+(k+1)) truth Ac Bc Tfilter cP
      A cnoise (Γphysical*(1-P)) s_init (fun j=>r j ω) (fun j=>w j ω) N)‖^2):=by
    letI : MeasurableSpace Ω:=F N
    exact (((PiLp.continuous_toLp 2 (fun _ : ExpandedStateIndex p q m k (m+(k+1)) truth Tfilter Bc (Γphysical*(1-P))=>ℝ)).measurable.comp ha).norm).pow_const 2
  have hk:=source_actual_kernel_state_adapted F p q (m+(k+1)) truth (fun _=>s_init) measurable_const r w hr hw
    (Γphysical*(1-P)) N (by dsimp [N];omega)
  have hfull : (fun ω=>actualFullKernelState p q (m+(k+1)) truth (Γphysical*(1-P)) s_init
      (fun j=>r j ω) (fun j=>w j ω) N)=(fun ω=>actualKernelBoundaryState p q (m+(k+1)) truth
        (Γphysical*(1-P)) s_init (fun j=>r j ω) (fun j=>w j ω) N):=by
    funext ω
    exact actual_full_kernel_state_late p q (m+(k+1)) truth (Γphysical*(1-P)) s_init (fun j=>r j ω) (fun j=>w j ω) N (by dsimp [N];omega)
  have hkNorm : Measurable[F N] (fun ω=>‖WithLp.toLp 2 (actualFullKernelState p q (m+(k+1)) truth (Γphysical*(1-P)) s_init
      (fun j=>r j ω) (fun j=>w j ω) N)‖^2):=by
    simp_rw [actual_full_kernel_state_late p q (m+(k+1)) truth (Γphysical*(1-P)) s_init _ _ N (by dsimp [N];omega)]
    letI : MeasurableSpace Ω:=F N
    exact (((PiLp.continuous_toLp 2 (fun _ : KernelBoundaryIndex p q (m+(k+1)) truth (Γphysical*(1-P))=>ℝ)).measurable.comp hk).norm).pow_const 2
  have hz:=source_original_noise_state_adapted F m A cnoise w hw N
  have hzNorm : Measurable[F N] (fun ω=>‖WithLp.toLp 2 (GramCov.linearNoiseRun A cnoise (fun j (_ : Unit)=>w j ω) N ())‖^2+(Cξ ω)^2*ρ^(2*N)):=by
    letI : MeasurableSpace Ω:=F N
    exact ((euclidean_norm_measurable _ hz).pow_const 2).add
      (((hCξ.mono (F.mono (Nat.zero_le N)) le_rfl).pow_const 2).mul_const (ρ^(2*N)))
  have hZ:=source_original_cross_block_adapted F p q m k truth (fun _=>s_init) measurable_const r w hr hw Ac Bc hAc A cnoise ξ hξ
    (fun _=>Zprior) (fun _ _=>measurable_const) N
  have hZNorm : Measurable[F N] (fun ω=>‖GramCov.euclideanOperator (Zprior+∑t∈Finset.range N,Matrix.vecMulVec
      (GramCov.linearNoiseRun A cnoise (fun j (_ : Unit)=>w j ω) t ()+ξ t ω)
      (fun i : Fin (k+1)=>(polynomialFilter Bc (actualInputSignal p q truth s_init (fun j=>r j ω) (fun j=>w j ω))-
        polynomialFilter Ac (actualOutputSignal p q truth s_init (fun j=>r j ω) (fun j=>w j ω))) ((t:ℤ)-(i:ℤ))))‖^2):=by
    letI : MeasurableSpace Ω:=F N
    exact (((source_rectangular_operator_continuous m (k+1)).measurable.comp
      (measurable_pi_iff.mpr (fun i=>measurable_pi_iff.mpr (fun j=>hZ i j)))).norm).pow_const 2
  exact hlow.inter ((measurableSet_le hV measurable_const).inter
    ((measurableSet_le htrace (((hJ.mul_const Λ).const_add (n:ℝ)).const_mul Cupper)).inter
    ((measurableSet_le haNorm ((hJ.const_mul Cupper).mul_const Λ)).inter
    ((measurableSet_le hkNorm ((measurable_const.min hJ).const_mul ε)).inter
    ((measurableSet_le hzNorm measurable_const).inter (measurableSet_le hZNorm ((hJ.pow_const 2).const_mul ε)))))))

-- Weakening only the localized constants preserves the same proposition and the same cross tolerance.
theorem source_burst_data_monotone {Ω : Type*} (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (P : Matrix (Fin (m+(k+1))) (Fin (m+(k+1))) ℝ)
    (Γphysical : Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ)
    (Ac Bc : ℝ[X]) (Tfilter : Fin m→ℝ[X]) (cP : Fin m→ℕ→ℝ)
    (A : GramCov.RLS.Mat m) (cnoise : GramCov.RLS.Vec m)
    (s_init : Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ)
    (ξ : ℕ→Ω→Paper002.Vec m) (Cξ : Ω→ℝ) (ρ γ : ℝ)
    (Zprior : Matrix (Fin m) (Fin (k+1)) ℝ) (n : ℕ) (ω : Ω)
    (clower Cupper dlower Dupper ε : ℝ) (hlower : dlower≤clower) (hupper : Cupper≤Dupper)
    (hdata : sourceBurstData p q m k truth P Γphysical Ac Bc Tfilter cP A cnoise s_init r w ξ Cξ ρ γ Zprior clower Cupper ε n ω) :
    sourceBurstData p q m k truth P Γphysical Ac Bc Tfilter cP A cnoise s_init r w ξ Cξ ρ γ Zprior dlower Dupper ε n ω := by
  have hκ : 0≤Real.log (Real.exp 1+(n:ℝ)):=by
    apply Real.log_nonneg
    have he : (1:ℝ)≤Real.exp 1:=(Real.one_le_exp_iff).mpr (by norm_num)
    exact he.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
  unfold sourceBurstData at hdata ⊢
  dsimp only at hdata ⊢
  rcases hdata with ⟨hl,hV,htrace,ha,hk,hz,hZ⟩
  refine ⟨?_,hV.trans (mul_le_mul_of_nonneg_right hupper hκ),?_,?_,hk,?_,hZ⟩
  · intro v
    apply (mul_le_mul_of_nonneg_right hlower ?_).trans (hl v)
    apply add_nonneg
    · exact mul_nonneg (le_min (Nat.cast_nonneg n) (by positivity)) (sq_nonneg _)
    · exact mul_nonneg (by positivity) (sq_nonneg _)
  · exact htrace.trans (mul_le_mul_of_nonneg_right hupper (by positivity))
  · exact ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hupper (by positivity)) (by positivity))
  · exact hz.trans (mul_le_mul_of_nonneg_right hupper (Real.rpow_nonneg (Nat.cast_nonneg n) γ))

end GramCov.GlobalActual
