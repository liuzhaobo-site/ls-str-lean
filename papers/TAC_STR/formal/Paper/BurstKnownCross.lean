import Paper.StableKernel
import Paper.NoiseRecursion
import Paper.ConditionalInitialBudget
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ProbabilityTheory ENNReal BigOperators Topology
namespace GramCov.RecordMeasure

noncomputable def initialWeightEnergy {Ω : Type*} {N : ℕ} (a : Fin N → Ω → ℝ) (ω : Ω) : ℝ:=
  1+∑j,(a j ω)^2
noncomputable def normalizedInitialWeight {Ω : Type*} {N : ℕ} (a : Fin N → Ω → ℝ) (j : Fin N) (ω : Ω) : ℝ:=
  a j ω/Real.sqrt (initialWeightEnergy a ω)

theorem initial_weight_energy_positive {Ω : Type*} {N : ℕ} (a : Fin N → Ω → ℝ) (ω : Ω) :
    0 < initialWeightEnergy a ω := by unfold initialWeightEnergy;positivity

theorem normalized_initial_weight_bound {Ω : Type*} {N : ℕ} (a : Fin N → Ω → ℝ) (ω : Ω) :
    (∀j,|normalizedInitialWeight a j ω|≤1) ∧ (∑j,(normalizedInitialWeight a j ω)^2)≤1 := by
  have hB:=initial_weight_energy_positive a ω
  have hs : 0<Real.sqrt (initialWeightEnergy a ω):=Real.sqrt_pos.mpr hB
  have hsum : 0≤∑j,(a j ω)^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  constructor
  · intro j
    have hh : (a j ω)^2≤∑i,(a i ω)^2:=Finset.single_le_sum (f:=fun i=>(a i ω)^2) (fun i _=>sq_nonneg _) (Finset.mem_univ j)
    unfold normalizedInitialWeight
    rw [abs_div,abs_of_pos hs]
    apply (div_le_one hs).mpr
    have he:=Real.sq_sqrt hB.le
    have hBdef : initialWeightEnergy a ω=1+∑j,(a j ω)^2:=rfl
    nlinarith only [hh,he,hBdef,hs,abs_nonneg (a j ω),sq_abs (a j ω)]
  · simp only [normalizedInitialWeight,div_pow,Real.sq_sqrt hB.le,←Finset.sum_div]
    apply (div_le_one hB).mpr
    unfold initialWeightEnergy
    linarith

theorem normalized_initial_weight_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    (a : Fin N → Ω → ℝ) (ha : ∀j,Measurable (a j)) (j : Fin N) :
    Measurable (normalizedInitialWeight a j) := by
  have hB : Measurable (initialWeightEnergy a):=measurable_const.add
    (Finset.measurable_sum _ (fun i _=>(ha i).pow_const 2))
  exact (ha j).div hB.sqrt

theorem stable_initial_cross_integrable {Ω K : Type*} [Fintype K] [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (N : ℕ) (w : ℕ → Ω → ℝ) (hL2 : ∀i,MemLp (w i) 2 μ)
    (c : K → ℕ → ℝ) (a : Fin N → Ω → ℝ) (ha : ∀j,StronglyMeasurable (a j))
    (hab : ∀j,∃C,∀ω,‖a j ω‖≤C) :
    Integrable (fun ω=>∑r : K,(∑j : Fin N,(∑i : Fin N,GramCov.causalKernel (c r) i j*w i.val ω)*a j ω)^2) μ := by
  have hstate (r : K) (j : Fin N) : MemLp
      (fun ω=>∑i : Fin N,GramCov.causalKernel (c r) i j*w i.val ω) 2 μ:=
    memLp_finset_sum Finset.univ (fun i _=>(hL2 i.val).const_mul _)
  have hri (r : K) : Integrable (fun ω=>(∑j : Fin N,(∑i : Fin N,GramCov.causalKernel (c r) i j*w i.val ω)*a j ω)^2) μ:=by
    have hh:=GramCov.integrable_weighted_square μ
      (fun j : Fin N=>fun ω=>∑i : Fin N,GramCov.causalKernel (c r) i j*w i.val ω) a ha hab
      (fun i j=>(hstate r i).integrable_mul (hstate r j))
    simpa only [mul_comm] using hh
  have hh:=integrable_finset_sum' Finset.univ (fun r _=>hri r)
  convert hh using 1
  funext ω
  simp only [Finset.sum_apply]

-- latex/main.tex:1049-1055, weighted Gram applied after normalization. No moment of the initial weights is assumed.
theorem stable_initial_cross_event {Ω K : Type*} [Fintype K] [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (v : ℝ) (hv : 0≤v)
    (hw : ∀i,StronglyMeasurable[F (i+1)] (w i)) (hL2 : ∀i,MemLp (w i) 2 μ)
    (hmean : ∀i,μ[w i|F i]=ᵐ[μ]fun _=>0)
    (hvar : ∀i,μ[(fun ω=>w i ω*w i ω)|F i]=ᵐ[μ]fun _=>v)
    (c : K → ℕ → ℝ) (hc : ∀r,Summable (fun j=>|c r j|))
    (N : ℕ) (a : Fin N → Ω → ℝ) (ha : ∀j,Measurable[F 0] (a j))
    (η : ℝ) (hη : 0<η) :
    ∃G : Set Ω,MeasurableSet G ∧ ((fun _=>1-η)≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|F 0]) ∧
      ∀ω∈G,(∑r : K,(∑j : Fin N,(∑i : Fin N,GramCov.causalKernel (c r) i j*w i.val ω)*a j ω)^2)≤
        ((1+v*∑r : K,(∑'j,|c r j|)^2)/η)*initialWeightEnergy a ω := by
  classical
  let D:=1+v*∑r : K,(∑'j,|c r j|)^2
  have hD : 0<D:=by dsimp [D];positivity
  let A:=normalizedInitialWeight a
  have hA (j : Fin N) : Measurable[F 0] (A j):=@normalized_initial_weight_measurable Ω (F 0) N a ha j
  have hab (j : Fin N) : ∃C,∀ω,‖A j ω‖≤C:=⟨1,fun ω=>by
    simpa only [Real.norm_eq_abs] using (normalized_initial_weight_bound a ω).1 j⟩
  let X:=fun ω=>∑r : K,(∑j : Fin N,(∑i : Fin N,GramCov.causalKernel (c r) i j*w i.val ω)*A j ω)^2
  have hXm : Measurable X:=by
    apply Finset.measurable_sum
    intro r hr
    apply Measurable.pow_const
    apply Finset.measurable_sum
    intro j hj
    apply Measurable.mul _ ((hA j).mono (F.le 0) le_rfl)
    apply Finset.measurable_sum
    intro i hi
    exact measurable_const.mul (((hw i.val).measurable).mono (F.le (i.val+1)) le_rfl)
  have hXi : Integrable X μ:=stable_initial_cross_integrable μ N w hL2 c A
    (fun j=>((hA j).mono (F.le 0) le_rfl).stronglyMeasurable) hab
  have hX0 (ω : Ω) : 0≤X ω:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hcore:=GramCov.martingale_stable_filter_covariance μ F w v hv hw hL2 hmean hvar c hc N A
    (fun j=>(hA j).stronglyMeasurable) hab
  have hcap : μ[X|F 0]≤ᵐ[μ]fun _=>D:=by
    filter_upwards [hcore] with ω hh
    have hs:=(normalized_initial_weight_bound a ω).2
    have hm:=mul_le_mul_of_nonneg_left hs (by positivity : 0≤v*∑r : K,(∑'j,|c r j|)^2)
    exact hh.trans (by dsimp only [D];linarith)
  have hp:=positive_moment_ofReal (F 0) μ (F.le 0) X hXm hXi (ae_of_all μ hX0)
  have hpm : positiveConditionalMoment (F 0) μ (fun ω=>ENNReal.ofReal (X ω))≤ᵐ[μ]fun _=>ENNReal.ofReal D:=by
    filter_upwards [hp,hcap] with ω hp hc
    rw [hp]
    exact ENNReal.ofReal_le_ofReal hc
  let E : Set Ω:={ω|D/η<X ω}
  have hE : MeasurableSet E:=measurableSet_lt measurable_const hXm
  have htail:=GramCov.FirCooling.conditional_initial_budget_tail (F 0) μ (F.le 0)
    (fun ω=>ENNReal.ofReal (X ω)) hXm.ennreal_ofReal (fun _=>D/η) measurable_const
    (fun _=>div_pos hD hη) (fun _=>D) (fun _=>hD.le) hpm E hE
    (fun ω hω=>ENNReal.ofReal_le_ofReal (le_of_lt hω))
  have hc:=@Paper002.conditional_complement Ω (F 0) mΩ μ _ (F.le 0) E hE
  refine ⟨Eᶜ,hE.compl,?_,?_⟩
  · filter_upwards [htail,hc] with ω ht hc
    have he : D/(D/η)=η:=by field_simp [hD.ne',hη.ne']
    rw [he] at ht
    rw [hc]
    linarith
  · intro ω hω
    have hx : X ω≤D/η:=le_of_not_gt hω
    have hB:=initial_weight_energy_positive a ω
    have he : X ω=(∑r : K,(∑j : Fin N,(∑i : Fin N,GramCov.causalKernel (c r) i j*w i.val ω)*a j ω)^2)/initialWeightEnergy a ω:=by
      dsimp only [X,A,normalizedInitialWeight]
      have hcross (r : K) : (∑j : Fin N,(∑i : Fin N,GramCov.causalKernel (c r) i j*w i.val ω)*(a j ω/Real.sqrt (initialWeightEnergy a ω)))=
          (∑j : Fin N,(∑i : Fin N,GramCov.causalKernel (c r) i j*w i.val ω)*a j ω)/Real.sqrt (initialWeightEnergy a ω):=by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      simp_rw [hcross,div_pow,Real.sq_sqrt hB.le]
      rw [Finset.sum_div]
    rw [he] at hx
    exact (div_le_iff₀ hB).mp hx

end GramCov.RecordMeasure
