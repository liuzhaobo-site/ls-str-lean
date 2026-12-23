import Paper.InitialHorizonNoise
import Paper.SourcePredictability
import LegacyPaper002.SourceApplication
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Real Matrix MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open scoped BigOperators ENNReal ProbabilityTheory
namespace GramCov.FirCooling

noncomputable def sourceEnergy (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (n : ℕ) : ℝ:=
  Paper002.energy (Paper002.closedRun p q truth s₀ r w n).1.2
    ((Paper002.closedRun p q truth s₀ r w n).1.1-truth)

theorem source_energy_noise_prefix (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Paper002.ClosedState p q) (hI : s₀.1.2.PosDef) (r w : ℕ→ℝ) (N : ℕ) :
    ∀t≤N,0≤sourceEnergy p q truth s₀ r w t ∧
      sourceEnergy p q truth s₀ r w t≤sourceEnergy p q truth s₀ r w 0+∑j∈Finset.range N,(w j)^2 := by
  have hnon (t : ℕ) : 0≤sourceEnergy p q truth s₀ r w t:=
    (Paper002.closed_information_positive p q truth s₀ hI r w t).posSemidef.2 _
  have hbound (t : ℕ) : sourceEnergy p q truth s₀ r w t≤sourceEnergy p q truth s₀ r w 0+∑j∈Finset.range t,(w j)^2:=by
    induction t with
    | zero=>simp
    | succ t ih=>
      let run:=Paper002.closedRun p q truth s₀ r w t
      let φ:=Paper002.closedTrajectory p q truth s₀ r w t
      have hh:=Paper002.rls_energy_bound run.1.2 run.1.1 truth φ (φ ⬝ᵥrun.1.1) (w t)
        (Paper002.closed_information_positive p q truth s₀ hI r w t) rfl
      change sourceEnergy p q truth s₀ r w (t+1)≤sourceEnergy p q truth s₀ r w t+(w t)^2 at hh
      rw [Finset.sum_range_succ]
      linarith
  intro t ht
  refine ⟨hnon t,(hbound t).trans ?_⟩
  apply add_le_add_left
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht) (fun j hj hnot=>sq_nonneg _)

theorem source_energy_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j)) (n : ℕ) :
    Measurable[F n] (fun ω=>sourceEnergy p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n):=by
  have hrun:=GramCov.LocalEnergy.source_closed_run_adapted F p q truth s₀ hs r w hr hw n
  have he : Measurable[F n] (fun ω=>(Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n).1.1-truth):=hrun.fst.fst.sub measurable_const
  exact @measurable_dot_product Ω (F n) _ _ _ he
    (@measurable_matrix_mulVec Ω (F n) _ _ _ hrun.fst.snd he)

theorem source_energy_random_time_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
    (τ : Ω→ℕ) (hτ : Measurable τ) :
    Measurable (fun ω=>sourceEnergy p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (τ ω)) := by
  have hm : Measurable (fun z : ℕ×Ω=>sourceEnergy p q truth (s₀ z.2) (fun j=>r j z.2) (fun j=>w j z.2) z.1):=
    measurable_from_prod_countable_right (fun n=>(source_energy_adapted F p q truth s₀ hs r w hr hw n).mono (F.le n) le_rfl)
  exact hm.comp (hτ.prodMk measurable_id)

theorem source_stopped_energy_initial_horizon {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀) (hI : ∀ω,(s₀ ω).1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
    (κ : ℝ) (hκ : 0<κ) (hvar : ∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>κ)
    (T : Ω→ℕ) (hT : Measurable[F 0] T) (τ : Ω→ℕ) (hτ : Measurable τ) :
    let V:=fun n ω=>sourceEnergy p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
    positiveConditionalMoment (F 0) μ (fun ω=>ENNReal.ofReal (V (min (T ω) (τ ω)) ω))≤ᵐ[μ]
      fun ω=>ENNReal.ofReal (V 0 ω+κ*(T ω:ℝ)) := by
  dsimp only
  let V:=fun n ω=>sourceEnergy p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
  let X:=fun ω=>∑j∈Finset.range (T ω),ENNReal.ofReal ((w j ω)^2)
  have hV0 : Measurable[F 0] (V 0):=source_energy_adapted F p q truth s₀ hs r w hr hw 0
  have hVm : Measurable (fun ω=>V (min (T ω) (τ ω)) ω):=source_energy_random_time_measurable F p q truth s₀ hs r w hr hw _
    (((hT.mono (F.le 0) le_rfl).min hτ))
  have hXm : Measurable X:=by
    have hm : Measurable (fun z : ℕ×Ω=>∑j∈Finset.range z.1,ENNReal.ofReal ((w j z.2)^2)):=
      measurable_from_prod_countable_right (fun n=>Finset.measurable_fun_sum (Finset.range n)
        (fun j hj=>(((hw j).mono (F.le (j+1)) le_rfl).pow_const 2).ennreal_ofReal))
    exact hm.comp ((hT.mono (F.le 0) le_rfl).prodMk measurable_id)
  have hmon:=positive_moment_mono (F 0) μ (F.le 0) _ _ hVm.ennreal_ofReal
    ((hV0.mono (F.le 0) le_rfl).ennreal_ofReal.add hXm) (ae_of_all μ (fun ω=>by
      have hh:=(source_energy_noise_prefix p q truth (s₀ ω) (hI ω) (fun j=>r j ω) (fun j=>w j ω) (T ω) (min (T ω) (τ ω)) (min_le_left _ _)).2
      apply (ENNReal.ofReal_le_ofReal hh).trans_eq
      rw [ENNReal.ofReal_add (source_energy_noise_prefix p q truth (s₀ ω) (hI ω) (fun j=>r j ω) (fun j=>w j ω) 0 0 le_rfl).1
        (Finset.sum_nonneg (fun j hj=>sq_nonneg _)),ENNReal.ofReal_sum_of_nonneg (fun j hj=>sq_nonneg _)]))
  have hadd:=positive_moment_add (F 0) μ (F.le 0) (fun ω=>ENNReal.ofReal (V 0 ω)) X
    (hV0.mono (F.le 0) le_rfl).ennreal_ofReal hXm
  have hknown:=Paper002.Moment.SourceApplication.positive_moment_known (F 0) μ (F.le 0) _ hV0.ennreal_ofReal
  have hn:=initial_horizon_noise_square_moment μ F w hw κ hκ hvar T hT
  filter_upwards [hmon,hadd,hknown,hn] with ω hm ha hk hn
  rw [ha,hk] at hm
  apply hm.trans
  apply (add_le_add_left hn _).trans_eq
  rw [ENNReal.ofReal_add (source_energy_noise_prefix p q truth (s₀ ω) (hI ω) (fun j=>r j ω) (fun j=>w j ω) 0 0 le_rfl).1 (by positivity)]
end GramCov.FirCooling
