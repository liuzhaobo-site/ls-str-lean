import Paper.SourceCoolingEnergy
import Paper.InitialEnergyBudget
import Paper.ConditionalInitialBudget
import LegacyPaper002.ClassicalLS
set_option autoImplicit false
set_option maxHeartbeats 8000000
open Real Matrix MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open scoped BigOperators ENNReal ProbabilityTheory
namespace GramCov.FirCooling

theorem source_energy_information_lower (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (L : ℝ)
    (hprior : ∀x : Vec (p+(q+1)),L*coordinateSquare x≤x ⬝ᵥ(s₀.1.2*ᵥx)) (n : ℕ) :
    L*‖WithLp.toLp 2 ((Paper002.closedRun p q truth s₀ r w n).1.1-truth)‖^2≤sourceEnergy p q truth s₀ r w n := by
  dsimp only [sourceEnergy,Paper002.energy]
  rw [Paper002.closed_information,Paper002.information_quadratic]
  have hh:=hprior ((Paper002.closedRun p q truth s₀ r w n).1.1-truth)
  rw [coordinate_square_euclidean] at hh
  exact hh.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun j hj=>sq_nonneg _)))

theorem source_initial_horizon_exit_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀) (hI : ∀ω,(s₀ ω).1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
    (κ : ℝ) (hκ : 0<κ) (hvar : ∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>κ)
    (T : Ω→ℕ) (hT : Measurable[F 0] T) (δ : ℝ) (hδ : 0<δ)
    (L : Ω→ℝ) (hLm : Measurable[F 0] L) (E : Set Ω) (hE : MeasurableSet[F 0] E)
    (hL : ∀ω∈E,1≤L ω)
    (hprior : ∀ω∈E,∀x : Vec (p+(q+1)),L ω*coordinateSquare x≤x ⬝ᵥ((s₀ ω).1.2*ᵥx)) :
    let V:=fun n ω=>sourceEnergy p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
    let Bad : Set Ω:={ω | (∃n : ℕ,n≤T ω ∧ δ≤‖WithLp.toLp 2
      ((Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n).1.1-truth)‖) ∨ δ^2*L ω/16<V (T ω) ω}
    ∀ᵐω∂μ,ω∈E→μ[Bad.indicator (fun _=>(1:ℝ))|F 0] ω≤16*(V 0 ω+κ*(T ω:ℝ))/(δ^2*L ω) := by
  classical
  dsimp only
  let V:=fun n ω=>sourceEnergy p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
  let X:=fun ω=>ENNReal.ofReal (V 0 ω)+∑j∈Finset.range (T ω),ENNReal.ofReal ((w j ω)^2)
  let B:=fun ω=>V 0 ω+κ*(T ω:ℝ)
  let a:=fun ω=>δ^2*max 1 (L ω)/16
  let Bad : Set Ω:={ω | (∃n : ℕ,n≤T ω ∧ δ≤‖WithLp.toLp 2
      ((Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n).1.1-truth)‖) ∨ δ^2*L ω/16<V (T ω) ω}
  have hVa (n : ℕ):=source_energy_adapted F p q truth s₀ hs r w hr hw n
  have hV0n (ω : Ω) : 0≤V 0 ω:=(source_energy_noise_prefix p q truth (s₀ ω) (hI ω) (fun j=>r j ω) (fun j=>w j ω) 0 0 le_rfl).1
  have hXm : Measurable X:=((hVa 0).mono (F.le 0) le_rfl).ennreal_ofReal.add
    (initial_horizon_noise_budget_measurable F w hw T hT)
  have hB (ω : Ω) : 0≤B ω:=add_nonneg (hV0n ω) (mul_nonneg hκ.le (Nat.cast_nonneg _))
  have ham : Measurable[F 0] a:=(measurable_const.mul (measurable_const.max hLm)).div_const 16
  have ha (ω : Ω) : 0<a ω:=by dsimp only [a];positivity
  have hErr (n : ℕ) : Measurable (fun ω=>‖WithLp.toLp 2
      ((Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n).1.1-truth)‖):=by
    have hrun:=(GramCov.LocalEnergy.source_closed_run_adapted F p q truth s₀ hs r w hr hw n).mono (F.le n) le_rfl
    exact euclidean_norm_measurable _ (hrun.fst.fst.sub measurable_const)
  have hBad : MeasurableSet Bad:=by
    simp only [Bad,Set.setOf_or,Set.setOf_exists,Set.setOf_and]
    exact (MeasurableSet.iUnion (fun n=>(measurableSet_le measurable_const (hT.mono (F.le 0) le_rfl)).inter
      (measurableSet_le measurable_const (hErr n)))).union
      (measurableSet_lt ((measurable_const.mul (hLm.mono (F.le 0) le_rfl)).div_const 16)
        (source_energy_random_time_measurable F p q truth s₀ hs r w hr hw T (hT.mono (F.le 0) le_rfl)))
  have hsub : ∀ω,ω∈E∩Bad→ENNReal.ofReal (a ω)≤X ω:=by
    intro ω hω
    have hinit:=hprior ω hω.1
    have hLe:=hL ω hω.1
    have hmax : max 1 (L ω)=L ω:=max_eq_right hLe
    have hX : X ω=ENNReal.ofReal (V 0 ω+∑j∈Finset.range (T ω),(w j ω)^2):=by
      rw [ENNReal.ofReal_add (hV0n ω) (Finset.sum_nonneg (fun j hj=>sq_nonneg _)),ENNReal.ofReal_sum_of_nonneg (fun j hj=>sq_nonneg _)]
    rw [hX]
    apply ENNReal.ofReal_le_ofReal
    change δ^2*max 1 (L ω)/16≤_
    rw [hmax]
    rcases hω.2 with hExit|hTerminal
    · obtain ⟨n,hn,herror⟩:=hExit
      have hcoerc:=source_energy_information_lower p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (L ω) hinit n
      have henergy:=(source_energy_noise_prefix p q truth (s₀ ω) (hI ω) (fun j=>r j ω) (fun j=>w j ω) (T ω) n hn).2
      have hsquare:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le herror 2) (zero_le_one.trans hLe)
      nlinarith only [hcoerc,henergy,hsquare,mul_nonneg (sq_nonneg δ) (zero_le_one.trans hLe)]
    · exact hTerminal.le.trans (source_energy_noise_prefix p q truth (s₀ ω) (hI ω) (fun j=>r j ω) (fun j=>w j ω) (T ω) (T ω) le_rfl).2
  have hp:=conditional_initial_budget_tail (F 0) μ (F.le 0) X hXm a ham ha B hB
    (initial_horizon_total_energy_moment μ F (V 0) (hVa 0) hV0n w hw κ hκ hvar T hT)
    (E∩Bad) ((F.le 0 E hE).inter hBad) hsub
  have hId : (E∩Bad).indicator (fun _=>(1:ℝ))=E.indicator (Bad.indicator (fun _=>(1:ℝ))):=by
    funext ω
    by_cases he : ω∈E <;> by_cases hb : ω∈Bad <;> simp [he,hb]
  rw [hId] at hp
  have iBad : Integrable (Bad.indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator hBad
  have hcond:=condExp_indicator iBad hE
  filter_upwards [hp,hcond] with ω hp hi
  intro he
  rw [hi,Set.indicator_of_mem he] at hp
  have hmax : max 1 (L ω)=L ω:=max_eq_right (hL ω he)
  dsimp only [a,B] at hp
  rw [hmax] at hp
  exact hp.trans_eq (by field_simp;ring)
end GramCov.FirCooling
