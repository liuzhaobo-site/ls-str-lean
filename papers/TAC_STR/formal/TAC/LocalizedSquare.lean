import TAC.ArxActual
import TAC.SafeLimit
import LegacyPaper002.RestartInduction
namespace TAC
open MeasureTheory Paper002 Paper002.Moment GramCov.NoiseSquare Filter
open scoped ENNReal ProbabilityTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (F : Filtration ℕ m)
-- main.tex 262, 332–346. Mask the centered difference, not the original innovation.
theorem clipped_square (w : ℕ → Ω → ℝ) (hw : ∀ n, Measurable[F (n+1)] (w n))
    (σ ν p K : ℝ) (hp : 1 < p) (hs : 2*p ≤ ν) (hK : 0 ≤ K)
    (hvar : ∀ n, positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) :
    let c := fun n => positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (|w n ω|^ν))
    let z := fun n => {x | c n x ≤ ENNReal.ofReal K}.indicator (fun x => w n x^2-σ^2)
    (∀ n, Measurable[F (n+1)] (z n)) ∧ (∀ n, μ[z n | F n] =ᵐ[μ] fun _ => 0) ∧
    (∀ n, positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|z n x|^p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal (centeredMomentConstant (σ^2) p * (1+K))) := by
  intro c z
  have hg (n) := (hw n).mono (F.le _) le_rfl
  have hi (n) := (GenuineNoise.genuine_variance_integrable μ F (w n) (hg n) n σ (hvar n)).2
  have hc (n) : Measurable[F n] (c n) := positive_moment_measurable _ _ _
  let U := fun n => {x | c n x ≤ ENNReal.ofReal K}
  have hu (n) : MeasurableSet[F n] (U n) := measurableSet_le (hc n) measurable_const
  have hz (n) : Measurable[F (n+1)] (z n) :=
    (((hw n).pow_const 2).sub measurable_const).indicator (F.mono (Nat.le_succ n) _ (hu n))
  refine ⟨hz,?_,?_⟩
  · have hmean := centered_square_conditional_mean F w (σ^2) hi (fun n =>
      positive_constant_to_condExp (F n) μ (F.le n) (fun ω => w n ω^2)
        ((hg n).pow_const 2) (hi n) (ae_of_all μ fun _ => sq_nonneg _) (σ^2) (sq_nonneg _) (hvar n))
    intro n
    filter_upwards [condExp_indicator ((hi n).sub (integrable_const (σ^2))) (hu n),hmean n]
      with ω h h'
    refine h.trans ?_
    by_cases ha : ω ∈ U n
    · rw [Set.indicator_of_mem ha]; exact h'
    · rw [Set.indicator_of_notMem ha]
  · intro n
    apply positive_moment_le_of_integrals (F n) μ (F.le n) _ _
      (((continuous_abs.measurable.comp ((hz n).mono (F.le _) le_rfl)).pow_const p).ennreal_ofReal)
      measurable_const
    intro S hS
    have ht := centered_square_nonnegative_conditional_moment (μ := μ) F w (σ^2) ν p hw
      (by linarith) hs c hc (fun i A hA => (positive_moment_set_integral (F i) μ (F.le i) _
        (((continuous_abs.measurable.comp (hg i)).pow_const ν).ennreal_ofReal) A hA).symm.le)
      n (S ∩ U n) (hS.inter (hu n))
    have he : (fun x => ENNReal.ofReal (|z n x|^p)) =
        (U n).indicator (fun x => ENNReal.ofReal (|w n x^2-σ^2|^p)) := by
      funext x
      change ENNReal.ofReal (|(U n).indicator (fun x => w n x^2-σ^2) x|^p) = _
      by_cases ha : x ∈ U n
      · rw [Set.indicator_of_mem ha,Set.indicator_of_mem ha]
      · rw [Set.indicator_of_notMem ha,Set.indicator_of_notMem ha,abs_zero,
          Real.zero_rpow (by linarith : p ≠ 0),ENNReal.ofReal_zero]
    simp only [Function.comp_apply]
    rw [he,lintegral_indicator (F.le n _ (hu n)),Measure.restrict_restrict (F.le n _ (hu n)),Set.inter_comm]
    refine ht.trans (le_trans ?_ (lintegral_mono_set (Set.inter_subset_left : S ∩ U n ⊆ S)))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (F.le n _ (hS.inter (hu n)))] with x hx
    have h0 : 0 ≤ centeredMomentConstant (σ^2) p := by unfold centeredMomentConstant; positivity
    rw [ENNReal.ofReal_mul h0,ENNReal.ofReal_add zero_le_one hK,ENNReal.ofReal_one]
    exact mul_le_mul_left' (add_le_add le_rfl hx.2) _

-- main.tex 262, 339–346. At arbitrary restart time, with no uniform moment assumption.
theorem restart_square (t : ℕ) (w b : ℕ → Ω → ℝ)
    (hw : ∀ n, Measurable[F (n+1)] (w n)) (σ ν p K L δ : ℝ)
    (hp : 1 < p) (hp2 : p ≤ 2) (hs : 2*p ≤ ν) (hK : 0 ≤ K)
    (hL : 0 < L) (hδ : 0 < δ)
    (hb : ∀ n, Measurable[F (t+n)] (b n)) (hb' : ∀ n ω, b n ω ∈ Set.Icc (0:ℝ) 1)
    (hvar : ∀ n, positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2))
    (hsize : ENNReal.ofReal (smallConstant p) * ENNReal.ofReal (L^(1-p)/(p-1)) ≤
      ENNReal.ofReal ((δ^3/2)^p/24)) :
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F t] ω ≤ 1/24) ∧
      ∀ ω ∉ E, (∀ j, positiveConditionalMoment (F (t+j)) μ
        (fun x => ENNReal.ofReal (|w (t+j) x|^ν)) ω ≤ ENNReal.ofReal K) → ∀ n, |∑ j ∈ Finset.range n, (w (t+j) ω^2-σ^2)*b j ω| ≤
        δ^3 * (L + ∑ j ∈ Finset.range n, b j ω * (centeredMomentConstant (σ^2) p * (1+K))) := by
  let c := fun n => positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (|w n ω|^ν))
  let u := fun n => {x | c n x ≤ ENNReal.ofReal K}.indicator (fun x => w n x^2-σ^2)
  obtain ⟨hu,hm,hh⟩ := clipped_square μ F w hw σ ν p K hp hs hK hvar
  let v := fun n ω (_ : Fin 1) => b n ω
  let z := fun n => u (t+(n-1))
  have hv (n) : Measurable[F (t+n)] (v n) := by
    letI : MeasurableSpace Ω := F (t+n)
    exact measurable_pi_lambda _ fun _ => hb n
  have hvb (n) (i : Fin 1) : ∃ B : ℝ, ∀ᵐ ω ∂μ, ‖v n ω i‖ ≤ B :=
    ⟨1,ae_of_all μ fun ω => by simpa [v,Real.norm_eq_abs,abs_of_nonneg (hb' n ω).1] using (hb' n ω).2⟩
  have hc : 0 ≤ centeredMomentConstant (σ^2) p * (1+K) := by unfold centeredMomentConstant; positivity
  obtain ⟨E,hE,hP,he⟩ := arx_weighted_event μ (restartedFiltration F t) v z hv
    (fun n => hu (t+n)) (fun n => hm (t+n)) p _ L δ hp hp2 hc hL hδ (fun n => hh (t+n)) hvb
    (by simpa using hsize)
  refine ⟨E,hE,hP,fun ω hω hlevel n => ?_⟩
  have ha := (euclidean_coordinate_abs_le (predictableSum v z n ω) 0).trans (he ω hω n)
  have heq (j) : u (t+j) ω = w (t+j) ω^2-σ^2 :=
    Set.indicator_of_mem (show ω ∈ {x | c (t+j) x ≤ ENNReal.ofReal K} from hlevel j) _
  simp only [predictableSum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v,z,Nat.add_sub_cancel,heq] at ha
  refine ha.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)) (by positivity))
  apply mul_le_mul_of_nonneg_right _ hc
  have hn : ‖WithLp.toLp 2 (v i ω)‖ = b i ω := by
    have heq : v i ω = Pi.single (0 : Fin 1) (b i ω) := by ext j; fin_cases j; simp [v]
    rw [heq,PiLp.norm_toLp_single,Real.norm_eq_abs,abs_of_nonneg (hb' i ω).1]
  rw [hn]
  rcases (hb' i ω).1.eq_or_lt with h|h
  · simp [← h,Real.zero_rpow (by linarith : p ≠ 0)]
  simpa using Real.rpow_le_rpow_of_exponent_ge h (hb' i ω).2 hp.le

-- main.tex 339–346. On every prefix before exit, clipping the leverage is exact.
theorem closed_weighted_square (t p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (hI : s.1.2.PosDef) (r w : ℕ → Ω → ℝ) (hr : ∀ i, Measurable (r i)) (hw : ∀ i, Measurable (w i))
    (σ ν L δ : ℝ) (hν : 2 < ν) (hL : 0 < L) (hδ : 0 < δ) (k : ℕ) :
    let f := fullReferenceFiltration r w hr hw
    let a := min (ν/2) 2
    let h := fun j ω => leverage
      (closedRun p q θ s (fun l => r l ω) (fun l => w l ω) (t+j)).1.2
      (closedTrajectory p q θ s (fun l => r l ω) (fun l => w l ω) (t+j))
    (∀ i, positiveConditionalMoment (f i) μ (fun ω => ENNReal.ofReal (w i ω^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) →
    ENNReal.ofReal (smallConstant a) * ENNReal.ofReal (L^(1-a)/(a-1)) ≤
      ENNReal.ofReal ((δ^3/2)^a/24) →
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | f t] ω ≤ 1/24) ∧
      ∀ ω ∉ E, ω ∈ levels μ r w hr hw ν k → ∀ n, (∀ j < n, h j ω ≤ 1) →
        |∑ j ∈ Finset.range n, (w (t+j) ω^2-σ^2)*h j ω| ≤
          δ^3 * (L + ∑ j ∈ Finset.range n, h j ω * (centeredMomentConstant (σ^2) a * (1+k))) := by
  intro f a h hv hs
  have hm (j) : Measurable[f (t+j)] (h j) := by
    have hp := closed_phi_adapted p q θ s r w hr hw (t+j)
    have hu := closed_run_adapted p q θ s r w hr hw (t+j)
    letI : MeasurableSpace Ω := f (t+j)
    exact measurable_dot_product _ _ _ hp (measurable_matrix_mulVec _ _ _
      ((measurable_matrix_inverse _).comp hu.fst.snd) hp)
  have h0 (j ω) : 0 ≤ h j ω := leverage_nonnegative _ _ (closed_information_positive p q θ s hI _ _ _)
  obtain ⟨E,hE,hpr,hu⟩ := restart_square μ f t w (fun j ω => min (h j ω) 1)
    (full_reference_innovation_measurable r w hr hw) σ ν a k L δ
    (lt_min (by linarith) (by norm_num)) (min_le_right _ _) (by linarith [show a ≤ ν/2 from min_le_left _ _])
    (by positivity) hL hδ (fun j => (hm j).min measurable_const)
    (fun j ω => ⟨le_min (h0 j ω) zero_le_one,min_le_right _ _⟩) hv hs
  refine ⟨E,hE,hpr,fun ω hω hg n hn => ?_⟩
  have hu' := hu ω hω (fun j => (hg (t+j)).2) n
  have he (j) (hj : j ∈ Finset.range n) : min (h j ω) 1 = h j ω :=
    min_eq_left (hn j (Finset.mem_range.mp hj))
  rw [Finset.sum_congr rfl (fun j hj => congrArg (fun b => (w (t+j) ω^2-σ^2)*b) (he j hj)),
      Finset.sum_congr rfl (fun j hj => congrArg (fun b => b*(centeredMomentConstant (σ^2) a * (1+k))) (he j hj))] at hu'
  exact hu'
end TAC
