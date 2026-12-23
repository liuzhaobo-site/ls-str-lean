import LegacyPaper002.GenuineNoise
import TAC.Budget
namespace TAC
open MeasureTheory Paper002 Paper002.Moment Filter
open scoped ENNReal ProbabilityTheory
-- main.tex 339–351. v includes the predictable stopping indicator.
theorem arx_weighted_event {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d : ℕ} (F : Filtration ℕ m)
    (v : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ)
    (hv : ∀ n, Measurable[F n] (v n))
    (hw : ∀ n, Measurable[F (n+1)] (w (n+1)))
    (hmean : ∀ n, μ[w (n+1) | F n] =ᵐ[μ] fun _ => 0)
    (p K L δ : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (hK : 0 ≤ K) (hL : 0 < L) (hδ : 0 < δ)
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w (n+1) ω| ^ p)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K)
    (hvb : ∀ n i, ∃ B : ℝ, ∀ᵐ ω ∂μ, ‖v n ω i‖ ≤ B)
    (hs : (d : ℝ≥0∞) * (ENNReal.ofReal (smallConstant p) *
      ENNReal.ofReal (L^(1-p)/(p-1))) ≤ ENNReal.ofReal ((δ^3/2)^p/24)) :
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤ 1/24) ∧
      ∀ ω ∉ E, ∀ n, ‖WithLp.toLp 2 (predictableSum v w n ω)‖ ≤
        δ^3 * (L + ∑ j ∈ Finset.range n, ‖WithLp.toLp 2 (v j ω)‖^p * K) := by
  have hM := FirStoppedScore.predictable_sum_martingale F v w hv hw hmean p K hp.le hhigh hvb
  let Y := fun i => predictableSum v w (i+1) - predictableSum v w i
  let D := fun n ω => L + ∑ j ∈ Finset.range n, ‖WithLp.toLp 2 (v j ω)‖^p * K
  have hm (i) : Measurable[F i] (D (i+1)) := by
    refine measurable_const.add (Finset.measurable_fun_sum _ fun j hj => ?_)
    exact ((euclidean_norm_measurable (mΩ := F i) _ ((hv j).mono
      (F.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) le_rfl)).pow_const p).mul measurable_const
  have hd (ω) : Monotone (fun i => D i ω) := by
    apply monotone_nat_of_le_succ
    intro i
    simp only [D,Finset.sum_range_succ]
    exact add_le_add le_rfl (le_add_of_nonneg_right (by positivity))
  have hy (i) : μ[Y i | F i] =ᵐ[μ] fun _ => 0 := by
    filter_upwards [condExp_sub (hM.integrable (i+1)) (hM.integrable i) (F i),
      hM.condExp_ae_eq (Nat.le_succ i),
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable (F.le i) (hM.stronglyMeasurable i)
        (hM.integrable i))] with ω h1 h2 h3
    simp only [Y,h1,Pi.sub_apply,h2,h3,sub_self]
  have hb (i) : ∀ᵐ ω ∂μ, positiveConditionalMoment (F i) μ
      (fun x => ENNReal.ofReal (‖WithLp.toLp 2 (Y i x)‖ ^ p)) ω ≤
      ENNReal.ofReal (D (i+1) ω - D i ω) := by
    filter_upwards [predictable_norm_power_pullout F v w hv hw p i,hhigh i] with ω h1 h2
    simp only [Y,Pi.sub_apply,h1,D,Finset.sum_range_succ,← add_assoc,add_sub_cancel_left]
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left' h2 _
  obtain ⟨E,hE,hP,h⟩ := predictable_stopped μ F Y
    (fun i => (hM.stronglyMeasurable (i+1)).measurable.sub
      ((hM.stronglyMeasurable i).measurable.mono (F.mono (Nat.le_succ i)) le_rfl))
    (fun i => (hM.integrable (i+1)).sub (hM.integrable i)) hy D hm hd L hL (by simp [D])
    p δ hp hp2 hδ hb hs
  refine ⟨E,hE,hP,fun ω hω n => ?_⟩
  have he : ∑ i ∈ Finset.range n, WithLp.toLp 2 (Y i ω) =
      WithLp.toLp 2 (predictableSum v w n ω) := by
    simp only [Y,Pi.sub_apply,WithLp.toLp_sub,Finset.sum_range_sub (fun j =>
      WithLp.toLp 2 (predictableSum v w j ω))]
    simp [predictableSum]
  rw [← he]
  exact h ω hω n

open GramCov.NoiseSquare
-- main.tex 339–346, weighted and unweighted centered squares.
theorem arx_square_data {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hw : ∀ n, Measurable[F (n+1)] (w n)) (σ ν p K : ℝ)
    (hp : 1 < p) (hs : 2*p ≤ ν) (hK : 0 ≤ K)
    (hvar : ∀ n, positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w n ω| ^ ν)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K) :
    (∀ n, μ[(fun ω => w n ω^2-σ^2) | F n] =ᵐ[μ] fun _ => 0) ∧
    (∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w n ω^2-σ^2| ^ p)) ≤ᵐ[μ]
        fun _ => ENNReal.ofReal (centeredMomentConstant (σ^2) p * (1+K))) := by
  have hg (n) := (hw n).mono (F.le (n+1)) le_rfl
  have hi (n) := (GenuineNoise.genuine_variance_integrable μ F (w n) (hg n) n σ (hvar n)).2
  constructor
  · apply centered_square_conditional_mean F w _ hi
    intro n
    exact positive_constant_to_condExp (F n) μ (F.le n) (fun ω => w n ω^2)
      ((hg n).pow_const 2) (hi n) (ae_of_all μ fun _ => sq_nonneg _) (σ^2) (sq_nonneg _) (hvar n)
  · intro n
    have hc : 0 ≤ centeredMomentConstant (σ^2) p := by unfold centeredMomentConstant; positivity
    apply positive_moment_le_of_integrals (F n) μ (F.le n) _ _
      (((continuous_abs.measurable.comp (((hg n).pow_const 2).sub measurable_const)).pow_const p).ennreal_ofReal)
      measurable_const
    intro S hS
    rw [ENNReal.ofReal_mul hc,ENNReal.ofReal_add zero_le_one hK,ENNReal.ofReal_one]
    refine centered_square_nonnegative_conditional_moment F w (σ^2) ν p hw (by linarith) hs
      (fun _ _ => ENNReal.ofReal K) (fun _ => measurable_const) ?_ n S hS
    intro i U hU
    rw [← positive_moment_set_integral (F i) μ (F.le i) (fun ω => ENNReal.ofReal (|w i ω|^ν))
      (((continuous_abs.measurable.comp (hg i)).pow_const ν).ennreal_ofReal) U hU]
    exact lintegral_mono_ae (ae_restrict_of_ae (hhigh i))

-- main.tex 339–346. Choose b=1, or h times the predictable survival indicator.
theorem arx_square_event {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w b : ℕ → Ω → ℝ)
    (hw : ∀ n, Measurable[F (n+1)] (w n)) (σ ν p K L δ : ℝ)
    (hp : 1 < p) (hp2 : p ≤ 2) (hs : 2*p ≤ ν) (hK : 0 ≤ K)
    (hL : 0 < L) (hδ : 0 < δ)
    (hb : ∀ n, Measurable[F n] (b n)) (hb' : ∀ n ω, b n ω ∈ Set.Icc (0:ℝ) 1)
    (hvar : ∀ n, positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w n ω| ^ ν)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K)
    (hsize : ENNReal.ofReal (smallConstant p) * ENNReal.ofReal (L^(1-p)/(p-1)) ≤
      ENNReal.ofReal ((δ^3/2)^p/24)) :
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤ 1/24) ∧
      ∀ ω ∉ E, ∀ n, |∑ j ∈ Finset.range n, (w j ω^2-σ^2)*b j ω| ≤
        δ^3 * (L + ∑ j ∈ Finset.range n, b j ω * (centeredMomentConstant (σ^2) p * (1+K))) := by
  let v := fun n ω (_ : Fin 1) => b n ω
  let z := fun n ω => w (n-1) ω ^ 2 - σ^2
  have hv (n) : Measurable[F n] (v n) := by
    letI : MeasurableSpace Ω := F n
    exact measurable_pi_lambda _ fun _ => hb n
  have hz (n) : Measurable[F (n+1)] (z (n+1)) := ((hw n).pow_const 2).sub measurable_const
  have hvb (n) (i : Fin 1) : ∃ B : ℝ, ∀ᵐ ω ∂μ, ‖v n ω i‖ ≤ B :=
    ⟨1,ae_of_all μ fun ω => by simpa [v,Real.norm_eq_abs,abs_of_nonneg (hb' n ω).1] using (hb' n ω).2⟩
  obtain ⟨hm,hh⟩ := arx_square_data μ F w hw σ ν p K hp hs hK hvar hhigh
  have hc : 0 ≤ centeredMomentConstant (σ^2) p * (1+K) := by unfold centeredMomentConstant; positivity
  obtain ⟨E,hE,hP,he⟩ := arx_weighted_event μ F v z hv hz hm p _ L δ hp hp2 hc hL hδ hh hvb
    (by simpa using hsize)
  refine ⟨E,hE,hP,fun ω hω n => ?_⟩
  have ha := (euclidean_coordinate_abs_le (predictableSum v z n ω) 0).trans (he ω hω n)
  simp only [predictableSum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v,z,Nat.add_sub_cancel] at ha
  refine ha.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)) (by positivity))
  apply mul_le_mul_of_nonneg_right _ hc
  have hn : ‖WithLp.toLp 2 (v i ω)‖ = b i ω := by
    have heq : v i ω = Pi.single (0 : Fin 1) (b i ω) := by ext j; fin_cases j; simp [v]
    rw [heq,PiLp.norm_toLp_single,Real.norm_eq_abs,abs_of_nonneg (hb' i ω).1]
  rw [hn]
  rcases (hb' i ω).1.eq_or_lt with h|h
  · simp [← h,Real.zero_rpow (by linarith : p ≠ 0)]
  simpa using Real.rpow_le_rpow_of_exponent_ge h (hb' i ω).2 hp.le
end TAC
