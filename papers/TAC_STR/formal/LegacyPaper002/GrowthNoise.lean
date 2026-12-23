import LegacyPaper002.GuoBursts

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ENNReal ProbabilityTheory Topology MatrixOrder BigOperators
namespace Paper002.Moment.GrowthNoise
open FirStoppedScore GuoGlobal GuoBursts
universe u

theorem reference_noise_global_power_bound
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Filtration ℕ mΩ) (r w : ℕ → Ω → ℝ)
    (hw : ∀ n,Measurable[F (n+1)] (w n)) (ν γ : ℝ) (hν : 2<ν) (hγ : 2/ν<γ)
    (hhigh : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω ≤ ENNReal.ofReal K)
    (href : ∀ᵐ ω ∂μ, ∃ Y : ℝ,∀ n,|r n ω|≤Y) :
    ∀ᵐ ω ∂μ,∃ C : ℝ,0<C ∧ ∀ n,r n ω^2+w n ω^2≤C*(1+(n:ℝ))^γ := by
  have hγ0 : 0≤γ := (div_nonneg (by norm_num) (by linarith : 0≤ν)).trans hγ.le
  have hv : ∀ n,Measurable[F n] (physicalNoise w n) := by
    intro n
    cases n with
    | zero => exact measurable_const
    | succ n => exact hw n
  have hn := noise_eventually_square_bound μ F (physicalNoise w) hv ν γ hν hγ hhigh
  filter_upwards [hn,href] with ω hn hr
  obtain ⟨Y,hY⟩ := hr
  have hY0 : 0≤Y := (abs_nonneg _).trans (hY 0)
  have hshift : ∀ᶠ n in atTop,w n ω^2≤(1+(n:ℝ))^γ := by
    have he := (tendsto_add_atTop_nat 1).eventually hn
    simpa only [physicalNoise,Nat.cast_add,Nat.cast_one,add_comm] using he
  have hH : ∀ n : ℕ,1≤(1+(n:ℝ))^γ := fun n => Real.one_le_rpow
    (by have hh := Nat.cast_nonneg (α := ℝ) n;linarith) hγ0
  have hbound : ∀ᶠ n in atTop,r n ω^2+w n ω^2≤(Y^2+1)*(1+(n:ℝ))^γ := by
    filter_upwards [hshift] with n hn
    have hr2 : r n ω^2≤Y^2 := by nlinarith [hY n,abs_nonneg (r n ω),sq_abs (r n ω)]
    have hm := mul_le_mul_of_nonneg_left (hH n) (sq_nonneg Y)
    nlinarith
  obtain ⟨C,hC,hCb⟩ := eventual_two_term_bound_to_all (fun n => r n ω^2+w n ω^2)
    (fun _ => 0) (fun n => (1+(n:ℝ))^γ) (fun _ => le_rfl) hH
    (Y^2+1) (by positivity) (by simpa only [mul_zero,zero_add] using hbound)
  refine ⟨C+1,by linarith,fun n => ?_⟩
  have hh := hCb n
  simp only [mul_zero,zero_add] at hh
  exact hh.trans (by nlinarith [hH n])

end Paper002.Moment.GrowthNoise
