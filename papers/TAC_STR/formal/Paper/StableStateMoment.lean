import Paper.StableScoreMoment
import Paper.StableGramDifferences
import LegacyPaper002.RestartMoment
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

theorem stable_coordinate_initial_power {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {b : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hs : ∀r,Summable (fun j=>|((F^j)*ᵥc) r|))
    (w : ℕ→Ω→ℝ) (hw : ∀j,Measurable[fil (j+1)] (w j))
    (s K : ℝ) (hs1 : 1≤s) (hK : 0≤K)
    (hhigh : ∀j,positiveConditionalMoment (fil j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]
      fun _=>ENNReal.ofReal K) (n : ℕ) (r : Fin b) :
    positiveConditionalMoment (fil 0) μ
      (fun ω=>ENNReal.ofReal (|GramCov.linearNoiseRun F c w n ω r|^s))≤ᵐ[μ]
      fun _=>ENNReal.ofReal (K*(∑r,∑'j : ℕ,|((F^j)*ᵥc) r|)^s) := by
  have hh:=GramCov.AuxiliaryScore.stable_projection_power_moment μ fil F c hs
    (fun _=>Pi.single r (1:ℝ)) measurable_const (by
      intro ω i
      by_cases hi : i=r <;> simp [Pi.single_apply,hi])
    w hw s K hs1 hK hhigh n
  simpa [dotProduct,Pi.single_apply] using hh

theorem linear_noise_commute_input {Ω : Type*} {b : ℕ}
    (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b) (w : ℕ→Ω→ℝ) (n : ℕ) (ω : Ω) :
    F*ᵥGramCov.linearNoiseRun F c w n ω=GramCov.linearNoiseRun F (F*ᵥc) w n ω := by
  induction n with
  | zero=>simp [GramCov.linearNoiseRun]
  | succ n ih=>
    simp only [GramCov.linearNoiseRun,Matrix.mulVec_add,Matrix.mulVec_smul,←ih]

theorem product_power_two_exponent (x y p : ℝ) :
    |x*y|^p≤|x|^(2*p)+|y|^(2*p) := by
  rw [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hx : (|x|^p)^2=|x|^(2*p) := by
    rw [←Real.rpow_two,←Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  have hy : (|y|^p)^2=|y|^(2*p) := by
    rw [←Real.rpow_two,←Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  nlinarith [sq_nonneg (|x|^p-|y|^p),Real.rpow_nonneg (abs_nonneg x) p,
    Real.rpow_nonneg (abs_nonneg y) p]

-- A.2 source449: only the original s moment, never an added fourth moment.
theorem initial_product_power_two_exponent {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (X Y : Ω→ℝ) (hX : Measurable X) (hY : Measurable Y) (p A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hx : positiveConditionalMoment m μ (fun ω=>ENNReal.ofReal (|X ω|^(2*p)))≤ᵐ[μ]
      fun _=>ENNReal.ofReal A)
    (hy : positiveConditionalMoment m μ (fun ω=>ENNReal.ofReal (|Y ω|^(2*p)))≤ᵐ[μ]
      fun _=>ENNReal.ofReal B) :
    positiveConditionalMoment m μ (fun ω=>ENNReal.ofReal (|X ω*Y ω|^p))≤ᵐ[μ]
      fun _=>ENNReal.ofReal (A+B) := by
  let U:=fun ω=>ENNReal.ofReal (|X ω|^(2*p))
  let V:=fun ω=>ENNReal.ofReal (|Y ω|^(2*p))
  have hUm : Measurable U:=((continuous_abs.measurable.comp hX).pow_const _).ennreal_ofReal
  have hVm : Measurable V:=((continuous_abs.measurable.comp hY).pow_const _).ennreal_ofReal
  have hsum:=positive_moment_add m μ hm U V hUm hVm
  have hmono:=positive_moment_mono m μ hm
    (fun ω=>ENNReal.ofReal (|X ω*Y ω|^p)) (fun ω=>U ω+V ω)
    (((continuous_abs.measurable.comp (hX.mul hY)).pow_const _).ennreal_ofReal) (hUm.add hVm)
    (ae_of_all μ (fun ω=>by
      dsimp only [U,V]
      rw [←ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _)]
      exact ENNReal.ofReal_le_ofReal (product_power_two_exponent (X ω) (Y ω) p)))
  filter_upwards [hmono,hsum,hx,hy] with ω hm hs hx hy
  rw [hs] at hm
  have hfinal:=hm.trans (add_le_add hx hy)
  simpa only [←ENNReal.ofReal_add hA hB] using hfinal

theorem centered_square_initial_power {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (X : Ω→ℝ) (hX : Measurable X) (p K v : ℝ) (hp : 1≤p) (hK : 0≤K)
    (hx : positiveConditionalMoment m μ (fun ω=>ENNReal.ofReal (|X ω|^(2*p)))≤ᵐ[μ]
      fun _=>ENNReal.ofReal K) :
    positiveConditionalMoment m μ (fun ω=>ENNReal.ofReal (|X ω^2-v|^p))≤ᵐ[μ]
      fun _=>ENNReal.ofReal ((K+|v|^p)*2^p) := by
  let a:=fun (i : Fin 2) (_ : Ω)=>![(1:ℝ),-1] i
  let f:=fun (i : Fin 2) (ω : Ω)=>![X ω^2,v] i
  have hf (i : Fin 2) : Measurable (f i) := by
    fin_cases i
    · exact hX.pow_const 2
    · exact measurable_const
  have hpow (ω : Ω) : |X ω^2|^p=|X ω|^(2*p) := by
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs (X ω),←Real.rpow_natCast_mul (abs_nonneg _) 2]
    norm_num
  have hb (i : Fin 2) : positiveConditionalMoment m μ
      (fun ω=>ENNReal.ofReal (|f i ω|^p))≤ᵐ[μ]fun _=>ENNReal.ofReal (K+|v|^p) := by
    fin_cases i
    · change positiveConditionalMoment m μ (fun ω=>ENNReal.ofReal (|X ω^2|^p))≤ᵐ[μ] _
      simp_rw [hpow]
      exact hx.trans (ae_of_all μ (fun _=>ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))))
    · change positiveConditionalMoment m μ (fun _=>ENNReal.ofReal (|v|^p))≤ᵐ[μ] _
      filter_upwards [positive_moment_const m μ hm (ENNReal.ofReal (|v|^p))] with ω hv
      rw [hv]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hK)
  have hh:=GramCov.AuxiliaryScore.initial_finite_filter_power_bound m μ hm 2 a f p 2 (K+|v|^p)
    hp (by norm_num) (by positivity) (fun _=>measurable_const) hf
    (by intro ω;norm_num [a,Fin.sum_univ_succ]) hb
  simpa [a,f,Fin.sum_univ_succ,sub_eq_add_neg] using hh


end GramCov.StableEstimates
