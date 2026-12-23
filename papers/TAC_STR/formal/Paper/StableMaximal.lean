import Paper.MartingaleLinear
import Paper.StableNoise
import LegacyPaper002.TerminalMoment

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology BigOperators
namespace GramCov.StableEstimates

-- A.2 source405–418/439–444: exact Doob L2 constant, before the stable convolution.
theorem conditional_doob_square {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (f : ℕ → Ω → ℝ) (hf : Martingale f F μ) (N : ℕ) :
    positiveConditionalMoment (F 0) μ
      (fun ω => ENNReal.ofReal ((Doob.runMax (fun n ω => |f n ω|) N ω)^2)) ≤ᵐ[μ]
      fun ω => 4 * positiveConditionalMoment (F 0) μ
        (fun x => ENNReal.ofReal ((f N x)^2)) ω := by
  have hm := Doob.runMax_measurable (Doob.absolute_martingale_submartingale hf) N
  have hfm : Measurable (fun x => ENNReal.ofReal ((f N x)^2)) :=
    (((hf.stronglyMeasurable N).measurable.mono (F.le N) le_rfl).pow_const 2).ennreal_ofReal
  apply positive_moment_le_of_integrals (F 0) μ (F.le 0) _ _
    (hm.pow_const 2).ennreal_ofReal
    (measurable_const.mul (positive_moment_measurable (F 0) μ _))
  intro S hS
  have hd := Doob.martingale_max_moment (martingale_restrict_initial hf S hS)
    (p:=2) (by norm_num) N
  have hd' : (∫⁻ ω in S, ENNReal.ofReal
      ((Doob.runMax (fun n ω => |f n ω|) N ω)^2) ∂μ) ≤
      4 * ∫⁻ ω in S, ENNReal.ofReal ((f N ω)^2) ∂μ := by
    norm_num [Real.rpow_two, sq_abs] at hd ⊢
    exact hd
  rw [lintegral_const_mul' _ _ (by norm_num)]
  rw [positive_moment_set_integral (F 0) μ (F.le 0) _ hfm S hS]
  exact hd'

-- Actual initially-known weighted innovation sums, used for each delayed filter impulse.
theorem initially_weighted_doob_square {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (w a : ℕ → Ω → ℝ) (variance : ℝ)
    (hw : ∀ j, StronglyMeasurable[F (j+1)] (w j))
    (hL2 : ∀ j, MemLp (w j) 2 μ)
    (hmean : ∀ j, μ[w j|F j]=ᵐ[μ]fun _=>0)
    (hvar : ∀ j, μ[(fun ω=>w j ω*w j ω)|F j]=ᵐ[μ]fun _=>variance)
    (ha : ∀ j, StronglyMeasurable[F 0] (a j))
    (hab : ∀ j, ∃ K, ∀ω,‖a j ω‖≤K) (N : ℕ) :
    positiveConditionalMoment (F 0) μ
      (fun ω=>ENNReal.ofReal ((Doob.runMax
        (fun n ω=>|∑j∈Finset.range n,a j ω*w j ω|) N ω)^2)) ≤ᵐ[μ]
      fun ω=>ENNReal.ofReal (4*variance*∑j∈Finset.range N,a j ω^2) := by
  classical
  let D:=fun j ω=>a j ω*w j ω
  have hDlp (j : ℕ) : MemLp (D j) 2 μ := by
    obtain ⟨K,hK⟩:=hab j
    have ht : MemLp (a j) ⊤ μ := memLp_top_of_bound
      ((ha j).mono (F.le 0)).aestronglyMeasurable K (ae_of_all μ hK)
    simpa only [D,mul_comm] using (hL2 j).mul (r:=2) ht
  have hDI (j : ℕ) : Integrable (D j) μ := (hDlp j).integrable (by norm_num)
  have hDm (j : ℕ) : StronglyMeasurable[F (j+1)] (D j) :=
    ((ha j).mono (F.mono (Nat.zero_le _))).mul (hw j)
  have hDmean (j : ℕ) : μ[D j|F j]=ᵐ[μ]fun _=>0 := by
    have hh:=condExp_mul_of_stronglyMeasurable_left
      ((ha j).mono (F.mono (Nat.zero_le j))) (hDI j)
      ((hL2 j).integrable (by norm_num))
    filter_upwards [hh,hmean j] with ω hp hz
    dsimp only [Pi.mul_apply] at hp
    change μ[(fun x=>a j x*w j x)|F j] ω=a j ω*(μ[w j|F j]) ω at hp
    simpa only [D,hz,mul_zero] using hp
  have hmart:=difference_martingale F D hDm hDI hDmean
  have hd:=conditional_doob_square μ F (differenceSum D) hmart N
  have hc:=GramCov.conditional_weighted_square (F 0) μ (F.le 0)
    (fun j : Fin N=>w j.val) (fun j : Fin N=>a j.val) variance
    (fun j=>ha j.val) (fun j=>hab j.val)
    (fun i j=>(hL2 i.val).integrable_mul (hL2 j.val))
    (fun i j=>by simpa only [Fin.val_inj] using
      GramCov.innovation_conditional_covariance μ F w variance hw hL2 hmean hvar i.val j.val)
  have hce : μ[(fun ω=>(differenceSum D N ω)^2)|F 0]=ᵐ[μ]
      fun ω=>variance*∑j∈Finset.range N,a j ω^2 := by
    simpa only [differenceSum,D,←Fin.sum_univ_eq_sum_range] using hc
  have hp:=positive_moment_ofReal (F 0) μ (F.le 0)
    (fun ω=>(differenceSum D N ω)^2)
    (((hmart.stronglyMeasurable N).measurable.mono (F.le N) le_rfl).pow_const 2)
    (by
      have hlp : MemLp (differenceSum D N) 2 μ :=
        memLp_finset_sum _ (fun j _=>hDlp j)
      simpa only [sq] using hlp.integrable_mul hlp)
    (ae_of_all μ fun _=>sq_nonneg _)
  filter_upwards [hd,hce,hp] with ω hd hc hp
  dsimp only [differenceSum,D] at hd hc hp
  rw [hp,hc] at hd
  convert hd using 1
  rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
  congr 1
  ring

end GramCov.StableEstimates
