import LegacyPaper002.FirGuoApplication
set_option autoImplicit false
set_option maxHeartbeats 9000000
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics Paper002 Paper002.Moment
open Paper002.Moment.FirStoppedScore
open scoped ENNReal ProbabilityTheory Topology MatrixOrder BigOperators
namespace GramCov.FirCooling
universe u

theorem source_fir_nonexit_arbitrary_initial_history {q : ℕ} (guo : GuoRegularizedFixedPrior.{u})
    (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (D : FirFilterData b hB) (δ Y s Ks σ₂ : ℝ)
    (hδ : δ ≤ D.radius) (hY : 0 ≤ Y) (hs : 2 < s) (hσ : 0 < σ₂)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState 0 q) (hs₀ : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ)
    (hr : ∀ n, Measurable[F 0] (r n)) (hw : ∀ n, Measurable[F (n+1)] (w n))
    (hS : ∀ ω, (s₀ ω).1.2.PosDef) (hrb : ∀ n ω, |r n ω| ≤ Y)
    (hmean : ∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0)
    (hvar : ∀ n, μ[(fun ω => w n ω^2) | F n] =ᵐ[μ] fun _ => σ₂)
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w n ω|^s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal Ks) :
    let truth := Fin.append (fun i : Fin 0 => Fin.elim0 i) b
    let run := fun n ω => closedRun 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
    let φ := fun ω => closedTrajectory 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω)
    let ε := fun ω => closedResidual 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω)
    ∀ᵐ ω ∂μ, (∀ n, ‖WithLp.toLp 2 (firActualParameter q (run n ω)-b)‖ ≤ δ) →
      regressorEnergy (φ ω) =O[atTop] (fun n => (n : ℝ)) ∧
      (∃ K : ℝ, ∀ n, leverage (run n ω).1.2 (φ ω n) ≤ K) ∧
      (fun n => ∑ j ∈ Finset.range n, ε ω j ^ 2) =O[atTop]
        (fun n : ℕ => Real.log n) := by
  intro truth run φ ε
  let Φ : ℕ → Ω → Vec (0+(q+1)) := fun n ω => φ ω n
  have hΦ (n : ℕ) : Measurable[F n] (Φ n) := by
    have hsrun := closed_run_initial_adapted F 0 q truth s₀ hs₀ r w hr hw n
    exact @measurable_closed_phi Ω (F n) 0 q _ (r n) hsrun
      ((hr n).mono (F.mono (Nat.zero_le n)) le_rfl)
  have hwm (n : ℕ) : Measurable (w n) := (hw n).mono (F.le (n+1)) le_rfl
  have hLp (n : ℕ) : MemLp (w n) (ENNReal.ofReal s) μ :=
    memLp_of_positive_power_bound (F n) μ (F.le n) (w n) (hwm n) s Ks (by linarith) (hhigh n)
  have hwi (n : ℕ) : Integrable (w n) μ := (hLp n).integrable (by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ s by linarith))
  have hw₂ (n : ℕ) : Integrable (fun ω => w n ω^2) μ := by
    have hp : MemLp (w n) 2 μ := (hLp n).mono_exponent (by
      simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hs.le)
    simpa only [Real.norm_eq_abs,sq_abs] using hp.integrable_norm_pow (by decide : (2:ℕ)≠0)
  have hws (n : ℕ) : Integrable (fun ω => |w n ω|^s) μ :=
    positive_moment_integrable_bound (F n) (F.le n) _
      ((continuous_abs.measurable.comp (hwm n)).pow_const s)
      (fun ω => Real.rpow_nonneg (abs_nonneg _) _) Ks (hhigh n)
  have hmom (n : ℕ) : μ[(fun ω => |w n ω|^s) | F n] ≤ᵐ[μ] fun _ => max Ks 0 :=
    positive_moment_real_bound (F n) (F.le n) _ _
      ((continuous_abs.measurable.comp (hwm n)).pow_const s)
      (fun ω => Real.rpow_nonneg (abs_nonneg _) _) (hws n) (fun _ => le_max_right Ks 0)
      ((hhigh n).trans (Eventually.of_forall fun _ => ENNReal.ofReal_le_ofReal (le_max_left Ks 0)))
  have hg := guo (0+(q+1)) Ω μ F Φ w truth s (max Ks 0) σ₂ (by omega) hs hσ
    hΦ hw hwi hw₂ hws hmean hvar hmom
  filter_upwards [hg] with ω hguo hnoexit
  let v := φ ω
  have hloss := hguo.1
  have henergy := hguo.2
  let M : ℝ := ∑ i : Fin q, |(s₀ ω).2.2 i|
  have hM : 0≤M := Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have hhistory (i : Fin q) : |(s₀ ω).2.2 i|≤M:=
    by
    change |(s₀ ω).2.2 i|≤∑ j : Fin q, |(s₀ ω).2.2 j|
    exact Finset.single_le_sum (fun (j : Fin q) _=>abs_nonneg ((s₀ ω).2.2 j)) (Finset.mem_univ i)
  obtain ⟨B,hB0,hvb⟩ := fir_nonexit_regressor_bound b hB D δ M Y hδ hM hY truth
    (s₀ ω) (fun j => r j ω) (fun j => w j ω) (fun n => hrb n ω) hhistory hnoexit
  have hpred := closed_prediction_loss_from_fixed_prior 0 q truth (s₀ ω) (hS ω)
    (fun j => r j ω) (fun j => w j ω) B hvb hloss henergy
  have hlinear := (bounded_regressor_rates v B hB0 hvb).1
  have hfinite : ∃ K : ℝ, ∀ n, leverage (run n ω).1.2 (v n) ≤ K := by
    refine ⟨matrixAbsSum (s₀ ω).1.2⁻¹*B,fun n => ?_⟩
    rw [closed_information]
    apply (rls_leverage_coordinate_bound _ v (hS ω) n).trans
    exact mul_le_mul_of_nonneg_left (hvb n)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hgain (n : ℕ) : closedGain 0 q (run n ω) ≠ 0 :=
    (D.neighborhood _ ((hnoexit n).trans hδ)).1
  have hresid : (fun N => ∑ j ∈ Finset.range N, ε ω j^2) =O[atTop]
      (fun N => Real.log (Real.exp 1+regressorEnergy v N)) := by
    have hsq (j : ℕ) : ε ω j^2 = (v j ⬝ᵥ ((run j ω).1.1-truth))^2 :=
      closed_residual_prediction_square 0 q truth (s₀ ω)
        (fun j => r j ω) (fun j => w j ω) j (hgain j)
    simpa only [hsq] using hpred
  have hr0 : ∀ᶠ N in atTop, 0 ≤ regressorEnergy v N := Eventually.of_forall fun _ =>
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact ⟨hlinear,hfinite,hresid.trans (log_of_linear_energy (regressorEnergy v) atTop
    (Real.exp 1) (Real.one_le_exp (by norm_num)) hr0 hlinear tendsto_natCast_atTop_atTop)⟩

end GramCov.FirCooling
