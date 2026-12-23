import Paper.AuxiliaryLog
namespace TAC.Blocks
open GramCov.BlockLower GramCov.AuxiliaryScore Real MeasureTheory ProbabilityTheory Filter Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory
set_option maxHeartbeats 1000000
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

-- main.tex 404–416. Clip a normalized block, retaining half of its mean.
theorem clip_drift (m : MeasurableSpace Ω) (Y : Ω → ℝ)
    (p K B : ℝ) (hp : 1 < p) (hB : 0 < B) (hb : 2*K ≤ B^(p-1))
    (hy : ∀ ω, 0 ≤ Y ω) (hi : Integrable Y μ) (hj : Integrable (fun ω => Y ω ^ p) μ)
    (ha : ∀ᵐ ω ∂μ, 1 ≤ μ[Y|m] ω)
    (hc : ∀ᵐ ω ∂μ, μ[fun x => Y x ^ p | m] ω ≤ K) :
    ∀ᵐ ω ∂μ, 1/2 ≤ μ[fun x => min (Y x) B | m] ω := by
  let R := B^(p-1)
  have hr : 0 < R := by unfold R; positivity
  have ht : ∀ᵐ x ∂μ, Y x ≤ min (Y x) B + R⁻¹ * Y x^p := by
    filter_upwards with x
    rcases le_total (Y x) B with h|h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (rpow_nonneg (hy x) _))
    rw [min_eq_right h]
    apply le_add_of_nonneg_of_le hB.le
    rw [le_inv_mul_iff₀ hr]
    calc
      _ ≤ Y x^(p-1)*Y x := mul_le_mul_of_nonneg_right
        (rpow_le_rpow hB.le h (by linarith)) (hy x)
      _ = _ := by rw [← rpow_add_one (by linarith : 0 < Y x).ne',sub_add_cancel]
  have hh := hi.inf (integrable_const (μ:=μ) B)
  filter_upwards [ha,hc,condExp_smul (μ:=μ) R⁻¹ (fun x => Y x^p) m,condExp_mono (m:=m) hi (hh.add (hj.const_mul R⁻¹)) ht,
    condExp_add hh (hj.const_mul R⁻¹) m] with ω h1 h2 h0 h3 h4
  rw [h4,Pi.add_apply] at h3
  change μ[fun x => R⁻¹ * Y x ^ p | m] ω = R⁻¹ * μ[fun x => Y x ^ p | m] ω at h0
  change μ[Y|m] ω ≤ μ[Y ⊓ (fun _ => B) | m] ω + μ[fun x => R⁻¹ * Y x ^ p | m] ω at h3
  have h5 : R⁻¹ * μ[fun x => Y x ^ p | m] ω ≤ 1/2 :=
    (inv_mul_le_iff₀ hr).mpr (by unfold R; linarith)
  change 1/2 ≤ μ[Y ⊓ (fun _ => B) | m] ω
  linarith

-- main.tex 412–416. Uniform constant from the second half of each complete block.
theorem variance_sum (n : ℕ) (hn : 4 ≤ n) (σ : ℝ) (f : ℕ → ℝ)
    (hf : ∀ t ∈ Finset.Ico ((3*n+1)/2) (2*n+1),
      σ^4*((t:ℝ)-n-1) ≤ (t:ℝ)^2 * f t) :
    σ^4/32 ≤ ∑ t ∈ Finset.Ico ((3*n+1)/2) (2*n+1), f t := by
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have h (t) (ht : t ∈ Finset.Ico ((3*n+1)/2) (2*n+1)) : σ^4/(16*n) ≤ f t := by
    have ha := hf t ht
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp ht
    have ht1 : 3*(n:ℝ) ≤ 2*t := by exact_mod_cast (by omega : 3*n ≤ 2*t)
    have ht2 : (t:ℝ) ≤ 2*n := by exact_mod_cast (by omega : t ≤ 2*n)
    have h1 := mul_le_mul_of_nonneg_left (show (n:ℝ)/4 ≤ t-n-1 by linarith) (show 0 ≤ σ^4 by positivity)
    have ht3 : 0 < (t:ℝ)^2 := sq_pos_of_pos (by linarith)
    apply le_of_mul_le_mul_left _ ht3
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 16*(n:ℝ))]
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ht2 2)
      (show 0 ≤ σ^4 by positivity),mul_le_mul_of_nonneg_right (h1.trans ha) (Nat.cast_nonneg n)]
  refine le_trans ?_ (Finset.sum_le_sum h)
  rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ (by linarith : 0 < 16*(n:ℝ))]
  have hcard : (n:ℝ) ≤ 2*((2*n+1-(3*n+1)/2:ℕ):ℝ) := by exact_mod_cast (by omega : n ≤ 2*(2*n+1-(3*n+1)/2))
  nlinarith only [mul_le_mul_of_nonneg_right hcard (show 0 ≤ σ^4 by positivity)]

-- main.tex 404–416. Y is the normalized block mass. No bound on the
-- unnormalized conditional mean from above is needed.
theorem lower {p K B a : ℝ} (hp : 1 < p) (hk : 2*K ≤ B^(p-1))
    (hb : 0 < B) (ha : 0 < a) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (F : Filtration ℕ mΩ) (N : ℕ) (H : ℝ)
      (W Y : ℕ → Ω → ℝ),
      0 < N → 0 < H → (N:ℝ) ≤ 2*H →
      (∀ j, Measurable[F (dyadicTime N (j+1))] (Y j)) →
      (∀ j ω, 0 ≤ Y j ω) →
      (∀ j, Integrable (Y j) μ) →
      (∀ j, Integrable (fun ω => Y j ω ^ p) μ) →
      (∀ j, ∀ᵐ ω ∂μ, 1 ≤ μ[Y j | F (dyadicTime N j)] ω) →
      (∀ j, ∀ᵐ ω ∂μ, μ[fun x => Y j x ^ p | F (dyadicTime N j)] ω ≤ K) →
      (∀ j ω, a * Y j ω ≤ blockMass (fun t => if N ≤ t then (W t ω)^2 else 0) N j) →
      ∃ E : Set Ω, MeasurableSet E ∧
        (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤ 1/8) ∧
        ∀ ω ∉ E, ∀ T : ℕ, (1/4)/Real.log 2 * Real.log (1+T/H) -
          (R+1/2+(1/4)/Real.log 2 * Real.log (1+2)) ≤
          a⁻¹ * ∑ t ∈ Finset.range T, if N ≤ t then (W t ω)^2 else 0 := by
  obtain ⟨R,hr,ht⟩ := positive_drift_initial_high_probability μ 2 (B^2) (1/2) (1/8)
    (by norm_num) le_rfl (sq_nonneg _) (by norm_num) (by norm_num)
  refine ⟨R,hr,?_⟩
  intro F N H W Y hn hh hnh hm hy hi hj hd hc hg
  let G := dyadicFiltration F N
  let X := fun j ω => min (Y j ω) B
  have hx (j) : Measurable[G (j+1)] (X j) := (hm j).min measurable_const
  have hmom (j) : positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|X j ω|^(2:ℝ)))
      ≤ᵐ[μ] fun _ => ENNReal.ofReal (B^2) := by
    apply positive_moment_le_of_integrals _ μ (F.le _) _
      _ (((continuous_abs.measurable.comp ((hx j).mono (G.le _) le_rfl)).pow_const _).ennreal_ofReal)
      measurable_const
    intro S hS
    apply lintegral_mono
    intro ω
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_two,Function.comp_apply,sq_abs]
    exact pow_le_pow_left₀ (le_min (hy j ω) hb.le) (min_le_right _ _) _
  have h := ht G _ (dyadic_filtration_initial_le F N) X hx hmom
    (fun j => clip_drift μ _ (Y j) p K B hp hb hk (hy j) (hi j) (hj j) (hd j) (hc j))
  refine ⟨_,?_,h,?_⟩
  · rw [Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_lt (Finset.measurable_sum _ fun j _ =>
      (hx j).mono (G.le _) le_rfl) measurable_const
  intro ω hω T
  let e := fun t => if N ≤ t then (W t ω)^2 else 0
  have he (t) : 0 ≤ e t := by unfold e; split <;> positivity
  have hu (n : ℕ) : 1/4 * n - (R+1/4) ≤ ∑ j ∈ Finset.range n, blockMass (fun t => a⁻¹*e t) N j := by
    have hv : (1/2:ℝ)/2 * n - (R+1/2/2) ≤ ∑ j ∈ Finset.range n, X j ω :=
      le_of_not_gt (fun hz => hω ⟨n,hz⟩)
    refine le_trans (by linarith : 1/4 * (n:ℝ) - (R+1/4) ≤ ∑ j ∈ Finset.range n, X j ω) ?_
    refine Finset.sum_le_sum fun j _ => ?_
    rw [blockMass,← Finset.mul_sum]
    exact (min_le_left _ _).trans ((le_inv_mul_iff₀ ha).mpr (hg j ω))
  have hl := actual_energy_log_lower (fun t => a⁻¹*e t) (fun t => mul_nonneg (by positivity) (he t))
    N hn (1/4) (R+1/4) H 2 (by norm_num) (by linarith) hh (by norm_num) hnh hu T
  rw [← Finset.mul_sum,show R+1/4+1/4 = R+1/2 by ring] at hl
  exact hl

-- main.tex 407–414. Conditional Jensen on the actual normalized weighted block.
theorem weighted_moment (m : MeasurableSpace Ω) (p K : ℝ) (hp : 1 < p)
    (I : Finset ℕ) (a X : ℕ → Ω → ℝ)
    (ha : ∀ i, Measurable[m] (a i)) (h0 : ∀ i ω, 0 ≤ a i ω)
    (hs : ∀ ω, ∑ i ∈ I, a i ω = 1)
    (hi : ∀ i, Integrable (fun ω => |X i ω| ^ p) μ)
    (hj : ∀ i, Integrable (a i * (fun ω => |X i ω| ^ p)) μ)
    (hk : ∀ i, ∀ᵐ ω ∂μ, μ[fun x => |X i x| ^ p | m] ω ≤ K)
    (hz : Integrable (fun ω => |∑ i ∈ I, a i ω * X i ω| ^ p) μ) :
    ∀ᵐ ω ∂μ, μ[fun x => |∑ i ∈ I, a i x * X i x| ^ p | m] ω ≤ K := by
  let Z := fun i => a i * (fun ω => |X i ω| ^ p)
  have he (i) : ∀ᵐ ω ∂μ, μ[Z i|m] ω ≤ a i ω * K := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (ha i).stronglyMeasurable
      (hj i) (hi i),hk i] with ω h h'
    exact h.le.trans (mul_le_mul_of_nonneg_left h' (h0 i ω))
  have hle : (fun ω => |∑ i ∈ I, a i ω * X i ω| ^ p) ≤ᵐ[μ] ∑ i ∈ I, Z i := by
    filter_upwards with ω
    have hx := finite_weighted_power I (fun i => a i ω) (fun i => X i ω) p hp.le
    simpa only [Finset.sum_apply,Z,Pi.mul_apply,abs_of_nonneg (h0 _ ω),hs,Real.one_rpow,one_mul] using hx
  have hu : Integrable (∑ i ∈ I, Z i) μ := by
    rw [show (∑ i ∈ I, Z i) = fun ω => ∑ i ∈ I, Z i ω by ext ω; simp]
    exact integrable_finset_sum I (fun i _ => hj i)
  filter_upwards [condExp_mono (m:=m) hz hu hle,
    condExp_finset_sum (s:=I) (f:=Z) (fun i _ => hj i) m,ae_all_iff.mpr he] with ω h hsum hall
  refine h.trans (hsum.le.trans ?_)
  rw [Finset.sum_apply]
  exact (Finset.sum_le_sum (fun i _ => hall i)).trans_eq (by rw [← Finset.sum_mul,hs,one_mul])

-- main.tex 404–410. Start the noise product at the second increment. The first
-- coefficient already belongs to the initial field and enters the reference sum.
theorem adjacent_power (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hw : ∀ j, Measurable[F (j+1)] (w j))
    (hmean : ∀ j, μ[w j | F j] =ᵐ[μ] fun _ => 0)
    (p K : ℝ) (hp : 2 < p) (hK : 0 ≤ K)
    (hhigh : ∀ j, positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal (|w j ω| ^ p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal K) (N : ℕ) :
    positiveConditionalMoment (F 0) μ
      (fun ω => ENNReal.ofReal (|∑ j ∈ Finset.range N,
        (if j = 0 then 0 else w (j-1) ω)*w j ω| ^ p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal ((2 * taylorConstant p * ((1+2*taylorConstant p) ^ (p-2)+1)) *
        (K*K) * ((N : ℝ)+1) ^ (p/2)) := by
  let q := fun (j : ℕ) (ω : Ω) => if j = 0 then 0 else w (j-1) ω
  let D := fun j ω => q j ω*w j ω
  have hq (j : ℕ) : Measurable[F j] (q j) := by
    cases j with
    | zero => simp [q]
    | succ j => simpa [q] using hw j
  have hD (j : ℕ) : Measurable[F (j+1)] (D j) :=
    ((hq j).mono (F.mono (Nat.le_succ j)) le_rfl).mul (hw j)
  have ht (j) := positive_moment_bound_tower (F 0) (F j) μ (F.mono (Nat.zero_le _)) (F.le _)
    _ (((continuous_abs.measurable.comp ((hw j).mono (F.le (j+1)) le_rfl)).pow_const p).ennreal_ofReal)
    (ENNReal.ofReal K) (hhigh j)
  have hpure (j : ℕ) : positiveConditionalMoment (F 0) μ
      (fun ω => ENNReal.ofReal (|D j ω|^p)) ≤ᵐ[μ] fun _ => ENNReal.ofReal (K*K) := by
    apply initial_product_power_bound μ F (q j) (w j) j p K K hK (hq j)
      ((hw j).mono (F.le (j+1)) le_rfl) (hhigh j)
    cases j with
    | succ j => simpa [q,Function.comp_def] using ht j
    | zero =>
      apply positive_moment_le_of_integrals _ μ (F.le _) _ _ (by simp [q]) measurable_const
      intro S hS
      simp [q,Real.zero_rpow (show p ≠ 0 by linarith)]
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ p)
  have hm (j : ℕ) : μ[D j | F j] =ᵐ[μ] fun _ => 0 := by
    have hd := memLp_of_positive_power_bound (F 0) μ (F.le 0) (D j)
      ((hD j).mono (F.le (j+1)) le_rfl) p (K*K) (by linarith) (hpure j)
    have hw' := memLp_of_positive_power_bound (F 0) μ (F.le 0) (w j)
      ((hw j).mono (F.le (j+1)) le_rfl) p K (by linarith) (ht j)
    have he := condExp_mul_of_stronglyMeasurable_left (hq j).stronglyMeasurable
      (hd.integrable hp1) (hw'.integrable hp1)
    filter_upwards [he,hmean j] with ω he hz
    simpa only [Pi.mul_apply,hz,mul_zero] using he
  exact conditional_martingale_power_moment μ F D p (K*K) hp (by positivity) hD hm hpure N
end TAC.Blocks
