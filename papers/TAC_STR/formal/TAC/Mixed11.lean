import TAC.ImpulseBound
namespace TAC
open MeasureTheory Paper002 Paper002.Moment Filter Matrix Paper002.Moment.BurstWindow
open scoped ENNReal ProbabilityTheory
set_option maxHeartbeats 1800000
noncomputable section
-- main.tex 288–300. The vector disturbance uses the scalar filter in each coordinate.
def perturb11 (p q : ℕ) (θ : Vec (p+(q+1))) (c e : ℕ → ℝ) (j : ℕ) : Vec (p+(q+1)) :=
  fun i => PowerSeries.coeff j (PowerSeries.mk c *
    (symbolMap p q θ (Pi.single i 1) : PowerSeries ℝ) * PowerSeries.mk e)

theorem perturb_energy (p q : ℕ) (θ : Vec (p+(q+1))) (c : ℕ → ℝ)
    (hc : Summable fun i => |c i|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : ℕ → ℝ) (n : ℕ),
      ∑ j ∈ Finset.range n, ‖WithLp.toLp 2 (perturb11 p q θ c e j)‖^2 ≤
      C * ∑ j ∈ Finset.range n, e j^2 := by
  let P := fun i : Fin (p+(q+1)) => symbolMap p q θ (Pi.single i 1)
  let f := fun i n => PowerSeries.coeff n (PowerSeries.mk c * (P i : PowerSeries ℝ))
  refine ⟨∑ i, (∑' j, |f i j|)^2,Finset.sum_nonneg fun _ _ => sq_nonneg _,?_⟩
  intro e n
  simp_rw [← coordinate_square_euclidean,coordinateSquare]
  rw [Finset.sum_comm,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hf : Summable fun j => |f i j| :=
    (impulse_bound _ (P i) (symbol_degree p q θ (Pi.single i 1)) c hc).1
  have h := GramCov.RecordMeasure.summable_convolution_prefix_energy (f i) e hf n
  have he : PowerSeries.mk (f i) = PowerSeries.mk c * (P i : PowerSeries ℝ) := by
    ext j
    simp [f]
  rw [he] at h
  exact h

theorem perturb_adapted {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration ℕ m)
    (p q t : ℕ) (θ : Vec (p+(q+1))) (c : ℕ → ℝ) (e : ℕ → Ω → ℝ)
    (he : ∀ j, Measurable[F (t+j)] (e j)) (j : ℕ) :
    Measurable[F (t+j)] (fun ω => perturb11 p q θ c (fun i => e i ω) j) := by
  letI : MeasurableSpace Ω := F (t+j)
  apply measurable_pi_lambda
  intro i
  simp only [perturb11,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk]
  exact Finset.measurable_sum _ fun l _ =>
    measurable_const.mul ((he (j-l)).mono (F.mono (by omega)) le_rfl)

open GramCov.NoiseSquare
-- main.tex 342–356. One joint martingale for the actual scalar and vector errors.
theorem restart_perturb {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (hI : s.1.2.PosDef) (r w : ℕ → Ω → ℝ) (hr : ∀ i, Measurable (r i)) (hw : ∀ i, Measurable (w i))
    (σ ν : ℝ) (hν : 2 < ν) (k : ℕ) (c : ℕ → ℝ) (hc : Summable fun i => |c i|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℕ) (L δ : ℝ), 0 < L → 0 < δ →
    let f := fullReferenceFiltration r w hr hw
    let a := min (ν/2) 2
    let h := fun j ω => leverage
      (closedRun p q θ s (fun l => r l ω) (fun l => w l ω) (t+j)).1.2
      (closedTrajectory p q θ s (fun l => r l ω) (fun l => w l ω) (t+j))
    let e := fun j ω => closedResidual p q θ s (fun l => r l ω) (fun l => w l ω) (t+j)
    let d := fun j ω => perturb11 p q θ c (fun i => e i ω) j
    let run := fun ω => closedRun p q θ s (fun l => r l ω) (fun l => w l ω)
    let V := fun ω i => energy (run ω i).1.2 ((run ω i).1.1 - θ)
    (∀ i, μ[w i | f i] =ᵐ[μ] fun _ => 0) →
    2*δ^3*((1+C)*σ^2) ≤ 1/4 →
    ((p+(q+1)+1:ℕ) : ℝ≥0∞) * (ENNReal.ofReal (smallConstant 2) * ENNReal.ofReal (L^(1-(2:ℝ))/(2-1))) ≤
      ENNReal.ofReal ((δ^3/2)^(2:ℝ)/24) →
    (∀ i, positiveConditionalMoment (f i) μ (fun ω => ENNReal.ofReal (w i ω^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) →
    ENNReal.ofReal (smallConstant a) * ENNReal.ofReal (L^(1-a)/(a-1)) ≤
      ENNReal.ofReal ((δ^3/2)^a/24) →
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | f t] ω ≤ 1/12) ∧
      ∀ ω ∉ E, ω ∈ levels μ r w hr hw ν k → (∀ i, closedGain p q (run ω i) ≠ 0) → ∀ n, (∀ j < n, h j ω ≤ 1) →
        ‖WithLp.toLp 2 (∑ j ∈ Finset.range n, w (t+j) ω • d j ω)‖ ≤
          δ^3*(L + (1+C)*σ^2*(∑ j ∈ Finset.range n, e j ω ^2)) ∧
        (∑ j ∈ Finset.range n, ‖WithLp.toLp 2 (d j ω)‖^2) ≤ C*(∑ j ∈ Finset.range n, e j ω ^2) ∧
        (∑ j ∈ Finset.range n, h j ω * w (t+j) ω^2) ≤
          δ^3*L + (σ^2+δ^3*(centeredMomentConstant (σ^2) a * (1+k))) *
          (2 * Real.log ((run ω (t+n)).1.2.det / (run ω t).1.2.det)) ∧
        V ω (t+n) + (∑ j ∈ Finset.range n, e j ω ^2)/4 ≤ V ω t +
          3*δ^3*L + (σ^2+δ^3*(centeredMomentConstant (σ^2) a * (1+k))) *
          (2 * Real.log ((closedRun p q θ s (fun l => r l ω) (fun l => w l ω) (t+n)).1.2.det /
            (closedRun p q θ s (fun l => r l ω) (fun l => w l ω) t).1.2.det)) := by

  obtain ⟨C,hC,hpert⟩ := perturb_energy p q θ c hc
  refine ⟨C,hC,?_⟩
  intro t L δ hL hδ f a h e d run V hm hd h2 hv hs
  let b := fun j ω => e j ω / (1+h j ω)
  have hb (j) : Measurable[f (t+j)] (b j) := by
    have hp := closed_phi_adapted p q θ s r w hr hw (t+j)
    have hu := closed_run_adapted p q θ s r w hr hw (t+j)
    have her := closed_residual_adapted p q θ s r w hr hw (t+j)
    letI : MeasurableSpace Ω := f (t+j)
    have hh : Measurable (h j) := measurable_dot_product _ _ _ hp (measurable_matrix_mulVec _ _ _
      ((measurable_matrix_inverse _).comp hu.fst.snd) hp)
    exact her.div (measurable_const.add hh)
  obtain ⟨E,he,pe,ae⟩ := weighted_restart μ t p q θ s hI r w hr hw σ ν L δ hν hL hδ k hv hs
  obtain ⟨D,hdm,pd,ad⟩ := joint_mixed μ f t d b w
    (perturb_adapted f p q t θ c e (fun j => closed_residual_adapted p q θ s r w hr hw (t+j))) hb (full_reference_innovation_measurable r w hr hw)
    hm σ L δ hL hδ hv h2
  refine ⟨E ∪ D,he.union hdm,?_,?_⟩
  · have hi := (integrable_const (μ:=μ) (1:ℝ)).indicator he
    have hj := (integrable_const (μ:=μ) (1:ℝ)).indicator hdm
    have hle : (E ∪ D).indicator (fun _ => (1:ℝ)) ≤ᵐ[μ]
        E.indicator (fun _ => (1:ℝ)) + D.indicator (fun _ => (1:ℝ)) := by
      apply Eventually.of_forall
      intro ω
      by_cases hx : ω ∈ E <;> by_cases hy : ω ∈ D <;> simp [Set.indicator,hx,hy]
    filter_upwards [pe,pd,condExp_mono (m:=f t) ((integrable_const _).indicator (he.union hdm))
      (hi.add hj) hle,condExp_add hi hj (f t)] with ω hx hy hu hz
    rw [hz,Pi.add_apply] at hu
    linarith
  · intro ω hω hg hgain n hn
    have hx := ae ω (fun hx => hω (Or.inl hx)) hg n hn
    have hy := neg_le_abs _ |>.trans (ad ω (fun hy => hω (Or.inr hy)) n).1
    have hz : V ω (t+n) + (∑ j ∈ Finset.range n, e j ω ^2)/2 ≤
        V ω t + (∑ j ∈ Finset.range n, h j ω * w (t+j) ω^2) -
        2*(∑ j ∈ Finset.range n, w (t+j) ω*b j ω) :=
      lyapunov_prefix t p q θ s hI _ _ n hgain hn
    have hu : ∑ j ∈ Finset.range n, b j ω ^2 * σ^2 ≤
        (∑ j ∈ Finset.range n, e j ω ^2)*σ^2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hp : 0 ≤ h j ω := leverage_nonnegative _ _ (closed_information_positive p q θ s hI _ _ _)
      unfold b
      rw [div_pow]
      exact div_le_self (sq_nonneg _) (by nlinarith)
    have hr0 : 0 ≤ ∑ j ∈ Finset.range n, e j ω ^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hp := hpert (fun i => e i ω) n
    have hd' : ∑ j ∈ Finset.range n, ‖WithLp.toLp 2 (d j ω)‖ ^2 ≤ C*(∑ j ∈ Finset.range n, e j ω ^2) := hp
    have hu' : (∑ j ∈ Finset.range n, (b j ω ^2 + ‖WithLp.toLp 2 (d j ω)‖^2)*σ^2) ≤
        (1+C)*σ^2*(∑ j ∈ Finset.range n, e j ω ^2) := by
      simp_rw [add_mul,Finset.sum_add_distrib]
      rw [← Finset.sum_mul,← Finset.sum_mul]
      rw [← Finset.sum_mul] at hu
      linarith only [hu,mul_le_mul_of_nonneg_right hd' (sq_nonneg σ)]
    refine ⟨(ad ω (fun hy => hω (Or.inr hy)) n).2.trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu') (by positivity)),hd',hx,?_⟩
    linarith only [hx,hy,hz,mul_le_mul_of_nonneg_left hu' (show 0 ≤ δ^3 by positivity),
      mul_le_mul_of_nonneg_right hd hr0]
end

open scoped Topology
-- main.tex 332–356. Dimension cost in the joint martingale is absorbed at large restart scales.
theorem perturb_threshold (d : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ L ≥ J,
    (d:ℝ≥0∞) * (ENNReal.ofReal (smallConstant 2) * ENNReal.ofReal (L^(1-(2:ℝ))/(2-1))) ≤
      ENNReal.ofReal ((δ^3/2)^(2:ℝ)/24) := by
  let a : ℝ := 2
  have ha : 1 < a := by norm_num [a]
  have ht : Tendsto (fun x : ℝ => (d:ℝ) * ((smallConstant a) * (x^(1-a)/(a-1)))) atTop (𝓝 0) := by
    simpa [neg_sub] using (((tendsto_rpow_neg_atTop (sub_pos.mpr ha)).div_const (a-1)).const_mul (smallConstant a)).const_mul (d:ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by positivity : 0 < (δ^3/2)^a/24)))
  refine ⟨max 1 N,le_max_left _ _,fun L h => ?_⟩
  have hl : 1 ≤ L := (le_max_left _ _).trans h
  rw [← ENNReal.ofReal_mul' (div_nonneg (Real.rpow_nonneg (by linarith) _) (by norm_num)),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
  exact ENNReal.ofReal_le_ofReal (hN _ ((le_max_right _ _).trans h)).le

theorem perturb_projection (p q : ℕ) (θ x : Vec (p+(q+1))) (c e : ℕ → ℝ) (j : ℕ) :
    x ⬝ᵥ perturb11 p q θ c e j = PowerSeries.coeff j (PowerSeries.mk c *
      (symbolMap p q θ x : PowerSeries ℝ) * PowerSeries.mk e) := by
  let f : Vec (p+(q+1)) →ₗ[ℝ] ℝ := {
    toFun := fun y => PowerSeries.coeff j (PowerSeries.mk c *
      (symbolMap p q θ y : PowerSeries ℝ) * PowerSeries.mk e)
    map_add' := by intros; simp [mul_add,add_mul]
    map_smul' := by
      intro a u
      simp only [map_smul,Polynomial.smul_eq_C_mul,Polynomial.coe_mul,Polynomial.coe_C,
        RingHom.id_apply,smul_eq_mul]
      rw [mul_left_comm (PowerSeries.mk c), mul_assoc, PowerSeries.coeff_C_mul] }
  have hx : ∑ i, x i • (Pi.single i 1 : Vec (p+(q+1))) = x := by
    ext i; simp [Finset.sum_apply,Pi.single_apply]
  change x ⬝ᵥ (fun i => f (Pi.single i 1)) = f x
  conv_rhs => rw [← hx,map_sum]
  simp [dotProduct]
end TAC
