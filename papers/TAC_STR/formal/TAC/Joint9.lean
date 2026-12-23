import TAC.Cooling9
import TAC.WindowJoin9
import TAC.VectorScore
import Paper.LSProbability
namespace TAC
open Paper002 Paper002.Moment MeasureTheory Filter Matrix GramCov.NoiseSquare
open scoped MatrixOrder ProbabilityTheory ENNReal Topology
set_option maxHeartbeats 3200000
universe u

-- main.tex 332–341. Uniform threshold before choosing a restart stratum.
theorem square_threshold (a δ : ℝ) (ha : 1 < a) (hd : 0 < δ) :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ L ≥ J,
    ENNReal.ofReal (smallConstant a) * ENNReal.ofReal (L^(1-a)/(a-1)) ≤
      ENNReal.ofReal ((δ^3/2)^a/24) := by
  have ht : Tendsto (fun x : ℝ => (smallConstant a) * (x^(1-a)/(a-1))) atTop (𝓝 0) := by
    simpa [neg_sub] using ((tendsto_rpow_neg_atTop (sub_pos.mpr ha)).div_const (a-1)).const_mul (smallConstant a)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by positivity : 0 < (δ^3/2)^a/24)))
  refine ⟨max 1 N,le_max_left _ _,fun L h => ?_⟩
  have hl : 1 ≤ L := (le_max_left _ _).trans h
  rw [← ENNReal.ofReal_mul' (div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith))]
  exact ENNReal.ofReal_le_ofReal (hN _ ((le_max_right _ _).trans h)).le

-- main.tex 315–341. Apply the centered-square inequality to the actual tail.
theorem square_good (ν σ δ : ℝ) (k : ℕ) (hs : 2 < ν) (hd : 0 < δ) :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ L ≥ J, ∀ {Ω : Type u} [_m : MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (r w : ℕ → Ω → ℝ)
      (hr : ∀ i, Measurable (r i)) (hw : ∀ i, Measurable (w i)) (n : ℕ),
      let F := fullReferenceFiltration r w hr hw
      (∀ i, positiveConditionalMoment (F i) μ (fun ω => ENNReal.ofReal (w i ω^2))
        =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) →
      ∃ U : Set Ω, MeasurableSet U ∧
      (∀ᵐ ω ∂μ, 23/24 ≤ μ[U.indicator (fun _ => (1:ℝ)) | F n] ω) ∧
      ∀ ω ∈ U, ω ∈ levels μ r w hr hw ν k → ∀ t,
        |∑ j ∈ Finset.range t, (w (n+j) ω^2-σ^2)| ≤ δ^2*(L+t) := by
  let a := min (ν/2) 2
  have ha : 1 < a := lt_min (by linarith) (by norm_num)
  let D := centeredMomentConstant (σ^2) a * (1+k)
  have hD : 0 ≤ D := by unfold D centeredMomentConstant; positivity
  let ε := min 1 (δ^2/(1+D))
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε^3*(1+D) ≤ δ^2 := by
    have h := pow_le_of_le_one he.le (show ε ≤ 1 from min_le_left _ _) (by decide : (3:ℕ) ≠ 0)
    exact (le_div_iff₀ (by positivity)).mp (h.trans (min_le_right _ _))
  obtain ⟨J,hJ,h⟩ := square_threshold a ε ha he
  refine ⟨J,hJ,?_⟩
  intro L hL Ω m μ inst r w hr hw n F hv
  have hl : 0 < L := by linarith
  obtain ⟨E,hm,hp,hu⟩ := restart_square μ F n w (fun _ _ => 1)
    (full_reference_innovation_measurable r w hr hw) σ ν a k L ε ha (min_le_right _ _)
    (by linarith [show a ≤ ν/2 from min_le_left _ _]) (Nat.cast_nonneg _) hl he
    (fun _ => measurable_const) (fun _ _ => ⟨zero_le_one,le_rfl⟩) hv (h L hL)
  refine ⟨Eᶜ,hm.compl,?_,?_⟩
  · filter_upwards [hp,conditional_complement (F n) μ (F.le _) E hm] with ω hx hy
    rw [hy]
    linarith
  intro ω hx hg t
  have hh := hu ω hx (fun j => (hg (n+j)).2) t
  simp only [mul_one,one_mul,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ L+t)))
  change ε^3*(L+t*D) ≤ _
  linarith only [mul_nonneg (pow_nonneg he.le 3) (add_nonneg (Nat.cast_nonneg t) (mul_nonneg hD hl.le))]

-- main.tex 322, 521–530. Both path properties are uniform in the horizon.
def window_test (p q : ℕ) (θ : Vec (p+(q+1))) (u : ClosedState p q)
    (r w : ℕ → ℝ) (c R δ : ℝ) : Prop :=
        let d := p+(q+1)
        let h := p+q
        let a := fun j => (closedRun p q θ u r w j).1.1
        let v := referenceRow p q θ r
        let A := fun j => noiseRow p q (a j)
        let X := fun j => v j + A j *ᵥ (fun i => w (j+i.val))
        ∀ (T : ℕ) (ℓ : ℕ → ℝ) (B : ℕ → Mat d),
        (∀ j, 0 < ℓ j) →
        (∀ j < T, ℓ j * coordinateSquare (a j-θ) ≤ energy (B j) (a j-θ)) →
        (∀ j < T, energy (B j) (a j-θ) < δ^2*ℓ j/4) →
        ∀ x : Vec d,
        c * (∑ j ∈ Finset.range (T-h), ((x ⬝ᵥ v j)^2 + coordinateSquare ((A j)ᵀ *ᵥ x))) ≤
          R * coordinateSquare x + ∑ j ∈ Finset.range (T-h), (x ⬝ᵥ X j)^2

theorem joint_window (p q : ℕ) (θ : Vec (p+(q+1))) (hp : 0 < p)
    (ν σ : ℝ) (k : ℕ) (hs : 2 < ν) (hσ : 0 < σ^2) :
    ∃ c R : ℝ, 0 < c ∧ 0 ≤ R ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ J : ℝ, 1 ≤ J ∧
    ∀ {Ω : Type u} [_m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (r w : ℕ → Ω → ℝ) (hr : ∀ i, Measurable (r i)) (hw : ∀ i, Measurable (w i))
      (u : ClosedState p q) (n : ℕ),
      let F := fullReferenceFiltration r w hr hw
      (∀ i, μ[w i | F i] =ᵐ[μ] fun _ => 0) →
      (∀ i, positiveConditionalMoment (F i) μ (fun ω => ENNReal.ofReal (w i ω^2))
        =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) →
      ∃ C : Set Ω, MeasurableSet C ∧
      (∀ᵐ ω ∂μ, 5/6 ≤ μ[C.indicator (fun _ => (1:ℝ)) | F n] ω) ∧
      ∀ ω ∈ C, ω ∈ levels μ r w hr hw ν k →
        window_test p q θ (closedRun p q θ u (fun i => r i ω) (fun i => w i ω) n)
          (fun i => r (n+i) ω) (fun i => w (n+i) ω) c R δ ∧
        ∀ L ≥ J, ∀ t, |∑ j ∈ Finset.range t, (w (n+j) ω^2-σ^2)| ≤ δ^2*(L+t) := by
  obtain ⟨c,R,hc,hr',hw'⟩ := stopped_window.{u} p q θ (by omega) ν σ k hs hσ
  refine ⟨c,R,hc,hr',?_⟩
  intro δ hd hd1
  obtain ⟨J,hJ,hu⟩ := square_good.{u} ν σ δ k hs hd
  refine ⟨J,hJ,?_⟩
  intro Ω m μ inst r w hr hw u n F hm hv
  obtain ⟨A,ha,pa,ea⟩ := hw' μ r w hr hw u n hm hv
  obtain ⟨B,hb,pb,eb⟩ := hu J le_rfl μ r w hr hw n hv
  refine ⟨A ∩ B,ha.inter hb,?_,?_⟩
  · have hh := GramCov.PredictableClock.conditional_intersection_lower (F n) μ (F.le _) A B ha hb
      (1/8) (1/24) (by norm_num; exact pa) (by norm_num; exact pb)
    norm_num at hh
    exact hh
  intro ω hω hg
  refine ⟨fun T ℓ M => ea ω hω.1 hg T δ ℓ M hd.le hd1,fun L hl t => ?_⟩
  exact (eb ω hω.2 hg t).trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
end TAC
