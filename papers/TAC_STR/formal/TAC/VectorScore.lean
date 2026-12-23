import TAC.ArxDet
import TAC.ScoreLimit
import TAC.ArxActual
namespace TAC
open MeasureTheory Paper002 Paper002.Moment Filter
open scoped ENNReal ProbabilityTheory
set_option maxHeartbeats 1200000
-- main.tex 339–356. No boundedness hypothesis on the predictable vector.
theorem vector_unbounded {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d : ℕ} (F : Filtration ℕ m)
    (v : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ)
    (hv : ∀ n, Measurable[F n] (v n))
    (hw : ∀ n, Measurable[F (n+1)] (w (n+1)))
    (hmean : ∀ n, μ[w (n+1) | F n] =ᵐ[μ] fun _ => 0)
    (p K L δ : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (hK : 0 ≤ K) (hL : 0 < L) (hδ : 0 < δ)
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w (n+1) ω| ^ p)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K)
    (hs : (d : ℝ≥0∞) * (ENNReal.ofReal (smallConstant p) *
      ENNReal.ofReal (L^(1-p)/(p-1))) ≤ ENNReal.ofReal ((δ^3/2)^p/24)) :
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤ 1/24) ∧
      ∀ ω ∉ E, ∀ n, ‖WithLp.toLp 2 (predictableSum v w n ω)‖ ≤
        δ^3 * (L + ∑ j ∈ Finset.range n, ‖WithLp.toLp 2 (v j ω)‖^p * K) := by
  let P := fun ω (t : ℕ) => ∀ n ≤ t, (∀ j < n, ‖WithLp.toLp 2 (v j ω)‖ ≤ (t:ℝ)) →
    ‖WithLp.toLp 2 (predictableSum v w n ω)‖ ≤ δ^3 *
      (L + ∑ j ∈ Finset.range n, ‖WithLp.toLp 2 (v j ω)‖^p * K)
  have hp' (T : ℕ) : ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤ 1/24) ∧
      ∀ ω ∉ E, ∀ t ≤ T, P ω t := by
    let U := fun j => {ω | ‖WithLp.toLp 2 (v j ω)‖ ≤ (T:ℝ)}
    let u := fun j => (U j).indicator (v j)
    have hu (j) : Measurable[F j] (u j) := (hv j).indicator (measurableSet_le
      (euclidean_norm_measurable (mΩ:=F j) _ (hv j)) measurable_const)
    have hb (j) (i : Fin d) : ∃ B : ℝ, ∀ᵐ ω ∂μ, ‖u j ω i‖ ≤ B := by
      refine ⟨T,Eventually.of_forall fun ω => ?_⟩
      by_cases h : ω ∈ U j
      · rw [show u j ω = v j ω from Set.indicator_of_mem h _,Real.norm_eq_abs]
        exact (euclidean_coordinate_abs_le (v j ω) i).trans h
      · simp [u,h]
    obtain ⟨E,he,hpr,ha⟩ := arx_weighted_event μ F u w hu hw hmean p K L δ hp hp2 hK hL hδ hhigh hb hs
    refine ⟨E,he,hpr,fun ω hω t ht n hn h => ?_⟩
    have heq (j) (hj : j ∈ Finset.range n) : u j ω = v j ω :=
      Set.indicator_of_mem (show ω ∈ U j from (h j (Finset.mem_range.mp hj)).trans
        (by exact_mod_cast ht)) _
    have hx := ha ω hω n
    have heq' : predictableSum u w n ω = predictableSum v w n ω :=
      Finset.sum_congr rfl fun j hj => congrArg (fun b => w (j+1) ω • b) (heq j hj)
    rw [heq',Finset.sum_congr rfl (fun j hj => congrArg (fun b => ‖WithLp.toLp 2 b‖^p*K) (heq j hj))] at hx
    exact hx
  obtain ⟨E,he,hpr,ha⟩ := uniform_exception μ F (1/24) (by norm_num) P hp'
  refine ⟨E,he,hpr,fun ω hω n => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (∑ j ∈ Finset.range n, ‖WithLp.toLp 2 (v j ω)‖)
  exact ha ω hω (max n k) n (le_max_left _ _) fun j hj =>
    (Finset.single_le_sum (f:=fun i => ‖WithLp.toLp 2 (v i ω)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr hj)).trans (hk.le.trans (by exact_mod_cast le_max_right n k))

-- main.tex 348–356. The mixed scalar and all d coordinates share one exception.
theorem joint_mixed {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d : ℕ} (F : Filtration ℕ m) (t : ℕ)
    (v : ℕ → Ω → Vec d) (b w : ℕ → Ω → ℝ)
    (hv : ∀ j, Measurable[F (t+j)] (v j)) (hb : ∀ j, Measurable[F (t+j)] (b j))
    (hw : ∀ j, Measurable[F (j+1)] (w j))
    (hm : ∀ j, μ[w j | F j] =ᵐ[μ] fun _ => 0)
    (σ L δ : ℝ) (hL : 0 < L) (hd : 0 < δ)
    (hvar : ∀ i, positiveConditionalMoment (F i) μ (fun ω => ENNReal.ofReal (w i ω^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2))
    (hs : ((d+1:ℕ) : ℝ≥0∞) * (ENNReal.ofReal (smallConstant 2) *
      ENNReal.ofReal (L^(1-(2:ℝ))/(2-1))) ≤ ENNReal.ofReal ((δ^3/2)^(2:ℝ)/24)) :
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F t] ω ≤ 1/24) ∧
      ∀ ω ∉ E, ∀ n,
        let B := δ^3 * (L + ∑ j ∈ Finset.range n, (b j ω ^2 + ‖WithLp.toLp 2 (v j ω)‖^2)*σ^2)
        |∑ j ∈ Finset.range n, w (t+j) ω*b j ω| ≤ B ∧
        ‖WithLp.toLp 2 (∑ j ∈ Finset.range n, w (t+j) ω • v j ω)‖ ≤ B := by
  let u : ℕ → Ω → Vec (d+1) := fun j ω => Fin.cons (b j ω) (v j ω)
  let z := fun j => w (t+(j-1))
  have hu (j) : Measurable[F (t+j)] (u j) := by
    letI : MeasurableSpace Ω := F (t+j)
    apply measurable_pi_lambda
    intro i
    induction i using Fin.cases with
    | zero => simpa [u] using hb j
    | succ i => simpa [u] using (measurable_pi_apply i).comp (hv j)
  obtain ⟨E,he,hp,ha⟩ := vector_unbounded μ (restartedFiltration F t) u z hu
    (fun j => hw (t+j)) (fun j => hm (t+j)) 2 (σ^2) L δ (by norm_num) le_rfl
    (sq_nonneg _) hL hd (fun j => by simpa [z,Real.rpow_two] using (hvar (t+j)).le) hs
  refine ⟨E,he,hp,fun ω hω n => ?_⟩
  intro B
  have hnorm (a : ℝ) (x : Vec d) :
      ‖WithLp.toLp 2 (Fin.cons a x : Vec (d+1))‖^2 = a^2 + ‖WithLp.toLp 2 x‖^2 := by
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs]
  have hh := ha ω hω n
  simp only [Real.rpow_two,u,hnorm] at hh
  have hsum : predictableSum u z n ω = (Fin.cons (∑ j ∈ Finset.range n, w (t+j) ω*b j ω)
      (∑ j ∈ Finset.range n, w (t+j) ω • v j ω) : Vec (d+1)) := by
    ext i
    induction i using Fin.cases <;> simp [predictableSum,u,z,Finset.sum_apply]
  have hx := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [show predictableSum _ z n ω = _ from hsum,hnorm] at hx
  have hB : 0 ≤ B := (norm_nonneg _).trans hh
  constructor
  · apply le_of_sq_le_sq _ hB
    rw [sq_abs]
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hx
  · exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hx) hB
end TAC
