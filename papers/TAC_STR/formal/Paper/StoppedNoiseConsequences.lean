import Paper.StoppedPredictability

set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
open scoped BigOperators ENNReal ProbabilityTheory MatrixOrder
namespace GramCov.LocalEnergy

theorem reference_leverage_rate_mono {d : ℕ} (A P : Mat d) (hA : A.PosDef)
    (hPs : Pᵀ=P) (hPi : P*P=P) (r : ℕ → Vec d) (H ρ σ : ℝ)
    (hH : 0<H) (hρ : 0≤ρ) (hρσ : ρ≤σ) (N : ℕ) :
    referenceLeverage A P r H ρ N ≤ referenceLeverage A P r H σ N := by
  apply Finset.sum_le_sum
  intro j hj
  have hq : 0≤r j ⬝ᵥ ((referenceEnvelope A P r H N)⁻¹ *ᵥ r j) := by
    simpa only [star_trivial] using (reference_envelope_positive A P hA hPs hPi r H hH N).inv.posSemidef.2 (r j)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ hρσ _) hq

theorem prior_order_from_quadratic {d : ℕ} (A : Mat d) (hA : A.PosDef) (L : ℝ)
    (hlower : ∀ x : Vec d, L*coordinateSquare x ≤ x ⬝ᵥ (A *ᵥ x)) :
    L • (1 : Mat d) ≤ A := by
  apply Matrix.le_iff.mpr
  have hLI : (L • (1 : Mat d)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  refine ⟨hA.1.sub hLI, ?_⟩
  intro x
  change 0 ≤ x ⬝ᵥ ((A-L • (1 : Mat d)) *ᵥ x)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hxx : x ⬝ᵥ x = coordinateSquare x := by simp only [dotProduct, coordinateSquare, pow_two]
  rw [hxx]
  exact sub_nonneg.mpr (hlower x)

theorem retained_gain_weight_agrees {Ω : Type*} (L : Ω → ℝ) (γ : ℝ)
    (ψ g : ℕ → Ω → ℝ) (keep : ℕ → Ω → Prop) (j : ℕ) (ω : Ω)
    (hk : keep j ω) (hS : (∑ i ∈ Finset.range (j+1),ψ i ω)≤L ω) :
    retainedGainWeight L γ ψ g keep j ω = (L ω+(j:ℝ))^γ*g j ω := by
  classical
  unfold retainedGainWeight
  exact if_pos ⟨hk,hS⟩

theorem retained_gain_weight_mono {Ω : Type*} (L : Ω → ℝ) (γ : ℝ)
    (ψ g : ℕ → Ω → ℝ) (keep₀ keep₁ : ℕ → Ω → Prop)
    (hL : ∀ ω,0≤L ω) (hg : ∀ j ω,0≤g j ω)
    (hkeep : ∀ j ω, keep₀ j ω → keep₁ j ω) (j : ℕ) (ω : Ω) :
    retainedGainWeight L γ ψ g keep₀ j ω ≤ retainedGainWeight L γ ψ g keep₁ j ω := by
  classical
  unfold retainedGainWeight
  by_cases h0 : keep₀ j ω ∧ (∑ i ∈ Finset.range (j+1),ψ i ω)≤L ω
  · rw [if_pos h0,if_pos ⟨hkeep j ω h0.1,h0.2⟩]
  · rw [if_neg h0]
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (add_nonneg (hL ω) (Nat.cast_nonneg j)) _) (hg j ω)
    · exact le_rfl

theorem retained_noise_prefix_bound {Ω : Type*} (L : Ω → ℝ) (γ : ℝ)
    (ψ g w v : ℕ → Ω → ℝ) (keep : ℕ → Ω → Prop) (Aenv : ℝ) (N : ℕ) (ω : Ω)
    (hA : 0≤Aenv) (hL : 0≤L ω) (hg : ∀ j,0≤g j ω)
    (hkeep : ∀ j<N,keep j ω)
    (hS : ∀ j<N,(∑ i ∈ Finset.range (j+1),ψ i ω)≤L ω)
    (hv : ∀ j<N,(v j ω)^2≤Aenv*(L ω+(j:ℝ))^γ)
    (hs : Summable (fun j => retainedGainWeight L γ ψ g keep j ω*(w j ω)^2)) :
    (∑ j ∈ Finset.range N,g j ω*(w j ω)^2*(v j ω)^2) ≤
      Aenv*(∑' j,retainedGainWeight L γ ψ g keep j ω*(w j ω)^2) := by
  have hb : (∑ j ∈ Finset.range N,g j ω*(w j ω)^2*(v j ω)^2) ≤
      Aenv*(∑ j ∈ Finset.range N,retainedGainWeight L γ ψ g keep j ω*(w j ω)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjN := Finset.mem_range.mp hj
    rw [retained_gain_weight_agrees L γ ψ g keep j ω (hkeep j hjN) (hS j hjN)]
    exact (mul_le_mul_of_nonneg_left (hv j hjN) (mul_nonneg (hg j) (sq_nonneg _))).trans_eq (by ring)
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ hA
  apply hs.sum_le_tsum
  intro j hj
  unfold retainedGainWeight
  split_ifs
  · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (add_nonneg hL (Nat.cast_nonneg j)) _) (hg j)) (sq_nonneg _)
  · simp only [zero_mul,le_refl]

theorem nonnegative_prefix_conditional_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m≤mΩ)
    (f : ℕ → Ω → ℝ) (B : Ω → ℝ) (hf : ∀ j,Measurable[mΩ] (f j)) (hn : ∀ j ω,0≤f j ω)
    (hs : ∀ᵐ ω∂μ,Summable (fun j=>f j ω)) (hI : Integrable (fun ω=>∑'j,f j ω) μ)
    (hce : μ[(fun ω=>∑'j,f j ω)|m]≤ᵐ[μ]B) (ε : ℝ) (hε : 0<ε) :
    μ[({ω | ∃ N : ℕ,ε<(∑j∈Finset.range N,f j ω)}).indicator (fun _=>(1:ℝ))|m]≤ᵐ[μ]
      fun ω=>B ω/ε := by
  apply @conditional_nonnegative_series_tail Ω m mΩ μ _ hm (fun ω=>∑'j,f j ω) B hI
    (ae_of_all μ (fun ω=>tsum_nonneg (fun j=>hn j ω))) hce ε hε
  · simp only [Set.setOf_exists]
    exact MeasurableSet.iUnion (fun N=>measurableSet_lt measurable_const
      (Finset.measurable_sum _ (fun j _=>hf j)))
  · filter_upwards [hs] with ω hsum
    rintro ⟨N,hN⟩
    exact hN.le.trans (hsum.sum_le_tsum (Finset.range N) (fun j _=>hn j ω))

end GramCov.LocalEnergy
