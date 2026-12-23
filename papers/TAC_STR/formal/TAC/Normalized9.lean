import TAC.Moments9
import Paper.BurstKernelBasis
import TAC.Theta
namespace TAC.Blocks
open Real GramCov.BlockLower GramCov.AuxiliaryScore MeasureTheory ProbabilityTheory Filter Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory
set_option maxHeartbeats 1300000
variable {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

-- main.tex 409–414. Normalize by the random total conditional mean.
-- This proof does not require unconditional integrability before normalization.
theorem normalize_block (F : Filtration ℕ m) (hg : (F 0) ≤ m) (I : Finset ℕ)
    (X V : ℕ → Ω → ℝ) (p K : ℝ) (hp : 1 < p) (hk : 0 ≤ K)
    (hx : ∀ i, Measurable (X i)) (hv : ∀ i, Measurable[(F 0)] (V i))
    (h0 : ∀ i ω, 0 ≤ X i ω) (h1 : ∀ i ω, 0 < V i ω)
    (hs : ∀ ω, 0 < ∑ i ∈ I, V i ω)
    (hmean : ∀ i ∈ I, positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (X i ω))
      =ᵐ[μ] fun ω => ENNReal.ofReal (V i ω))
    (hh : ∀ i ∈ I, positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (X i ω ^ p))
      ≤ᵐ[μ] fun ω => ENNReal.ofReal (K * V i ω ^ p)) :
    let Y := fun ω => (∑ i ∈ I,X i ω)/(∑ i ∈ I,V i ω)
    Integrable Y μ ∧ Integrable (fun ω => Y ω ^ p) μ ∧
    (∀ᵐ ω ∂μ, 1 ≤ μ[Y|(F 0)] ω) ∧ (∀ᵐ ω ∂μ, μ[fun x => Y x ^ p | (F 0)] ω ≤ K) := by
  let S := fun ω => ∑ i ∈ I,V i ω
  let T := fun ω => ∑ i ∈ I,X i ω
  intro Y
  have hS : Measurable[(F 0)] S := Finset.measurable_sum _ fun i _ => hv i
  have hT : Measurable T := Finset.measurable_sum _ fun i _ => hx i
  have hY : Measurable Y := hT.div (hS.mono hg le_rfl)
  have hY0 (ω) : 0 ≤ Y ω := div_nonneg (Finset.sum_nonneg fun i _ => h0 i ω) (hs ω).le
  have hm : positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (Y ω)) =ᵐ[μ]
      fun _ => ENNReal.ofReal 1 := by
    have he : (fun ω => ENNReal.ofReal (Y ω)) =
        (fun ω => ENNReal.ofReal (S ω)⁻¹ * ∑ i ∈ I, ENNReal.ofReal (X i ω)) := by
      funext ω
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => h0 i ω),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (hs ω).le),inv_mul_eq_div]
    rw [he]
    filter_upwards [positive_moment_pullout (F 0) μ hg _ _
      (Finset.measurable_sum I fun i _ => (hx i).ennreal_ofReal) hS.inv.ennreal_ofReal,
      positive_moment_finset_sum I (F 0) μ hg _ (fun i => (hx i).ennreal_ofReal),
      I.eventually_all.mpr hmean] with ω h2 h3 h4
    rw [h2,h3,Finset.sum_congr rfl h4,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => (h1 i ω).le),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (hs ω).le),inv_mul_cancel₀ (hs ω).ne']
  have hi := positive_moment_integrable_bound (F 0) hg Y hY hY0 1 hm.le
  let W := fun i ω => V i ω/S ω
  let R := fun i ω => W i ω/(V i ω)^p
  let Z := fun i ω => ENNReal.ofReal (R i ω)*ENNReal.ofReal (X i ω^p)
  have hw (i ω) : 0 ≤ W i ω := div_nonneg (h1 i ω).le (hs ω).le
  have hr (i ω) : 0 ≤ R i ω := div_nonneg (hw i ω) (rpow_nonneg (h1 i ω).le _)
  have hR (i) : Measurable[(F 0)] (R i) := ((hv i).div hS).div ((hv i).pow_const p)
  have hZ (i) : Measurable (Z i) :=
    ((hR i).mono hg le_rfl).ennreal_ofReal.mul ((hx i).pow_const p).ennreal_ofReal
  have hw1 (ω) : ∑ i ∈ I,W i ω = 1 := by
    unfold W
    rw [← Finset.sum_div,div_self (hs ω).ne']
  have hz (i) (hi' : i ∈ I) : positiveConditionalMoment (F 0) μ (Z i) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (W i ω*K) := by
    filter_upwards [positive_moment_pullout (F 0) μ hg _ _ ((hx i).pow_const p).ennreal_ofReal
      (hR i).ennreal_ofReal,hh i hi'] with ω h2 h3
    refine h2.le.trans ((mul_le_mul_left' h3 (ENNReal.ofReal (R i ω))).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (hr i ω)]
    congr 1
    unfold R
    rw [mul_comm K,← mul_assoc,div_mul_cancel₀ _ (rpow_pos_of_pos (h1 i ω) p).ne']
  have hpoint (ω) : ENNReal.ofReal (Y ω ^ p) ≤ ∑ i ∈ I,Z i ω := by
    have ht := finite_weighted_power I (fun i => W i ω) (fun i => X i ω/V i ω) p hp.le
    have he (i) : W i ω * (X i ω/V i ω) = X i ω/S ω := by
      unfold W
      field_simp [(h1 i ω).ne']
    simp only [he,← Finset.sum_div,abs_of_nonneg (hw _ ω),hw1,Real.one_rpow,one_mul,
      abs_of_nonneg (div_nonneg (h0 _ ω) (h1 _ ω).le)] at ht
    change |Y ω| ^ p ≤ _ at ht
    rw [abs_of_nonneg (hY0 ω)] at ht
    apply (ENNReal.ofReal_le_ofReal ht).trans_eq
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw i ω)
      (rpow_nonneg (div_nonneg (h0 i ω) (h1 i ω).le) p))]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Z
    rw [← ENNReal.ofReal_mul (hr i ω),Real.div_rpow (h0 i ω) (h1 i ω).le]
    unfold R
    congr 1
    ring
  have hb : positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (Y ω ^ p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal K := by
    filter_upwards [positive_moment_mono (F 0) μ hg _ _ (hY.pow_const p).ennreal_ofReal
      (Finset.measurable_sum I fun i _ => hZ i) (ae_of_all μ hpoint),
      positive_moment_finset_sum I (F 0) μ hg Z hZ,I.eventually_all.mpr hz] with ω h2 h3 h4
    rw [h3] at h2
    refine h2.trans ((Finset.sum_le_sum h4).trans_eq ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw i ω) hk),
      ← Finset.sum_mul,hw1,one_mul]
  have hy (ω) := rpow_nonneg (hY0 ω) p
  have hj := positive_moment_integrable_bound (F 0) hg _ (hY.pow_const p) hy K hb
  refine ⟨hi,hj,?_,positive_moment_real_bound (F 0) hg _ _ (hY.pow_const p) hy hj (fun _ => hk) hb⟩
  filter_upwards [hm,positive_conditional_ofReal (F 0) hg Y hY hY0 hi,condExp_nonneg (m:=(F 0))
    (show 0 ≤ᵐ[μ] Y from ae_of_all μ hY0)] with ω h2 h3 h4
  exact (ENNReal.ofReal_le_ofReal_iff h4).mp (h2.symm.trans h3).le
open Paper002.Moment.BurstWindow Matrix Polynomial

-- main.tex 387–398. Construct the constrained minimizer measurably using
-- a basis of the fixed kernel. The basis may have zero columns.
theorem minimize {d : ℕ} (L : Vec d →ₗ[ℝ] ℝ[X]) (e : Vec d) :
    ∃ v : Mat d → Vec d, Measurable v ∧ ∀ A : Mat d, A.PosDef →
      L (v A) = L e ∧ (∀ u, L u = 0 → (A *ᵥ v A) ⬝ᵥ u = 0) ∧
      ∀ u, L u = L e → energy A (v A) ≤ energy A u := by
  obtain ⟨k,B,hb,hk,hr⟩ := finite_submodule_basis_matrix d (LinearMap.ker L)
  let G := fun A : Mat d => Bᵀ*A*B
  let y := fun A : Mat d => Bᵀ *ᵥ (A *ᵥ e)
  let z := fun A : Mat d => (G A)⁻¹ *ᵥ y A
  let v := fun A : Mat d => e - B *ᵥ z A
  have hg : Measurable G := by
    unfold G
    exact (show Continuous (fun A : Mat d => Bᵀ*A*B) by fun_prop).measurable
  have hy : Measurable y := by
    unfold y
    exact (show Continuous (fun A : Mat d => Bᵀ *ᵥ (A *ᵥ e)) by fun_prop).measurable
  have hz : Measurable z := GramCov.measurable_matrix_mulVec k _ _
    ((measurable_matrix_inverse k).comp hg) hy
  refine ⟨v,measurable_const.sub ((show Continuous (fun w : Vec k => B *ᵥ w) by
    fun_prop).measurable.comp hz),?_⟩
  intro A hA
  have hG : (G A).PosDef := by
    simpa [G,Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.conjTranspose_mul_mul_same (B:=B) hb
  have hfit : L (v A) = L e := by
    unfold v
    rw [map_sub,LinearMap.mem_ker.mp (hk (z A)),sub_zero]
  have ho : Bᵀ *ᵥ (A *ᵥ v A) = 0 := by
    unfold v
    rw [mulVec_sub,mulVec_sub,mulVec_mulVec (B *ᵥ z A),mulVec_mulVec (z A)]
    change y A - G A *ᵥ ((G A)⁻¹ *ᵥ y A) = 0
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'),one_mulVec,sub_self]
  have hn (u) (hu : L u = 0) : (A *ᵥ v A) ⬝ᵥ u = 0 := by
    obtain ⟨x,rfl⟩ := hr u (LinearMap.mem_ker.mpr hu)
    rw [dotProduct_mulVec,← mulVec_transpose,ho,zero_dotProduct]
  refine ⟨hfit,hn,?_⟩
  intro u hu
  let a := u-v A
  have he : L a = 0 := by rw [show a=u-v A from rfl,map_sub,hfit,hu,sub_self]
  have hsym : Aᵀ = A := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have ha : 0 ≤ a ⬝ᵥ A *ᵥ a := by simpa using hA.posSemidef.2 a
  change v A ⬝ᵥ A *ᵥ v A ≤ u ⬝ᵥ A *ᵥ u
  rw [show u = v A+a by unfold a; abel,mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_mulVec (v A) A a,← mulVec_transpose,hsym,hn a he,dotProduct_comm a (A *ᵥ v A),hn a he]
  simpa
end TAC.Blocks
