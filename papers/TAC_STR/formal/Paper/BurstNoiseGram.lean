import Paper.BurstNoiseLags
import Paper.CovarianceLower
import Paper.AuxiliarySource
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology BigOperators MatrixOrder
namespace Paper002.Moment.BurstWindow
open GramCov.RLS

-- Source: latex/main.tex:280-291,988; finite filters avoid infinite sample covariance.
theorem finite_forward_noise_gram_limit (d : ℕ) (w : ℕ → ℝ) (v : ℝ)
    (hcov : ∀ i j : ℕ,Tendsto (fun N =>
      (∑ n∈Finset.range N,w (n+i)*w (n+j))/N) atTop (𝓝 (if i=j then v else 0))) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ • GramCov.referenceGram
      (fun n : Fin N => fun i : Fin d => w (n.val+i.val))) atTop (𝓝 (v • (1:Mat d))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have he (N : ℕ) : ((N:ℝ)⁻¹ • GramCov.referenceGram
      (fun n : Fin N => fun i : Fin d => w (n.val+i.val))) i j=
      (∑ n∈Finset.range N,w (n+i.val)*w (n+j.val))/N := by
    simp only [GramCov.referenceGram,Matrix.sum_apply,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun n => w (n+i.val)*w (n+j.val)) N]
    ring
  simp_rw [he]
  simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Fin.ext_iff,mul_ite,mul_one,mul_zero] using hcov i.val j.val

theorem finite_indexed_noise_gram_limit (d : ℕ) (τ : Fin d → ℕ) (hτ : Function.Injective τ) (w : ℕ → ℝ) (v : ℝ)
    (hcov : ∀ i j : ℕ,Tendsto (fun N =>
      (∑ n∈Finset.range N,w (n+i)*w (n+j))/N) atTop (𝓝 (if i=j then v else 0))) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ • GramCov.referenceGram
      (fun n : Fin N => fun i : Fin d => w (n.val+τ i))) atTop (𝓝 (v • (1:Mat d))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have he (N : ℕ) : ((N:ℝ)⁻¹ • GramCov.referenceGram
      (fun n : Fin N => fun i : Fin d => w (n.val+τ i))) i j=
      (∑ n∈Finset.range N,w (n+τ i)*w (n+τ j))/N := by
    simp only [GramCov.referenceGram,Matrix.sum_apply,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun n => w (n+τ i)*w (n+τ j)) N]
    ring
  simp_rw [he]
  simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,hτ.eq_iff,mul_ite,mul_one,mul_zero] using hcov (τ i) (τ j)

theorem transformed_reference_gram {ι : Type*} [Fintype ι] {a b : ℕ}
    (B : Matrix (Fin a) (Fin b) ℝ) (r : ι → Vec b) :
    GramCov.referenceGram (fun n => B*ᵥr n)=B*GramCov.referenceGram r*Bᵀ := by
  simp only [GramCov.referenceGram,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose]

theorem finite_filtered_noise_gram_limit {a b : ℕ} (B : Matrix (Fin a) (Fin b) ℝ)
    (w : ℕ → ℝ) (v : ℝ)
    (hcov : ∀ i j : ℕ,Tendsto (fun N =>
      (∑ n∈Finset.range N,w (n+i)*w (n+j))/N) atTop (𝓝 (if i=j then v else 0))) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ • GramCov.referenceGram
      (fun n : Fin N => B*ᵥ(fun i : Fin b => w (n.val+i.val))))
      atTop (𝓝 (v • (B*Bᵀ))) := by
  have hc : Continuous (fun Z : Mat b => B*Z*Bᵀ) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have h := (hc.tendsto (v • (1:Mat b))).comp (finite_forward_noise_gram_limit b w v hcov)
  have hlim : B*(v • (1:Mat b))*Bᵀ=v • (B*Bᵀ) := by
    rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  rw [hlim] at h
  convert h using 1
  funext N
  simp only [Function.comp_apply,transformed_reference_gram,Matrix.smul_mul,Matrix.mul_smul]

theorem finite_indexed_filtered_noise_gram_limit {a b : ℕ} (τ : Fin b → ℕ) (hτ : Function.Injective τ) (B : Matrix (Fin a) (Fin b) ℝ)
    (w : ℕ → ℝ) (v : ℝ)
    (hcov : ∀ i j : ℕ,Tendsto (fun N =>
      (∑ n∈Finset.range N,w (n+i)*w (n+j))/N) atTop (𝓝 (if i=j then v else 0))) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ • GramCov.referenceGram
      (fun n : Fin N => B*ᵥ(fun i : Fin b => w (n.val+τ i))))
      atTop (𝓝 (v • (B*Bᵀ))) := by
  have hc : Continuous (fun Z : Mat b => B*Z*Bᵀ) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have h := (hc.tendsto (v • (1:Mat b))).comp (finite_indexed_noise_gram_limit b τ hτ w v hcov)
  have hlim : B*(v • (1:Mat b))*Bᵀ=v • (B*Bᵀ) := by
    rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  rw [hlim] at h
  convert h using 1
  funext N
  simp only [Function.comp_apply,transformed_reference_gram,Matrix.smul_mul,Matrix.mul_smul]

theorem eventual_uniform_quadratic_lower {d : ℕ} (hd : 0<d) (M : ℕ → Mat d)
    (Q : Mat d) (hQ : Q.PosDef) (hlim : Tendsto M atTop (𝓝 Q)) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ N in atTop,∀ x : Vec d,
      c*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M N*ᵥx) := by
  obtain ⟨κ,hκ,hlower⟩ := GramCov.AuxiliaryCovariance.positive_gram_uniform_lower hd Q hQ
  have hcont : Tendsto (fun N => ‖GramCov.euclideanOperator (Q-M N)‖) atTop (𝓝 0) := by
    have hd : Tendsto (fun N => Q-M N) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x:=Q)).sub hlim
    have he := ((GramCov.AuxiliaryScore.euclidean_operator_continuous d).tendsto 0).comp hd
    have hz : GramCov.euclideanOperator (0:Mat d)=0 := by
      simpa only [sub_self] using GramCov.euclidean_operator_sub (0:Mat d) 0
    simpa only [Function.comp_apply,hz,norm_zero] using he.norm
  have he : ∀ᶠ N in atTop,‖GramCov.euclideanOperator (Q-M N)‖<κ/2 :=
    hcont.eventually (gt_mem_nhds (by linarith : 0<κ/2))
  refine ⟨κ/2,by linarith,?_⟩
  filter_upwards [he] with N hN
  intro x
  have hb := GramCov.euclidean_inner_operator_bound (Q-M N) (κ/2) hN.le (WithLp.toLp 2 x)
  rw [GramCov.euclidean_inner_action,Matrix.sub_mulVec,dotProduct_sub] at hb
  have hl := hlower x
  nlinarith

end Paper002.Moment.BurstWindow
