import Paper.DriftLower
import Paper.InitialEnergy
set_option autoImplicit false
namespace GramCov.ScoreComparison
open Real Matrix RLS MeasureTheory ProbabilityTheory Filter Set
open AuxiliaryCovariance
open scoped ProbabilityTheory BigOperators MatrixOrder

theorem ideal_perturbed_score_identity {Ω : Type*} {m d : ℕ}
    (E : Matrix (Fin d) (Fin m) ℝ) (F : Mat m) (c : Vec m)
    (w : ℕ → Ω → ℝ) (r drow : ℕ → Ω → Vec d) (t : ℕ) (ω : Ω) :
    (∑j∈Finset.range t,w j ω • (idealRegressor E F c w r j ω+drow j ω))=
      auxiliaryScore E F c w r t ω+∑j∈Finset.range t,w j ω • drow j ω := by
  simp only [smul_add,Finset.sum_add_distrib,auxiliaryScore]

theorem normal_score_comparison {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ)
    (A M : Mat d) (hA : A.PosDef) (e prior ideal noise : Vec d)
    (hnormal : M *ᵥe=prior+ideal+noise) :
    Eᵀ *ᵥ(A⁻¹ *ᵥideal)=Eᵀ *ᵥe-Eᵀ *ᵥ(A⁻¹ *ᵥprior)-Eᵀ *ᵥ(A⁻¹ *ᵥnoise)+
      Eᵀ *ᵥ(A⁻¹ *ᵥ((M-A) *ᵥe)) := by
  have ha : A⁻¹ *ᵥ(A *ᵥe)=e:=by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),Matrix.one_mulVec]
  have hi : ideal=M *ᵥe-prior-noise:=by rw [hnormal];abel
  rw [hi,Matrix.mulVec_sub,Matrix.mulVec_sub,Matrix.mulVec_sub,Matrix.mulVec_sub,
    Matrix.sub_mulVec,Matrix.mulVec_sub,ha,Matrix.mulVec_sub]
  abel

theorem actual_rls_score_comparison {Ω : Type*} {m d : ℕ}
    (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1) (F : Mat m) (c : Vec m)
    (M : Ω → Mat d) (hM : ∀ ω, (M ω).PosDef)
    (w : ℕ → Ω → ℝ) (r drow : ℕ → Ω → Vec d) (estimate0 truth : Ω → Vec d)
    (t : ℕ) (ω : Ω) :
    let φ:=fun j=>idealRegressor E F c w r j ω+drow j ω
    let e:=estimates (M ω) φ (fun j=>φ j ⬝ᵥtruth ω+w j ω) (estimate0 ω) t-truth ω
    let A:=initialReferenceEnvelope (M ω) (E*Eᵀ) (fun j=>r j ω) t
    AuxiliaryScore.projectedAuxiliaryScore E F c M w r t ω=
      Eᵀ *ᵥe-Eᵀ *ᵥ(A⁻¹ *ᵥ(M ω *ᵥ(estimate0 ω-truth ω)))-
      Eᵀ *ᵥ(A⁻¹ *ᵥ(∑j∈Finset.range t,w j ω • drow j ω))+
      Eᵀ *ᵥ(A⁻¹ *ᵥ((information (M ω) φ t-A) *ᵥe)) := by
  dsimp only
  let φ:=fun j=>idealRegressor E F c w r j ω+drow j ω
  have hn:=normal_equation (M ω) φ (fun j=>w j ω) (estimate0 ω) (truth ω) (hM ω) t
  rw [ideal_perturbed_score_identity E F c w r drow t ω] at hn
  have hA:=AuxiliaryScore.isometric_envelope_positive (M ω) (hM ω) E hE (fun j=>r j ω) t
  have hh:=normal_score_comparison E (initialReferenceEnvelope (M ω) (E*Eᵀ) (fun j=>r j ω) t)
    (information (M ω) φ t) hA _ (M ω *ᵥ(estimate0 ω-truth ω))
    (auxiliaryScore E F c w r t ω) (∑j∈Finset.range t,w j ω • drow j ω) (by simpa only [add_assoc] using hn)
  exact hh



theorem embedding_projected_energy {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ)
    (hE : Eᵀ*E=1) (x : Vec d) :
    ‖WithLp.toLp 2 (Eᵀ *ᵥx)‖^2=‖WithLp.toLp 2 ((E*Eᵀ) *ᵥx)‖^2 := by
  simpa only [Matrix.mulVec_mulVec] using
    (AuxiliaryDrift.embedding_preserves_square E hE (Eᵀ *ᵥx)).symm

theorem actual_initial_bias_energy {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ)
    (hE : Eᵀ*E=1) (M : Mat d) (hM : M.PosDef) (r : ℕ → Vec d)
    (e : Vec d) (L : ℝ) (hL : 1≤L)
    (hlower : L*‖WithLp.toLp 2 e‖^2≤e ⬝ᵥ(M *ᵥe)) :
    Summable (fun t=>‖WithLp.toLp 2 (Eᵀ *ᵥ((initialReferenceEnvelope M (E*Eᵀ) r t)⁻¹ *ᵥ(M *ᵥe)))‖^2) ∧
    (∑'t,‖WithLp.toLp 2 (Eᵀ *ᵥ((initialReferenceEnvelope M (E*Eᵀ) r t)⁻¹ *ᵥ(M *ᵥe)))‖^2)≤2*(e ⬝ᵥ(M *ᵥe)) := by
  have hPs:(E*Eᵀ)ᵀ=E*Eᵀ:=by rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  have hPi:(E*Eᵀ)*(E*Eᵀ)=E*Eᵀ:=by
    calc _=E*(Eᵀ*E)*Eᵀ:=by simp only [Matrix.mul_assoc]
         _=_:=by rw [hE,Matrix.mul_one]
  have hh:=actual_reference_initial_energy_with_zero M (E*Eᵀ) r hM hPs hPi e L (by linarith) hlower
  have he (t : ℕ) :
      ‖euclideanOperator ((E*Eᵀ)*(initialReferenceEnvelope M (E*Eᵀ) r t)⁻¹) (WithLp.toLp 2 (M *ᵥe))‖^2=
      ‖WithLp.toLp 2 (Eᵀ *ᵥ((initialReferenceEnvelope M (E*Eᵀ) r t)⁻¹ *ᵥ(M *ᵥe)))‖^2:=by
    rw [euclidean_operator_apply,←Matrix.mulVec_mulVec,←embedding_projected_energy E hE]
  simp_rw [he] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hv:0≤e ⬝ᵥ(M *ᵥe):=by simpa only [star_trivial] using hM.posSemidef.2 e
  have hi:1/L≤1:=(div_le_one (by linarith:0<L)).mpr hL
  nlinarith

end GramCov.ScoreComparison
