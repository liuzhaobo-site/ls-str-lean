import Paper.IdealScoreMoment

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.AuxiliaryScore

theorem reference_envelope_measurable {Ω : Type*} (mΩ : MeasurableSpace Ω) {d m : ℕ}
    (M : Ω → GramCov.RLS.Mat d) (hM : Measurable M)
    (E : Matrix (Fin d) (Fin m) ℝ) (r : ℕ → Ω → GramCov.RLS.Vec d)
    (hr : ∀ j,Measurable (r j)) (N : ℕ) :
    Measurable (fun ω => initialReferenceEnvelope (M ω) (E*Eᵀ) (fun j => r j ω) N) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro k
  simp only [initialReferenceEnvelope,Matrix.add_apply,Matrix.sum_apply]
  apply (((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hM)).add measurable_const).add
  exact Finset.measurable_sum _ fun j _ =>
    ((measurable_pi_apply i).comp (hr j)).mul ((measurable_pi_apply k).comp (hr j))

theorem isometric_envelope_positive {m d : ℕ} (M : GramCov.RLS.Mat d) (hM : M.PosDef)
    (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1) (r : ℕ → GramCov.RLS.Vec d) (N : ℕ) :
    (initialReferenceEnvelope M (E*Eᵀ) r N).PosDef := by
  have hPs : (E*Eᵀ)ᵀ=E*Eᵀ := by rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  have hPi : (E*Eᵀ)*(E*Eᵀ)=E*Eᵀ := by
    calc
      _ = E*(Eᵀ*E)*Eᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hE,Matrix.mul_one]
  exact initial_reference_envelope_positive M _ r hM hPs hPi N

theorem inverse_embedding_pairing {m d : ℕ} (A : GramCov.RLS.Mat d) (hA : A.PosDef)
    (E : Matrix (Fin d) (Fin m) ℝ) (v : GramCov.RLS.Vec m) (x : GramCov.RLS.Vec d) :
    (A⁻¹ *ᵥ (E *ᵥ v)) ⬝ᵥ x=v ⬝ᵥ (Eᵀ *ᵥ (A⁻¹ *ᵥ x)) := by
  calc
    _ = x ⬝ᵥ (A⁻¹ *ᵥ (E *ᵥ v)) := dotProduct_comm _ _
    _ = (E *ᵥ v) ⬝ᵥ (A⁻¹ *ᵥ x) := GramCov.RLS.symmetric_action A⁻¹ x (E *ᵥ v) hA.inv
    _ = _ := by rw [dotProduct_comm,dotProduct_mulVec,Matrix.mulVec_transpose,dotProduct_comm]

theorem inverse_score_projection_power_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1)
    (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (hs : ∀ r, Summable (fun j => |((F^j) *ᵥ c) r|))
    (M : Ω → GramCov.RLS.Mat d) (hMm : Measurable[fil 0] M) (hM : ∀ ω,(M ω).PosDef)
    (L : Ω → ℝ) (hL : ∀ ω,0<L ω)
    (hlower : ∀ ω x,L ω*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ (M ω *ᵥ x))
    (r : ℕ → Ω → GramCov.RLS.Vec d) (hr : ∀ j,Measurable[fil 0] (r j))
    (w : ℕ → Ω → ℝ) (hw : ∀ j, Measurable[fil (j+1)] (w j))
    (hmean : ∀ j, μ[w j | fil j] =ᵐ[μ] fun _ => 0)
    (p v K : ℝ) (hp : 2<p) (hv : 0≤v) (hK : 0≤K)
    (hsecond : ∀ j, positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (w j ω^2)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal v)
    (hhigh : ∀ j, positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (|w j ω|^p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal K) (N : ℕ) (u : GramCov.RLS.Vec m) :
    positiveConditionalMoment (fil 0) μ
      (fun ω => ENNReal.ofReal (|u ⬝ᵥ (Eᵀ *ᵥ
        ((initialReferenceEnvelope (M ω) (E*Eᵀ) (fun j => r j ω) N)⁻¹ *ᵥ
          GramCov.AuxiliaryCovariance.auxiliaryScore E F c w r N ω))|^p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal ((2^p*(maximalConstant p v K+
        (2*taylorConstant p*((1+2*taylorConstant p)^(p-2)+1)) *
        (K*K*(∑ r, ∑' j, |((F^j) *ᵥ c) r|)^p)*2^(p/2)))*
          ‖WithLp.toLp 2 u‖^p*(L ω+(N : ℝ))^(-(p/2))) := by
  let A := fun ω => initialReferenceEnvelope (M ω) (E*Eᵀ) (fun j => r j ω) N
  let a := fun ω => (A ω)⁻¹ *ᵥ (E *ᵥ u)
  have hA (ω : Ω) : (A ω).PosDef := isometric_envelope_positive _ (hM ω) E hE _ N
  have hAm : Measurable[fil 0] A := reference_envelope_measurable (fil 0) M hMm E r hr N
  have ham : Measurable[fil 0] a := by
    letI : MeasurableSpace Ω := fil 0
    exact GramCov.measurable_matrix_mulVec d _ _ ((Paper002.measurable_matrix_inverse d).comp hAm) measurable_const
  have hpure := envelope_score_projection_power_moment μ fil E F c hs M hM r hr a ham
    w hw hmean p v K hp hv hK hsecond hhigh N
  have hid (ω : Ω) : a ω ⬝ᵥ GramCov.AuxiliaryCovariance.auxiliaryScore E F c w r N ω=
      u ⬝ᵥ (Eᵀ *ᵥ ((A ω)⁻¹ *ᵥ GramCov.AuxiliaryCovariance.auxiliaryScore E F c w r N ω)) :=
    inverse_embedding_pairing (A ω) (hA ω) E u _
  simp_rw [hid] at hpure
  filter_upwards [hpure] with ω he
  apply he.trans
  apply ENNReal.ofReal_le_ofReal
  have he0 : 0≤a ω ⬝ᵥ (A ω *ᵥ a ω) := by simpa only [star_trivial] using (hA ω).posSemidef.2 (a ω)
  have hbound := reference_envelope_inverse_energy (M ω) (hM ω) E hE (fun j => r j ω)
    (L ω) (hL ω) (hlower ω) N u
  change a ω ⬝ᵥ (A ω *ᵥ a ω)≤‖WithLp.toLp 2 u‖^2/(L ω+(N : ℝ)) at hbound
  have hm := Real.rpow_le_rpow he0 hbound (by linarith : 0≤p/2)
  have hk := maximal_constant_pos hp hv hK
  have ht := taylor_constant_pos p hp
  have hsum : 0≤∑ r, ∑' j, |((F^j) *ᵥ c) r| :=
    Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => abs_nonneg _
  have hprod := mul_le_mul_of_nonneg_left hm
    (by positivity : 0≤2^p*(maximalConstant p v K+
      (2*taylorConstant p*((1+2*taylorConstant p)^(p-2)+1)) *
      (K*K*(∑ r, ∑' j, |((F^j) *ᵥ c) r|)^p)*2^(p/2)))
  have hden : 0<L ω+(N : ℝ) := add_pos_of_pos_of_nonneg (hL ω) (Nat.cast_nonneg N)
  have hpowe : (‖WithLp.toLp 2 u‖^2/(L ω+(N : ℝ)))^(p/2)=
      ‖WithLp.toLp 2 u‖^p*(L ω+(N : ℝ))^(-(p/2)) := by
    rw [Real.div_rpow (sq_nonneg _) hden.le,square_half_power,abs_of_nonneg (norm_nonneg _),
      div_eq_mul_inv,Real.rpow_neg hden.le]
  rw [hpowe] at hprod
  simpa only [A,mul_assoc] using hprod

end GramCov.AuxiliaryScore
