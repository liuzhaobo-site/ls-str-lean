import Paper.InverseScoreMoment

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.AuxiliaryScore

noncomputable def projectedAuxiliaryScore {Ω : Type*} {m d : ℕ}
    (E : Matrix (Fin d) (Fin m) ℝ) (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (M : Ω → GramCov.RLS.Mat d) (w : ℕ → Ω → ℝ) (r : ℕ → Ω → GramCov.RLS.Vec d)
    (N : ℕ) (ω : Ω) : GramCov.RLS.Vec m :=
  Eᵀ *ᵥ ((initialReferenceEnvelope (M ω) (E*Eᵀ) (fun j => r j ω) N)⁻¹ *ᵥ
    GramCov.AuxiliaryCovariance.auxiliaryScore E F c w r N ω)

theorem auxiliary_score_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (fil : Filtration ℕ mΩ) {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ)
    (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (r : ℕ → Ω → GramCov.RLS.Vec d) (hr : ∀ j,Measurable[fil 0] (r j))
    (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[fil (j+1)] (w j)) (N : ℕ) :
    Measurable[fil N] (GramCov.AuxiliaryCovariance.auxiliaryScore E F c w r N) := by
  have hpi (j : ℕ) (i : Fin d) : Measurable[fil j]
      (fun ω => GramCov.AuxiliaryCovariance.idealRegressor E F c w r j ω i) := by
    have hphi := GramCov.AuxiliaryCovariance.ideal_projection_predictable fil E F c w
      (fun j => (hw j).stronglyMeasurable) r (fun j i => (measurable_pi_apply i).comp (hr j)) (Pi.single i 1) j
    simpa [dotProduct,Pi.single_apply] using hphi.measurable
  letI : MeasurableSpace Ω := fil N
  apply measurable_pi_lambda
  intro i
  simp only [GramCov.AuxiliaryCovariance.auxiliaryScore,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.measurable_sum
  intro j hj
  have hji : j<N := Finset.mem_range.mp hj
  exact ((hw j).mono (fil.mono (Nat.succ_le_of_lt hji)) le_rfl).mul
    ((hpi j i).mono (fil.mono hji.le) le_rfl)

theorem projected_auxiliary_score_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (fil : Filtration ℕ mΩ) {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ)
    (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (M : Ω → GramCov.RLS.Mat d) (hM : Measurable[fil 0] M)
    (r : ℕ → Ω → GramCov.RLS.Vec d) (hr : ∀ j,Measurable[fil 0] (r j))
    (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[fil (j+1)] (w j)) (N : ℕ) :
    Measurable[fil N] (projectedAuxiliaryScore E F c M w r N) := by
  have hA := reference_envelope_measurable (fil 0) M hM E r hr N
  have hAm : Measurable[fil N] (fun ω =>
      (initialReferenceEnvelope (M ω) (E*Eᵀ) (fun j => r j ω) N)⁻¹) := by
    letI : MeasurableSpace Ω := fil N
    exact (Paper002.measurable_matrix_inverse d).comp
      (hA.mono (fil.mono (Nat.zero_le N)) le_rfl)
  have hS := auxiliary_score_measurable fil E F c r hr w hw N
  have hB : Measurable[fil N] (fun ω =>
      (initialReferenceEnvelope (M ω) (E*Eᵀ) (fun j => r j ω) N)⁻¹ *ᵥ
        GramCov.AuxiliaryCovariance.auxiliaryScore E F c w r N ω) := by
    letI : MeasurableSpace Ω := fil N
    exact GramCov.measurable_matrix_mulVec d _ _ hAm hS
  exact rectangular_initial_map (fil N) Eᵀ _ hB

theorem conditional_vector_coordinate_power {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    {d : ℕ} (X : Ω → GramCov.RLS.Vec d) (hX : Measurable X) (p : ℝ) (hp : 2<p)
    (Z : Ω → ℝ)
    (hb : ∀ i,positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (|X ω i|^p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (Z ω)) :
    positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (‖WithLp.toLp 2 (X ω)‖^p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (((d : ℝ)^(p/2-1)*d)*Z ω) := by
  let U : Fin d → Ω → ℝ≥0∞ := fun i ω => ENNReal.ofReal (|X ω i|^p)
  have hU (i : Fin d) : Measurable (U i) :=
    ((continuous_abs.measurable.comp ((measurable_pi_apply i).comp hX)).pow_const p).ennreal_ofReal
  let D := ENNReal.ofReal ((d : ℝ)^(p/2-1))
  have hpoint : (fun ω => ENNReal.ofReal (‖WithLp.toLp 2 (X ω)‖^p)) ≤ᵐ[μ]
      fun ω => D*∑ i,U i ω := ae_of_all μ fun ω => by
    have h := ENNReal.ofReal_le_ofReal (euclidean_power_coordinate_bound (X ω) p hp)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),ENNReal.ofReal_sum_of_nonneg] at h
    · exact h
    · intro i _
      exact Real.rpow_nonneg (abs_nonneg _) _
  have hmono := positive_moment_mono m μ hm _ _
    ((euclidean_norm_measurable X hX).pow_const p).ennreal_ofReal
    (measurable_const.mul (Finset.measurable_sum _ fun i _ => hU i)) hpoint
  have hsum := positive_moment_finset_sum Finset.univ m μ hm U hU
  have hpull := positive_moment_pullout m μ hm (fun ω => ∑ i,U i ω) (fun _ => D)
    (Finset.measurable_sum _ fun i _ => hU i) measurable_const
  filter_upwards [hmono,hsum,hpull,ae_all_iff.mpr hb] with ω hm hs ht hb
  rw [ht,hs] at hm
  apply hm.trans
  apply (mul_le_mul_left' (Finset.sum_le_sum fun i _ => hb i) D).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←ENNReal.ofReal_natCast d,←ENNReal.ofReal_mul (Nat.cast_nonneg d),
    ←ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  congr 1
  ring


theorem source_auxiliary_score_power_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
      fun _ => ENNReal.ofReal K) (N : ℕ) :
    positiveConditionalMoment (fil 0) μ
      (fun ω => ENNReal.ofReal (‖WithLp.toLp 2 (projectedAuxiliaryScore E F c M w r N ω)‖^p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal ((((m : ℝ)^(p/2-1)*m)*(2^p*(maximalConstant p v K+
        (2*taylorConstant p*((1+2*taylorConstant p)^(p-2)+1)) *
        (K*K*(∑ r, ∑' j, |((F^j) *ᵥ c) r|)^p)*2^(p/2))))*
          (L ω+(N : ℝ))^(-(p/2))) := by
  let C := 2^p*(maximalConstant p v K+
    (2*taylorConstant p*((1+2*taylorConstant p)^(p-2)+1)) *
    (K*K*(∑ r, ∑' j, |((F^j) *ᵥ c) r|)^p)*2^(p/2))
  have hcoord (i : Fin m) : positiveConditionalMoment (fil 0) μ
      (fun ω => ENNReal.ofReal (|projectedAuxiliaryScore E F c M w r N ω i|^p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (C*(L ω+(N : ℝ))^(-(p/2))) := by
    have hu : ‖WithLp.toLp 2 (Pi.single i (1 : ℝ) : GramCov.RLS.Vec m)‖=1 := by
      have hs : ‖WithLp.toLp 2 (Pi.single i (1 : ℝ) : GramCov.RLS.Vec m)‖^2=1 := by
        simp
      nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single i (1 : ℝ) : GramCov.RLS.Vec m))]
    have h := inverse_score_projection_power_moment μ fil E hE F c hs M hMm hM L hL hlower
      r hr w hw hmean p v K hp hv hK hsecond hhigh N (Pi.single i 1)
    simpa [projectedAuxiliaryScore,dotProduct,Pi.single_apply,hu,C] using h
  have hm := conditional_vector_coordinate_power (fil 0) μ (fil.le 0)
    (projectedAuxiliaryScore E F c M w r N)
    ((projected_auxiliary_score_measurable fil E F c M hMm r hr w hw N).mono (fil.le N) le_rfl)
    p hp (fun ω => C*(L ω+(N : ℝ))^(-(p/2)))
    hcoord
  simpa only [C,mul_assoc] using hm

end GramCov.AuxiliaryScore
