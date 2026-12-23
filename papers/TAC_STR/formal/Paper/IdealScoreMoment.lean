import Paper.ReferenceScoreMoment
import Paper.ScoreLower
import LegacyPaper002.RestartMoment
import Paper.InitialEnergy

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.AuxiliaryScore

theorem conditional_add_power_bound {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (X Y A B : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (p : ℝ) (hp : 0≤p) (hA : ∀ ω,0≤A ω) (hB : ∀ ω,0≤B ω)
    (hx : positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (|X ω|^p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (A ω))
    (hy : positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (|Y ω|^p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (B ω)) :
    positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (|X ω+Y ω|^p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (2^p*(A ω+B ω)) := by
  let U := fun ω => ENNReal.ofReal (|X ω|^p)
  let V := fun ω => ENNReal.ofReal (|Y ω|^p)
  have hU : Measurable U := ((continuous_abs.measurable.comp hX).pow_const p).ennreal_ofReal
  have hV : Measurable V := ((continuous_abs.measurable.comp hY).pow_const p).ennreal_ofReal
  have hZ : Measurable (fun ω => ENNReal.ofReal (|X ω+Y ω|^p)) :=
    ((continuous_abs.measurable.comp (hX.add hY)).pow_const p).ennreal_ofReal
  have hpoint : (fun ω => ENNReal.ofReal (|X ω+Y ω|^p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (2^p)*(U ω+V ω) := ae_of_all μ fun ω => by
    have h := (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (X ω) (Y ω)) hp).trans
      (sum_power_bound _ _ p (abs_nonneg _) (abs_nonneg _) hp)
    apply (ENNReal.ofReal_le_ofReal h).trans_eq
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
      ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)]
  have hmono := positive_moment_mono m μ hm _ _ hZ (measurable_const.mul (hU.add hV)) hpoint
  have hsum := positive_moment_add m μ hm U V hU hV
  have hpull := positive_moment_pullout m μ hm (fun ω => U ω+V ω)
    (fun _ => ENNReal.ofReal (2^p)) (hU.add hV) measurable_const
  filter_upwards [hmono,hsum,hpull,hx,hy] with ω hm hs ht hx hy
  rw [ht,hs] at hm
  apply hm.trans
  apply (mul_le_mul_left' (add_le_add hx hy) _).trans_eq
  rw [←ENNReal.ofReal_add (hA ω) (hB ω),←ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]

theorem score_projection_decomposition {Ω : Type*} {m d : ℕ}
    (E : Matrix (Fin d) (Fin m) ℝ) (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (w : ℕ → Ω → ℝ) (r : ℕ → Ω → GramCov.RLS.Vec d)
    (a : GramCov.RLS.Vec d) (N : ℕ) (ω : Ω) :
    a ⬝ᵥ GramCov.AuxiliaryCovariance.auxiliaryScore E F c w r N ω =
      (∑ j ∈ Finset.range N,(a ⬝ᵥ r j ω)*w j ω)+
      ∑ j ∈ Finset.range N,((Eᵀ *ᵥ a) ⬝ᵥ linearNoiseRun F c w j ω)*w j ω := by
  rw [GramCov.AuxiliaryCovariance.auxiliaryScore,dotProduct_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [dotProduct_smul,smul_eq_mul,GramCov.AuxiliaryCovariance.ideal_projection_identity]
  ring

theorem rectangular_initial_map {Ω : Type*} (mΩ : MeasurableSpace Ω) {d m : ℕ}
    (E : Matrix (Fin m) (Fin d) ℝ) (a : Ω → GramCov.RLS.Vec d) (ha : Measurable a) :
    Measurable (fun ω => E *ᵥ a ω) := by
  apply measurable_pi_lambda
  intro i
  change Measurable (fun ω => ∑ j : Fin d, E i j*a ω j)
  exact Finset.measurable_sum _ fun j _ =>
    (measurable_const : Measurable (fun _ : Ω => E i j)).mul ((measurable_pi_apply j).comp ha)

theorem ideal_score_projection_power_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (hs : ∀ r, Summable (fun j => |((F^j) *ᵥ c) r|))
    (r : ℕ → Ω → GramCov.RLS.Vec d) (hr : ∀ j,Measurable[fil 0] (r j))
    (a : Ω → GramCov.RLS.Vec d) (ha : Measurable[fil 0] a)
    (w : ℕ → Ω → ℝ) (hw : ∀ j, Measurable[fil (j+1)] (w j))
    (hmean : ∀ j, μ[w j | fil j] =ᵐ[μ] fun _ => 0)
    (p v K : ℝ) (hp : 2<p) (hv : 0≤v) (hK : 0≤K)
    (hsecond : ∀ j, positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (w j ω^2)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal v)
    (hhigh : ∀ j, positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (|w j ω|^p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal K) (N : ℕ) :
    positiveConditionalMoment (fil 0) μ
      (fun ω => ENNReal.ofReal (|a ω ⬝ᵥ GramCov.AuxiliaryCovariance.auxiliaryScore E F c w r N ω|^p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (2^p*(maximalConstant p v K*(∑ j ∈ Finset.range N,(a ω ⬝ᵥ r j ω)^2)^(p/2)+
        (2*taylorConstant p*((1+2*taylorConstant p)^(p-2)+1)) *
        (K*K*(∑ r, ∑' j, |((F^j) *ᵥ c) r|)^p)*((N : ℝ)+1)^(p/2)*‖WithLp.toLp 2 (Eᵀ *ᵥ a ω)‖^p)) := by
  let X := fun ω => ∑ j ∈ Finset.range N,(a ω ⬝ᵥ r j ω)*w j ω
  let Y := fun ω => ∑ j ∈ Finset.range N,((Eᵀ *ᵥ a ω) ⬝ᵥ linearNoiseRun F c w j ω)*w j ω
  have hc (j : ℕ) : Measurable[fil 0] (fun ω => a ω ⬝ᵥ r j ω) :=
    @GramCov.measurable_dot_product Ω (fil 0) d _ _ ha (hr j)
  have he : Measurable[fil 0] (fun ω => Eᵀ *ᵥ a ω) := rectangular_initial_map (fil 0) Eᵀ a ha
  have hX : Measurable X := Finset.measurable_sum _ fun j _ =>
    ((hc j).mono (fil.le 0) le_rfl).mul ((hw j).mono (fil.le (j+1)) le_rfl)
  have hY : Measurable Y := Finset.measurable_sum _ fun j _ =>
    ((initial_projection_predictable fil F c _ he w hw j).mono (fil.le j) le_rfl).mul
      ((hw j).mono (fil.le (j+1)) le_rfl)
  have hx := reference_score_power_moment μ fil _ hc w hw hmean p v K hp hv hK hsecond hhigh N
  have hy := stable_noise_score_power_moment μ fil F c hs _ he w hw hmean p K hp hK hhigh N
  have hC := maximal_constant_pos hp hv hK
  have hpure := conditional_add_power_bound (fil 0) μ (fil.le 0) X Y _ _ hX hY p (by linarith)
    (fun _ => mul_nonneg hC.le (Real.rpow_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) _))
    (fun _ => by have ht := taylor_constant_pos p hp; positivity) hx hy
  have hid (ω : Ω) : a ω ⬝ᵥ GramCov.AuxiliaryCovariance.auxiliaryScore E F c w r N ω=X ω+Y ω :=
    score_projection_decomposition E F c w r (a ω) N ω
  simp_rw [hid]
  exact hpure


theorem finite_score_moment_clock (p R S A B : ℝ) (N : ℕ) (hp : 0≤p)
    (hR : 0≤R) (hS : 0≤S) (hA : 0≤A) (hB : 0≤B) (hN : 1≤N) :
    A*R^(p/2)+B*((N : ℝ)+1)^(p/2)*S^(p/2) ≤
      (A+B*2^(p/2))*(R+(N : ℝ)*S)^(p/2) := by
  have hN0 : (0 : ℝ)≤N := Nat.cast_nonneg _
  have hN1 : (1 : ℝ)≤N := by exact_mod_cast hN
  have hp2 : 0≤p/2 := by linarith
  have hclock := Real.rpow_le_rpow (by linarith : (0 : ℝ)≤(N : ℝ)+1)
    (by linarith : (N : ℝ)+1≤2*(N : ℝ)) hp2
  have hr := Real.rpow_le_rpow hR (le_add_of_nonneg_right (mul_nonneg hN0 hS)) hp2
  have hs := Real.rpow_le_rpow (mul_nonneg hN0 hS) (le_add_of_nonneg_left hR) hp2
  rw [Real.mul_rpow (by norm_num) hN0] at hclock
  have h1 := mul_le_mul_of_nonneg_left hr hA
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hclock
    (Real.rpow_nonneg hS (p/2))) hB
  have h3 := mul_le_mul_of_nonneg_left hs (mul_nonneg hB (Real.rpow_nonneg (show (0 : ℝ)≤2 by norm_num) (p/2)))
  rw [Real.mul_rpow hN0 hS] at h3
  nlinarith only [h1,h2,h3]

theorem reference_envelope_quadratic {m d : ℕ} (M : GramCov.RLS.Mat d)
    (E : Matrix (Fin d) (Fin m) ℝ) (r : ℕ → GramCov.RLS.Vec d) (a : GramCov.RLS.Vec d) (N : ℕ) :
    a ⬝ᵥ (initialReferenceEnvelope M (E*Eᵀ) r N *ᵥ a) =
      a ⬝ᵥ (M *ᵥ a)+(N : ℝ)*‖WithLp.toLp 2 (Eᵀ *ᵥ a)‖^2+
        ∑ j ∈ Finset.range N,(a ⬝ᵥ r j)^2 := by
  rw [initialReferenceEnvelope,Matrix.add_mulVec,Matrix.add_mulVec,dotProduct_add,dotProduct_add,
    Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,GramCov.AuxiliaryCovariance.embedding_gram_quadratic,
    Matrix.sum_mulVec,dotProduct_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [GramCov.RLS.outer_action,dotProduct_smul,smul_eq_mul,dotProduct_comm (r j) a]
  ring


theorem isometric_embedding_projection_contraction {m d : ℕ}
    (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1) (x : GramCov.RLS.Vec d) :
    ‖WithLp.toLp 2 (Eᵀ *ᵥ x)‖^2≤‖WithLp.toLp 2 x‖^2 := by
  have hPs : (E*Eᵀ)ᵀ=E*Eᵀ := by rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  have hPi : (E*Eᵀ)*(E*Eᵀ)=E*Eᵀ := by
    calc
      _ = E*(Eᵀ*E)*Eᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hE,Matrix.mul_one]
  rw [←GramCov.AuxiliaryCovariance.embedding_gram_quadratic E x,
    ←projection_squared_norm (E*Eᵀ) hPs hPi x]
  exact orthogonal_projection_contraction (E*Eᵀ) hPs hPi x

theorem reference_envelope_projected_lower {m d : ℕ} (M : GramCov.RLS.Mat d)
    (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1)
    (r : ℕ → GramCov.RLS.Vec d) (L : ℝ) (hL : 0≤L)
    (hM : ∀ x : GramCov.RLS.Vec d,L*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ (M *ᵥ x)) (N : ℕ)
    (x : GramCov.RLS.Vec d) :
    (L+(N : ℝ))*‖WithLp.toLp 2 (Eᵀ *ᵥ x)‖^2≤
      x ⬝ᵥ (initialReferenceEnvelope M (E*Eᵀ) r N *ᵥ x) := by
  rw [reference_envelope_quadratic]
  have hp := mul_le_mul_of_nonneg_left (isometric_embedding_projection_contraction E hE x) hL
  have hs : 0≤∑ j ∈ Finset.range N,(x ⬝ᵥ r j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm := hM x
  linarith

theorem projected_inverse_energy_bound {m d : ℕ} (A : GramCov.RLS.Mat d)
    (hA : A.PosDef) (E : Matrix (Fin d) (Fin m) ℝ) (k : ℝ) (hk : 0<k)
    (hlower : ∀ x : GramCov.RLS.Vec d,k*‖WithLp.toLp 2 (Eᵀ *ᵥ x)‖^2≤x ⬝ᵥ (A *ᵥ x))
    (v : GramCov.RLS.Vec m) :
    (A⁻¹ *ᵥ (E *ᵥ v)) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ (E *ᵥ v)))≤‖WithLp.toLp 2 v‖^2/k := by
  let a := A⁻¹ *ᵥ (E *ᵥ v)
  let q := a ⬝ᵥ (A *ᵥ a)
  have hq : 0≤q := by simpa only [q,star_trivial] using hA.posSemidef.2 a
  have heq : q=v ⬝ᵥ (Eᵀ *ᵥ a) := by
    dsimp only [q,a]
    rw [GramCov.RLS.inverse_action A (E *ᵥ v) hA,dotProduct_mulVec,Matrix.mulVec_transpose,dotProduct_comm]
  have hp : |v ⬝ᵥ (Eᵀ *ᵥ a)|≤‖WithLp.toLp 2 v‖*‖WithLp.toLp 2 (Eᵀ *ᵥ a)‖ := by
    have hh := norm_inner_le_norm (𝕜 := ℝ) (WithLp.toLp 2 v) (WithLp.toLp 2 (Eᵀ *ᵥ a))
    simpa only [EuclideanSpace.inner_toLp_toLp,star_trivial,dotProduct_comm,Real.norm_eq_abs] using hh
  have hs : q^2≤‖WithLp.toLp 2 v‖^2*‖WithLp.toLp 2 (Eᵀ *ᵥ a)‖^2 := by
    rw [heq]
    have ht := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hp
    simpa only [sq_abs,mul_pow] using ht
  have hl := hlower a
  change k*‖WithLp.toLp 2 (Eᵀ *ᵥ a)‖^2≤q at hl
  change q≤_
  by_cases hz : q=0
  · rw [hz]
    exact div_nonneg (sq_nonneg _) hk.le
  · have hqpos : 0<q := lt_of_le_of_ne hq (Ne.symm hz)
    have h1 := mul_le_mul_of_nonneg_left hs hk.le
    have h2 := mul_le_mul_of_nonneg_left hl (sq_nonneg ‖WithLp.toLp 2 v‖)
    have h3 : (k*q)*q≤‖WithLp.toLp 2 v‖^2*q := by nlinarith only [h1,h2]
    have h4 := (mul_le_mul_right hqpos).mp h3
    exact (le_div_iff₀ hk).mpr (by nlinarith only [h4])

theorem reference_envelope_inverse_energy {m d : ℕ} (M : GramCov.RLS.Mat d) (hM : M.PosDef)
    (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1) (r : ℕ → GramCov.RLS.Vec d)
    (L : ℝ) (hL : 0<L) (hlower : ∀ x : GramCov.RLS.Vec d,L*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ (M *ᵥ x))
    (N : ℕ) (v : GramCov.RLS.Vec m) :
    let A := initialReferenceEnvelope M (E*Eᵀ) r N
    (A⁻¹ *ᵥ (E *ᵥ v)) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ (E *ᵥ v)))≤‖WithLp.toLp 2 v‖^2/(L+(N : ℝ)) := by
  have hPs : (E*Eᵀ)ᵀ=E*Eᵀ := by rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  have hPi : (E*Eᵀ)*(E*Eᵀ)=E*Eᵀ := by
    calc
      _ = E*(Eᵀ*E)*Eᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hE,Matrix.mul_one]
  exact projected_inverse_energy_bound _ (initial_reference_envelope_positive M _ r hM hPs hPi N)
    E (L+(N : ℝ)) (by positivity)
    (reference_envelope_projected_lower M E hE r L hL.le hlower N) v


theorem envelope_score_projection_power_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (hs : ∀ r, Summable (fun j => |((F^j) *ᵥ c) r|))
    (M : Ω → GramCov.RLS.Mat d) (hM : ∀ ω,(M ω).PosDef)
    (r : ℕ → Ω → GramCov.RLS.Vec d) (hr : ∀ j,Measurable[fil 0] (r j))
    (a : Ω → GramCov.RLS.Vec d) (ha : Measurable[fil 0] a)
    (w : ℕ → Ω → ℝ) (hw : ∀ j, Measurable[fil (j+1)] (w j))
    (hmean : ∀ j, μ[w j | fil j] =ᵐ[μ] fun _ => 0)
    (p v K : ℝ) (hp : 2<p) (hv : 0≤v) (hK : 0≤K)
    (hsecond : ∀ j, positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (w j ω^2)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal v)
    (hhigh : ∀ j, positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (|w j ω|^p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal K) (N : ℕ) :
    positiveConditionalMoment (fil 0) μ
      (fun ω => ENNReal.ofReal (|a ω ⬝ᵥ GramCov.AuxiliaryCovariance.auxiliaryScore E F c w r N ω|^p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal ((2^p*(maximalConstant p v K+
        (2*taylorConstant p*((1+2*taylorConstant p)^(p-2)+1)) *
        (K*K*(∑ r, ∑' j, |((F^j) *ᵥ c) r|)^p)*2^(p/2)))*
          (a ω ⬝ᵥ (initialReferenceEnvelope (M ω) (E*Eᵀ) (fun j => r j ω) N *ᵥ a ω))^(p/2)) := by
  let B := (2*taylorConstant p*((1+2*taylorConstant p)^(p-2)+1)) *
    (K*K*(∑ r, ∑' j, |((F^j) *ᵥ c) r|)^p)
  have hB : 0≤B := by have ht := taylor_constant_pos p hp; dsimp only [B]; positivity
  have hC := maximal_constant_pos hp hv hK
  by_cases hz : N=0
  · subst N
    have he := positive_moment_const (fil 0) μ (fil.le 0) (0 : ℝ≥0∞)
    simp only [GramCov.AuxiliaryCovariance.auxiliaryScore,Finset.range_zero,Finset.sum_empty,
      dotProduct_zero,abs_zero,Real.zero_rpow (by linarith : p≠0),ENNReal.ofReal_zero]
    filter_upwards [he] with ω he
    rw [he]
    exact zero_le _
  · have hpure := ideal_score_projection_power_moment μ fil E F c hs r hr a ha w hw hmean
      p v K hp hv hK hsecond hhigh N
    filter_upwards [hpure] with ω he
    apply he.trans
    apply ENNReal.ofReal_le_ofReal
    let R := ∑ j ∈ Finset.range N,(a ω ⬝ᵥ r j ω)^2
    let S := ‖WithLp.toLp 2 (Eᵀ *ᵥ a ω)‖^2
    have hR : 0≤R := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hS : 0≤S := sq_nonneg _
    have hm : 0≤a ω ⬝ᵥ (M ω *ᵥ a ω) := by simpa only [star_trivial] using (hM ω).posSemidef.2 (a ω)
    have hbound := finite_score_moment_clock p R S (maximalConstant p v K) B N (by linarith)
      hR hS hC.le hB (by omega)
    have hq : R+(N : ℝ)*S≤a ω ⬝ᵥ (initialReferenceEnvelope (M ω) (E*Eᵀ) (fun j => r j ω) N *ᵥ a ω) := by
      rw [reference_envelope_quadratic]
      dsimp only [R,S]
      linarith
    have hmono := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (add_nonneg hR (mul_nonneg (Nat.cast_nonneg _) hS)) hq (by linarith : 0≤p/2))
      (by positivity : 0≤maximalConstant p v K+B*2^(p/2))
    have hfinal := mul_le_mul_of_nonneg_left (hbound.trans hmono)
      (Real.rpow_nonneg (show (0 : ℝ)≤2 by norm_num) p)
    have hspow : S^(p/2)=‖WithLp.toLp 2 (Eᵀ *ᵥ a ω)‖^p := by
      dsimp only [S]
      rw [square_half_power,abs_of_nonneg (norm_nonneg _)]
    simpa only [hspow,R,B,mul_assoc] using hfinal

end GramCov.AuxiliaryScore
