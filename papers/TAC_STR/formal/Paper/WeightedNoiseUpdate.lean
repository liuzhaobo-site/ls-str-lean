import Paper.NoiseUpdate
import Paper.LocalNoiseEnvelope
import Paper.ReferenceClock
import Paper.LogWeightedLoss
import Paper.RetainedChi

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology BigOperators
namespace GramCov.LocalEnergy

theorem initial_weighted_square_series_budget {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (a f : ℕ → Ω → ℝ) (B : Ω → ℝ) (C : ℝ) (hC : 0≤C)
    (ha : ∀ j,Measurable[m] (a j)) (han : ∀ j ω,0≤a j ω)
    (hf : ∀ j,Measurable (f j)) (hB : Measurable[m] B)
    (hbudget : ∀ N ω,(∑ j ∈ Finset.range N,a j ω)≤B ω)
    (hbound : ∀ j,positiveConditionalMoment m μ (fun ω => ENNReal.ofReal ((f j ω)^2))≤ᵐ[μ]
      fun _ => ENNReal.ofReal C) :
    positiveConditionalMoment m μ (fun ω => ∑' j : ℕ,ENNReal.ofReal (a j ω*(f j ω)^2))≤ᵐ[μ]
      fun ω => ENNReal.ofReal (C*B ω) := by
  exact predictable_noise_series_budget μ (Filtration.const ℕ m hm) a f B C hC ha han hf hB hbudget hbound

theorem noise_envelope_weighted_square_series {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (ρ γ κ : ℝ) (hρ : 0≤ρ) (hρ1 : ρ<1) (hγ : γ<1) (hκ : 0<κ)
    (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w j))
    (hvar : ∀ j,μ[(fun ω => (w j ω)^2)|F j]=ᵐ[μ] fun _ => κ)
    (L : Ω → ℝ) (hLm : Measurable[F 0] L) (hL : ∀ ω,1≤L ω) (b : ℕ) :
    positiveConditionalMoment (F 0) μ
      (fun ω => ∑' j : ℕ,ENNReal.ofReal ((L ω+(j:ℝ))^(γ-2)*(noiseEnvelope ρ w (j+b) ω)^2))≤ᵐ[μ]
      fun ω => ENNReal.ofReal ((κ*((1-ρ)⁻¹)^2)*(1+1/(1-γ))*(L ω)^(γ-1)) := by
  have hv (j : ℕ) : positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal (|w j ω|^(2:ℝ)))≤ᵐ[μ]
      fun _ => ENNReal.ofReal κ := by
    have hp := positive_moment_ofReal (F j) μ (F.le j) (fun ω => (w j ω)^2)
      (((hw j).mono (F.le (j+1)) le_rfl).pow_const 2)
      (GramCov.NoiseSquare.square_integrable_of_positive_conditional_variance F w κ hκ hvar j)
      (ae_of_all μ (fun ω => sq_nonneg _))
    simp only [Real.rpow_two,sq_abs]
    filter_upwards [hp,hvar j] with ω hp hv
    exact (hp.trans (congrArg ENNReal.ofReal hv)).le
  have hve (j : ℕ) : positiveConditionalMoment (F 0) μ
      (fun ω => ENNReal.ofReal ((noiseEnvelope ρ w (j+b) ω)^2))≤ᵐ[μ]
      fun _ => ENNReal.ofReal (κ*((1-ρ)⁻¹)^2) := by
    simpa only [Real.rpow_two,sq_abs] using noise_envelope_power_moment μ F ρ 2 κ hρ hρ1 (by norm_num) hκ.le w hw hv (j+b)
  have hB : Measurable[F 0] (fun ω => (1+1/(1-γ))*(L ω)^(γ-1)) :=
    measurable_const.mul (hLm.pow_const _)
  have hh := initial_weighted_square_series_budget (F 0) μ (F.le 0)
    (fun j ω => (L ω+(j:ℝ))^(γ-2)) (fun j => noiseEnvelope ρ w (j+b))
    (fun ω => (1+1/(1-γ))*(L ω)^(γ-1)) (κ*((1-ρ)⁻¹)^2) (mul_nonneg hκ.le (sq_nonneg _))
    (fun j => (hLm.add measurable_const).pow_const _) (fun j ω => Real.rpow_nonneg (by linarith [hL ω,Nat.cast_nonneg (α:=ℝ) j]) _)
    (fun j => (noise_envelope_adapted F ρ w hw (j+b)).mono (F.le (j+b)) le_rfl) hB
    (fun N ω => by
      have hb:=shifted_power_prefix_budget (L ω) (2-γ) (hL ω) (by linarith) N
      simpa only [show -(2-γ)=γ-2 by ring,show 1-(2-γ)=γ-1 by ring,show 2-γ-1=1-γ by ring] using hb) hve
  simpa only [mul_assoc] using hh


theorem predictable_noise_series_transfer {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (a w : ℕ → Ω → ℝ) (κ : ℝ) (hκ : 0≤κ)
    (ha : ∀ j,Measurable[F j] (a j)) (han : ∀ j ω,0≤a j ω)
    (hw : ∀ j,Measurable (w j))
    (hvar : ∀ j,positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal ((w j ω)^2))≤ᵐ[μ]
      fun _ => ENNReal.ofReal κ) :
    positiveConditionalMoment (F 0) μ
      (fun ω => ∑' j : ℕ,ENNReal.ofReal (a j ω*(w j ω)^2))≤ᵐ[μ]
      fun ω => ENNReal.ofReal κ*positiveConditionalMoment (F 0) μ
        (fun ω => ∑' j : ℕ,ENNReal.ofReal (a j ω)) ω := by
  let U:=fun j ω => ENNReal.ofReal (a j ω)
  let Y:=fun j ω => ENNReal.ofReal (a j ω*(w j ω)^2)
  have hu (j : ℕ) : Measurable (U j) := ((ha j).mono (F.le j) le_rfl).ennreal_ofReal
  have hy (j : ℕ) : Measurable (Y j) := (((ha j).mono (F.le j) le_rfl).mul ((hw j).pow_const 2)).ennreal_ofReal
  have hc (j : ℕ) : positiveConditionalMoment (F j) μ (Y j)≤ᵐ[μ]fun ω => ENNReal.ofReal κ*U j ω := by
    have hp:=positive_moment_pullout (F j) μ (F.le j)
      (fun ω => ENNReal.ofReal ((w j ω)^2)) (U j) ((hw j).pow_const 2).ennreal_ofReal (ha j).ennreal_ofReal
    have he : Y j=(fun ω => U j ω*ENNReal.ofReal ((w j ω)^2)) := by
      funext ω
      exact ENNReal.ofReal_mul (han j ω)
    rw [he]
    filter_upwards [hp,hvar j] with ω hp hv
    rw [hp]
    exact (mul_le_mul_left' hv _).trans_eq (mul_comm _ _)
  have h0 (j : ℕ) : positiveConditionalMoment (F 0) μ (Y j)≤ᵐ[μ]
      fun ω => ENNReal.ofReal κ*positiveConditionalMoment (F 0) μ (U j) ω := by
    have ht:=positive_moment_tower (F 0) (F j) μ (F.mono (Nat.zero_le j)) (F.le j) (Y j) (hy j)
    have hm:=positive_moment_mono (F 0) μ (F.le 0)
      (positiveConditionalMoment (F j) μ (Y j)) (fun ω => ENNReal.ofReal κ*U j ω)
      ((positive_moment_measurable (F j) μ (Y j)).mono (F.le j) le_rfl) (measurable_const.mul (hu j)) (hc j)
    have hp:=positive_moment_pullout (F 0) μ (F.le 0) (U j) (fun _ => ENNReal.ofReal κ) (hu j) measurable_const
    filter_upwards [ht,hm,hp] with ω ht hm hp
    exact ht.symm.le.trans (hm.trans hp.le)
  have hy0:=positive_moment_tsum (F 0) μ (F.le 0) Y hy
  have hu0:=positive_moment_tsum (F 0) μ (F.le 0) U hu
  filter_upwards [hy0,hu0,ae_all_iff.mpr h0] with ω hy hu hb
  rw [hy,hu]
  exact (ENNReal.tsum_le_tsum hb).trans_eq ENNReal.tsum_mul_left


theorem predictable_series_of_pathwise_budget {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (a : ℕ → Ω → ℝ) (B : Ω → ℝ)
    (ha : ∀ j,Measurable[F j] (a j)) (han : ∀ j ω,0≤a j ω) (hB : Measurable[F 0] B)
    (hbudget : ∀ N ω,(∑ j ∈ Finset.range N,a j ω)≤B ω) :
    positiveConditionalMoment (F 0) μ (fun ω => ∑' j : ℕ,ENNReal.ofReal (a j ω))≤ᵐ[μ]
      fun ω => ENNReal.ofReal (B ω) := by
  have hv (j : ℕ) : positiveConditionalMoment (F j) μ (fun _ => ENNReal.ofReal ((1 : ℝ)^2))≤ᵐ[μ]
      fun _ => ENNReal.ofReal (1 : ℝ) := by
    simpa only [one_pow] using (positive_moment_const (F j) μ (F.le j) (ENNReal.ofReal (1 : ℝ))).le
  simpa only [one_pow,mul_one,one_mul] using predictable_noise_series_budget μ F a (fun _ _ => 1) B 1 zero_le_one
    ha han (fun _ => measurable_const) hB hbudget hv

theorem positive_series_three_bounds {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (u a b c : ℕ → Ω → ℝ) (hu : ∀ j,Measurable (u j)) (ha : ∀ j,Measurable (a j))
    (hb : ∀ j,Measurable (b j)) (hc : ∀ j,Measurable (c j))
    (han : ∀ j ω,0≤a j ω) (hbn : ∀ j ω,0≤b j ω) (hcn : ∀ j ω,0≤c j ω)
    (K : ℝ) (hK : 0≤K) (A B C : Ω → ℝ)
    (hdom : ∀ j ω,u j ω≤K*(a j ω+b j ω+c j ω))
    (hA : positiveConditionalMoment m μ (fun ω => ∑' j : ℕ,ENNReal.ofReal (a j ω))≤ᵐ[μ]fun ω => ENNReal.ofReal (A ω))
    (hB : positiveConditionalMoment m μ (fun ω => ∑' j : ℕ,ENNReal.ofReal (b j ω))≤ᵐ[μ]fun ω => ENNReal.ofReal (B ω))
    (hC : positiveConditionalMoment m μ (fun ω => ∑' j : ℕ,ENNReal.ofReal (c j ω))≤ᵐ[μ]fun ω => ENNReal.ofReal (C ω))
    (hAn : ∀ ω,0≤A ω) (hBn : ∀ ω,0≤B ω) (hCn : ∀ ω,0≤C ω) :
    positiveConditionalMoment m μ (fun ω => ∑' j : ℕ,ENNReal.ofReal (u j ω))≤ᵐ[μ]
      fun ω => ENNReal.ofReal (K*(A ω+B ω+C ω)) := by
  let X:=fun ω => ∑' j : ℕ,ENNReal.ofReal (a j ω)
  let Y:=fun ω => ∑' j : ℕ,ENNReal.ofReal (b j ω)
  let Z:=fun ω => ∑' j : ℕ,ENNReal.ofReal (c j ω)
  have hx : Measurable X:=Measurable.ennreal_tsum (fun j => (ha j).ennreal_ofReal)
  have hy : Measurable Y:=Measurable.ennreal_tsum (fun j => (hb j).ennreal_ofReal)
  have hz : Measurable Z:=Measurable.ennreal_tsum (fun j => (hc j).ennreal_ofReal)
  have hd (ω : Ω) : (∑' j : ℕ,ENNReal.ofReal (u j ω))≤ENNReal.ofReal K*(X ω+Y ω+Z ω) := by
    calc
      _ ≤ ∑' j : ℕ,ENNReal.ofReal (K*(a j ω+b j ω+c j ω)) :=
        ENNReal.tsum_le_tsum (fun j => ENNReal.ofReal_le_ofReal (hdom j ω))
      _ = _ := by
        have he (j : ℕ) : ENNReal.ofReal (a j ω+b j ω+c j ω)=
            ENNReal.ofReal (a j ω)+ENNReal.ofReal (b j ω)+ENNReal.ofReal (c j ω) := by
          rw [ENNReal.ofReal_add (add_nonneg (han j ω) (hbn j ω)) (hcn j ω),ENNReal.ofReal_add (han j ω) (hbn j ω)]
        simp_rw [ENNReal.ofReal_mul hK,he]
        rw [ENNReal.tsum_mul_left,ENNReal.tsum_add,ENNReal.tsum_add]
  have hm0:=positive_moment_mono m μ hm _ _ (Measurable.ennreal_tsum (fun j => (hu j).ennreal_ofReal))
    (measurable_const.mul ((hx.add hy).add hz)) (ae_of_all μ hd)
  have hp:=positive_moment_pullout m μ hm (fun ω => X ω+Y ω+Z ω) (fun _ => ENNReal.ofReal K) ((hx.add hy).add hz) measurable_const
  have hadd:=positive_moment_add m μ hm (fun ω => X ω+Y ω) Z (hx.add hy) hz
  have hxy:=positive_moment_add m μ hm X Y hx hy
  filter_upwards [hm0,hp,hadd,hxy,hA,hB,hC] with ω hm0 hp hadd hxy ha hb hc
  rw [hp,hadd,hxy] at hm0
  apply hm0.trans
  have hh:=mul_le_mul_left' (add_le_add (add_le_add ha hb) hc) (ENNReal.ofReal K)
  apply hh.trans_eq
  rw [←ENNReal.ofReal_add (hAn ω) (hBn ω),←ENNReal.ofReal_add (add_nonneg (hAn ω) (hBn ω)) (hCn ω),←ENNReal.ofReal_mul hK]


theorem weighted_gain_coefficient_step (x den h g K C v lam ψ γ : ℝ)
    (hx : 0<x) (hden : 0<den) (hh : 0≤h) (hK : 0≤K) (hC : 0≤C)
    (hgain : g≤K*h/(x*(1+h)^2)) (hupper : h≤C*(v^2/x+lam+ψ/den)) :
    x^γ*g≤K*C*(x^(γ-2)*v^2+x^(γ-1)*lam+x^(γ-1)*ψ/den) := by
  have hd : 0<1+h := by linarith
  have hsimple : g≤K*h/x := hgain.trans
    (div_le_div_of_nonneg_left (mul_nonneg hK hh) hx (by nlinarith [mul_nonneg hx.le (sq_nonneg h)]))
  have hg:=mul_le_mul_of_nonneg_left hsimple (Real.rpow_nonneg hx.le γ)
  have hu:=mul_le_mul_of_nonneg_left hupper (show 0≤K*x^γ/x by positivity)
  have hp1 : x^(γ-1)=x^γ/x := by rw [Real.rpow_sub hx,Real.rpow_one]
  have hp2 : x^(γ-2)=x^γ/x^2 := by rw [Real.rpow_sub hx,Real.rpow_two]
  calc
    _ ≤ (K*x^γ/x)*h := by convert hg using 1 <;> ring
    _ ≤ (K*x^γ/x)*(C*(v^2/x+lam+ψ/den)) := hu
    _ = _ := by rw [hp1,hp2];field_simp [hx.ne',hden.ne'] <;> ring

end GramCov.LocalEnergy
