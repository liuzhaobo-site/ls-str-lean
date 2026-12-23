import Paper.WeightedNoiseUpdate

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology BigOperators MatrixOrder
namespace GramCov.LocalEnergy

noncomputable def retainedGainWeight {Ω : Type*} (L : Ω → ℝ) (γ : ℝ)
    (ψ g : ℕ → Ω → ℝ) (keep : ℕ → Ω → Prop) (j : ℕ) (ω : Ω) : ℝ := by
  classical
  exact if keep j ω ∧ (∑ k ∈ Finset.range (j+1),ψ k ω)≤L ω
    then (L ω+(j:ℝ))^γ*g j ω else 0

theorem retained_gain_weight_predictable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (L : Ω → ℝ) (γ : ℝ)
    (ψ g : ℕ → Ω → ℝ) (keep : ℕ → Ω → Prop)
    (hL : Measurable[F 0] L) (hψ : ∀ j,Measurable[F j] (ψ j))
    (hg : ∀ j,Measurable[F j] (g j))
    (hkeep : ∀ j,MeasurableSet[F j] {ω|keep j ω}) (j : ℕ) :
    Measurable[F j] (retainedGainWeight L γ ψ g keep j) := by
  classical
  have htest:=prefix_test_predictable F ψ L keep hψ hL hkeep j
  letI : MeasurableSpace Ω:=F j
  exact (((hL.mono (F.mono (Nat.zero_le j)) le_rfl).add measurable_const).pow_const γ |>.mul (hg j)).ite
    htest measurable_const

theorem retained_gain_weight_nonnegative {Ω : Type*} (L : Ω → ℝ) (γ : ℝ)
    (ψ g : ℕ → Ω → ℝ) (keep : ℕ → Ω → Prop)
    (hL : ∀ ω,0≤L ω) (hg : ∀ j ω,0≤g j ω) (j : ℕ) (ω : Ω) :
    0≤retainedGainWeight L γ ψ g keep j ω := by
  classical
  unfold retainedGainWeight
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (add_nonneg (hL ω) (Nat.cast_nonneg j)) γ) (hg j ω)
  · exact le_rfl

theorem retained_gain_weight_domination {Ω : Type*} (L : Ω → ℝ) (ρ γ K C : ℝ)
    (ψ g h ell lam w : ℕ → Ω → ℝ) (keep : ℕ → Ω → Prop) (b : ℕ)
    (hL : ∀ ω,0<L ω) (hK : 0≤K) (hC : 0≤C)
    (hψ : ∀ j ω,0≤ψ j ω) (hell : ∀ j ω,0≤ell j ω) (hlam : ∀ j ω,0≤lam j ω)
    (hh : ∀ j ω,0≤h j ω)
    (hgain : ∀ j ω,keep j ω→g j ω≤K*h j ω/((L ω+(j:ℝ))*(1+h j ω)^2))
    (hupper : ∀ j ω,keep j ω→h j ω≤C*((noiseEnvelope ρ w (j+b) ω)^2/(L ω+(j:ℝ))+
      lam j ω+ψ j ω/(L ω+ell j ω))) (j : ℕ) (ω : Ω) :
    retainedGainWeight L γ ψ g keep j ω≤K*C*((L ω+(j:ℝ))^(γ-2)*(noiseEnvelope ρ w (j+b) ω)^2+
      (L ω+(j:ℝ))^(γ-1)*lam j ω+
      (L ω+(j:ℝ))^(γ-1)*prefixRetained ψ L keep j ω/(L ω+ell j ω)) := by
  classical
  by_cases ht : keep j ω ∧ (∑ k ∈ Finset.range (j+1),ψ k ω)≤L ω
  · rw [show retainedGainWeight L γ ψ g keep j ω=(L ω+(j:ℝ))^γ*g j ω by
      unfold retainedGainWeight;exact if_pos ht]
    rw [prefix_retained_agrees ψ L keep j ω ht.1 ht.2]
    exact weighted_gain_coefficient_step _ _ _ _ K C _ _ _ γ
      (add_pos_of_pos_of_nonneg (hL ω) (Nat.cast_nonneg j))
      (add_pos_of_pos_of_nonneg (hL ω) (hell j ω)) (hh j ω) hK hC
      (hgain j ω ht.1) (hupper j ω ht.1)
  · rw [show retainedGainWeight L γ ψ g keep j ω=0 by unfold retainedGainWeight;exact if_neg ht]
    exact mul_nonneg (mul_nonneg hK hC) (add_nonneg
      (add_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hL ω,Nat.cast_nonneg (α:=ℝ) j]) _) (sq_nonneg _))
        (mul_nonneg (Real.rpow_nonneg (by linarith [hL ω,Nat.cast_nonneg (α:=ℝ) j]) _) (hlam j ω)))
      (div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hL ω,Nat.cast_nonneg (α:=ℝ) j]) _)
        (prefix_retained_nonnegative ψ L keep hψ j ω)) (add_nonneg (hL ω).le (hell j ω))))

theorem source_stopped_weighted_noise (d : ℕ) (ρ γ B κ K C : ℝ)
    (hρ : 0≤ρ) (hρ1 : ρ<1) (hγ : γ<1) (hB : 0≤B) (hκ : 0<κ) (hK : 0≤K) (hC : 0≤C) :
    ∃ Ctotal : ℝ,0≤Ctotal ∧ ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
      (A : Ω → Mat d) (P : Mat d) (r : ℕ → Ω → Vec d) (H L : Ω → ℝ),
      (∀ ω,(A ω).PosDef)→Pᵀ=P→P*P=P→Measurable[F 0] A→
      (∀ j,Measurable[F 0] (r j))→Measurable[F 0] H→Measurable[F 0] L→
      (∀ ω,1≤L ω)→(∀ ω,L ω≤H ω)→(∀ ω,L ω • (1 : Mat d)≤A ω)→
      (∀ ω x,L ω*coordinateSquare x≤x ⬝ᵥ (A ω *ᵥ x))→
      (∀ j ω,coordinateSquare (r j ω)≤B)→
      ∀ (ψ g h ell w : ℕ → Ω → ℝ) (keep : ℕ → Ω → Prop) (b : ℕ),
      (∀ j,Measurable[F j] (ψ j))→(∀ j ω,0≤ψ j ω)→
      (∀ j,Measurable[F j] (g j))→(∀ j ω,0≤g j ω)→
      (∀ j,Measurable[F j] (ell j))→(∀ j ω,0≤ell j ω)→
      (∀ j,MeasurableSet[F j] {ω|keep j ω})→(∀ j ω,0≤h j ω)→
      (∀ j,Measurable[F (j+1)] (w j))→
      (∀ j,μ[(fun ω => (w j ω)^2)|F j]=ᵐ[μ] fun _ => κ)→
      (∀ j ω,keep j ω→g j ω≤K*h j ω/((L ω+(j:ℝ))*(1+h j ω)^2))→
      (∀ j ω,keep j ω→h j ω≤C*((noiseEnvelope ρ w (j+b) ω)^2/(L ω+(j:ℝ))+
        referenceLeverage (A ω) P (fun k => r k ω) (H ω) ρ j+ψ j ω/(L ω+ell j ω)))→
      let f:=fun j ω => retainedGainWeight L γ ψ g keep j ω*(w j ω)^2;
      (∀ᵐ ω∂μ,Summable (fun j => f j ω)) ∧ Integrable (fun ω => ∑' j,f j ω) μ ∧
      μ[(fun ω => ∑' j,f j ω)|F 0]≤ᵐ[μ]fun ω => Ctotal*(L ω)^(γ-1) := by
  obtain ⟨Cr,hCr,href⟩:=source_reference_weighted_series d ρ B γ hρ hρ1 hB hγ
  let Cv:=(κ*((1-ρ)⁻¹)^2)*(1+1/(1-γ))
  let Ct:=κ*(K*C)*(Cv+Cr+1)
  have hCv : 0≤Cv := by dsimp only [Cv];have hd:=sub_pos.mpr hρ1;have hg:=sub_pos.mpr hγ;positivity
  have hCt : 0≤Ct := by dsimp only [Ct];positivity
  refine ⟨Ct,hCt,?_⟩
  intro Ω mΩ μ _ F A P r H L hA hPs hPi hAm hrm hHm hLm hL hHL hAL hprior hr ψ g h ell w keep b hψm hψ hgm hg hellm hell hkeep hh hw hvar hgain hupper
  dsimp only
  let lam:=fun j ω => referenceLeverage (A ω) P (fun k => r k ω) (H ω) ρ j
  let a:=fun (j : ℕ) (ω : Ω) => (L ω+(j:ℝ))^(γ-2)*(noiseEnvelope ρ w (j+b) ω)^2
  let bb:=fun (j : ℕ) (ω : Ω) => (L ω+(j:ℝ))^(γ-1)*lam j ω
  let c:=fun (j : ℕ) (ω : Ω) => (L ω+(j:ℝ))^(γ-1)*prefixRetained ψ L keep j ω/(L ω+ell j ω)
  let u:=retainedGainWeight L γ ψ g keep
  have hLp (ω : Ω) : 0<L ω := lt_of_lt_of_le zero_lt_one (hL ω)
  have hpowm : Measurable[F 0] (fun ω => (L ω)^(γ-1)):=hLm.pow_const _
  have hlamm (j : ℕ) : Measurable[F 0] (lam j) :=
    @reference_leverage_initial_measurable Ω (F 0) d A P r H ρ hAm hrm hHm j
  have hlam (j : ℕ) (ω : Ω) : 0≤lam j ω :=
    actual_reference_leverage_nonnegative (A ω) P (hA ω) hPs hPi (fun k => r k ω) (H ω) ρ
      ((hLp ω).trans_le (hHL ω)) hρ j
  have hbpred (j : ℕ) : Measurable[F j] (bb j) :=
    (((hLm.add measurable_const).pow_const _).mul (hlamm j)).mono (F.mono (Nat.zero_le j)) le_rfl
  have hcpred (j : ℕ) : Measurable[F j] (c j) := by
    have hret:=prefix_retained_predictable F ψ L keep hψm hLm hkeep j
    letI : MeasurableSpace Ω:=F j
    exact ((((hLm.mono (F.mono (Nat.zero_le j)) le_rfl).add measurable_const).pow_const _).mul
      hret).div
        ((hLm.mono (F.mono (Nat.zero_le j)) le_rfl).add (hellm j))
  have han (j : ℕ) (ω : Ω) : 0≤a j ω:=mul_nonneg
    (Real.rpow_nonneg (add_nonneg (hLp ω).le (Nat.cast_nonneg j)) _) (sq_nonneg _)
  have hbn (j : ℕ) (ω : Ω) : 0≤bb j ω:=mul_nonneg
    (Real.rpow_nonneg (add_nonneg (hLp ω).le (Nat.cast_nonneg j)) _) (hlam j ω)
  have hcn (j : ℕ) (ω : Ω) : 0≤c j ω:=div_nonneg (mul_nonneg
    (Real.rpow_nonneg (add_nonneg (hLp ω).le (Nat.cast_nonneg j)) _) (prefix_retained_nonnegative ψ L keep hψ j ω))
      (add_nonneg (hLp ω).le (hell j ω))
  have hbr (ω : Ω) := href (A ω) P (hA ω) hPs hPi (fun k => r k ω) (H ω) (L ω)
    (hL ω) (hHL ω) (hAL ω) (hprior ω) (fun j => hr j ω)
  have hbce:=predictable_series_of_pathwise_budget μ F bb (fun ω => Cr*(L ω)^(γ-1)) hbpred hbn
    (measurable_const.mul hpowm) (fun N ω => by
      have he : (fun j : ℕ => bb j ω)=(fun j : ℕ => referenceLeverage (A ω) P (fun k => r k ω) (H ω) ρ j*(L ω+(j:ℝ))^(γ-1)) := by funext j;exact mul_comm _ _
      change (∑ j ∈ Finset.range N,bb j ω)≤_
      exact ((he.symm ▸ (hbr ω).1).sum_le_tsum (Finset.range N) (fun j hj => hbn j ω)).trans (by simpa only [he] using (hbr ω).2))
  have hcc (ω : Ω):=prefix_retained_weighted_series ψ L keep ell γ hγ hψ hLp hell ω
  have hcce:=predictable_series_of_pathwise_budget μ F c (fun ω => (L ω)^(γ-1)) hcpred hcn hpowm
    (fun N ω => ((hcc ω).1.sum_le_tsum (Finset.range N) (fun j hj => hcn j ω)).trans (hcc ω).2)
  have hu : ∀ j,Measurable[F j] (u j):=retained_gain_weight_predictable F L γ ψ g keep hLm hψm hgm hkeep
  have hun : ∀ j ω,0≤u j ω:=retained_gain_weight_nonnegative L γ ψ g keep (fun ω => (hLp ω).le) hg
  have hace:=noise_envelope_weighted_square_series μ F ρ γ κ hρ hρ1 hγ hκ w hw hvar L hLm hL b
  have hace' : positiveConditionalMoment (F 0) μ (fun ω => ∑' j : ℕ,ENNReal.ofReal (a j ω))≤ᵐ[μ]
      fun ω => ENNReal.ofReal (Cv*(L ω)^(γ-1)):=hace
  have huc:=positive_series_three_bounds (F 0) μ (F.le 0) u a bb c
    (fun j => (hu j).mono (F.le j) le_rfl)
    (fun j => (((hLm.add measurable_const).pow_const _).mono (F.le 0) le_rfl).mul
      (((noise_envelope_adapted F ρ w hw (j+b)).mono (F.le (j+b)) le_rfl).pow_const 2))
    (fun j => (hbpred j).mono (F.le j) le_rfl) (fun j => (hcpred j).mono (F.le j) le_rfl)
    han hbn hcn (K*C) (mul_nonneg hK hC)
    (fun ω => Cv*(L ω)^(γ-1)) (fun ω => Cr*(L ω)^(γ-1)) (fun ω => (L ω)^(γ-1))
    (retained_gain_weight_domination L ρ γ K C ψ g h ell lam w keep b hLp hK hC hψ hell hlam hh hgain hupper)
    hace' hbce hcce
    (fun ω => mul_nonneg hCv (Real.rpow_nonneg (hLp ω).le _))
    (fun ω => mul_nonneg hCr (Real.rpow_nonneg (hLp ω).le _))
    (fun ω => Real.rpow_nonneg (hLp ω).le _)
  have hvarp (j : ℕ) : positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal ((w j ω)^2))≤ᵐ[μ]fun _ => ENNReal.ofReal κ := by
    have hp:=positive_moment_ofReal (F j) μ (F.le j) (fun ω => (w j ω)^2)
      (((hw j).mono (F.le (j+1)) le_rfl).pow_const 2)
      (GramCov.NoiseSquare.square_integrable_of_positive_conditional_variance F w κ hκ hvar j)
      (ae_of_all μ (fun ω => sq_nonneg _))
    filter_upwards [hp,hvar j] with ω hp hv
    exact (hp.trans (congrArg ENNReal.ofReal hv)).le
  have hnce:=predictable_noise_series_transfer μ F u w κ hκ.le hu hun
    (fun j => (hw j).mono (F.le (j+1)) le_rfl) hvarp
  have hce : positiveConditionalMoment (F 0) μ (fun ω => ∑' j : ℕ,ENNReal.ofReal (u j ω*(w j ω)^2))≤ᵐ[μ]
      fun ω => ENNReal.ofReal (Ct*(L ω)^(γ-1)) := by
    filter_upwards [hnce,huc] with ω hn hc
    apply hn.trans
    apply (mul_le_mul_left' hc (ENNReal.ofReal κ)).trans_eq
    rw [←ENNReal.ofReal_mul hκ.le]
    congr 1
    dsimp only [Ct]
    ring
  exact nonnegative_series_of_positive_budget (F 0) μ (F.le 0) _
    (fun j => ((hu j).mono (F.le j) le_rfl).mul (((hw j).mono (F.le (j+1)) le_rfl).pow_const 2))
    (fun j ω => mul_nonneg (hun j ω) (sq_nonneg _)) (fun ω => Ct*(L ω)^(γ-1)) Ct
    (measurable_const.mul hpowm) (fun ω => mul_nonneg hCt (Real.rpow_nonneg (hLp ω).le _))
    (fun ω => by
      have hp : (L ω)^(γ-1)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (hL ω) (by linarith)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hp hCt) hce

end GramCov.LocalEnergy
