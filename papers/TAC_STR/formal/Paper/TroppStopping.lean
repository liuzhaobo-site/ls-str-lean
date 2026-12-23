import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
namespace GramCov
open MeasureTheory Filter
open scoped ProbabilityTheory Topology

-- Scalar first-crossing step needed after the accepted original Tropp lemma.
-- Source latex/main.tex:333-334; no matrix concentration assertion is assumed here.
theorem supermartingale_finite_crossing {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (S : ℕ → Ω → ℝ) (hS : Supermartingale S ℱ μ)
    (hn : ∀ n ω, 0 ≤ S n ω) (a : ℝ) (ha : 0 ≤ a) (N : ℕ) :
    μ[({ω | ∃ n ≤ N, a ≤ S n ω}.indicator (fun _ => a)) | ℱ 0] ≤ᵐ[μ] S 0 := by
  classical
  let τ := hitting S (Set.Ici a) 0 N
  have ht : IsStoppingTime ℱ τ := hitting_isStoppingTime hS.adapted measurableSet_Ici
  have hb : ∀ ω, τ ω ≤ N := hitting_le
  have hstop : Supermartingale (stoppedProcess S τ) ℱ μ := by
    have heq : -stoppedProcess (-S) τ = stoppedProcess S τ := by
      ext n ω
      simp [stoppedProcess]
    simpa only [heq] using (hS.neg.stoppedProcess ht).neg
  have he : stoppedProcess S τ N = stoppedValue S τ := by
    funext ω
    simp only [stoppedProcess,stoppedValue,min_eq_right (hb ω)]
  have h0 : stoppedProcess S τ 0 = S 0 := by
    funext ω
    simp [stoppedProcess]
  have hc := hstop.condExp_ae_le (Nat.zero_le N)
  rw [he,h0] at hc
  have hm : MeasurableSet {ω | ∃ n ≤ N, a ≤ S n ω} := by
    simp only [show {ω | ∃ n ≤ N, a ≤ S n ω} = ⋃ n, ⋃ (_ : n ≤ N), {ω | a ≤ S n ω} by ext; simp]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      measurableSet_le measurable_const ((hS.stronglyMeasurable n).mono (ℱ.le n)).measurable
  have hi : Integrable ({ω | ∃ n ≤ N, a ≤ S n ω}.indicator (fun _ => a)) μ :=
    (integrable_const a).indicator hm
  have hp : ({ω | ∃ n ≤ N, a ≤ S n ω}.indicator (fun _ => a)) ≤ᵐ[μ] stoppedValue S τ := by
    refine Eventually.of_forall fun ω => ?_
    by_cases h : ∃ n ≤ N, a ≤ S n ω
    · simp only [Set.indicator_apply,Set.mem_setOf_eq,if_pos h]
      exact stoppedValue_hitting_mem (by
        obtain ⟨n,hn,hs⟩ := h
        exact ⟨n,⟨Nat.zero_le n,hn⟩,hs⟩)
    · simp only [Set.indicator_apply,Set.mem_setOf_eq,if_neg h]
      exact hn (τ ω) ω
  have hsi : Integrable (stoppedValue S τ) μ := he ▸ hstop.integrable N
  exact (condExp_mono hi hsi hp).trans hc

theorem supermartingale_all_time_crossing {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (S : ℕ → Ω → ℝ) (hS : Supermartingale S ℱ μ)
    (hn : ∀ n ω, 0 ≤ S n ω) (a : ℝ) (ha : 0 ≤ a) :
    μ[({ω | ∃ n, a ≤ S n ω}.indicator (fun _ => a)) | ℱ 0] ≤ᵐ[μ] S 0 := by
  classical
  let A : ℕ → Set Ω := fun N => {ω | ∃ n ≤ N, a ≤ S n ω}
  let B : Set Ω := {ω | ∃ n, a ≤ S n ω}
  let c : ℕ → Ω → ℝ := fun N => (A N).indicator (fun _ => a)
  let f : Ω → ℝ := B.indicator (fun _ => a)
  have hAm (N : ℕ) : MeasurableSet (A N) := by
    have he : A N = ⋃ n, ⋃ (_ : n ≤ N), {ω | a ≤ S n ω} := by ext; simp [A]
    rw [he]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      measurableSet_le measurable_const ((hS.stronglyMeasurable n).mono (ℱ.le n)).measurable
  have hBm : MeasurableSet B := by
    have he : B = ⋃ n, {ω | a ≤ S n ω} := by ext; simp [B]
    rw [he]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_le measurable_const ((hS.stronglyMeasurable n).mono (ℱ.le n)).measurable
  have hci (N : ℕ) : Integrable (c N) μ := (integrable_const a).indicator (hAm N)
  have hfi : Integrable f μ := (integrable_const a).indicator hBm
  have hnorm (N : ℕ) (ω : Ω) : ‖c N ω‖ ≤ a := by
    by_cases h : ω ∈ A N
    · simp [c,Set.indicator_of_mem h,Real.norm_of_nonneg ha]
    · simp [c,Set.indicator_of_notMem h,ha]
  have hlim (ω : Ω) : Tendsto (fun N => c N ω) atTop (𝓝 (f ω)) := by
    by_cases h : ω ∈ B
    · obtain ⟨n,hnω⟩ := h
      have he : ∀ᶠ N in atTop, c N ω = f ω := by
        filter_upwards [eventually_ge_atTop n] with N hN
        have hA : ω ∈ A N := ⟨n,hN,hnω⟩
        simp [c,f,Set.indicator_of_mem hA,Set.indicator_of_mem (show ω ∈ B from ⟨n,hnω⟩)]
      exact (tendsto_congr' he).2 tendsto_const_nhds
    · have he : (fun N => c N ω) = fun _ => f ω := by
        funext N
        have hA : ω ∉ A N := fun ⟨n,_,hnω⟩ => h ⟨n,hnω⟩
        simp [c,f,Set.indicator_of_notMem hA,Set.indicator_of_notMem h]
      rw [he]
      exact tendsto_const_nhds
  have hset (s : Set Ω) (hs : MeasurableSet[ℱ 0] s) :
      (∫ ω in s, f ω ∂μ) ≤ ∫ ω in s, S 0 ω ∂μ := by
    have hconv := tendsto_integral_of_dominated_convergence (μ := μ.restrict s)
      (fun _ => a) (fun N => (hci N).1.restrict) (integrable_const a)
      (fun N => Eventually.of_forall (hnorm N)) (Eventually.of_forall hlim)
    apply le_of_tendsto hconv
    refine Eventually.of_forall fun N => ?_
    have hfinite := supermartingale_finite_crossing μ ℱ S hS hn a ha N
    have hi := setIntegral_mono_ae (s := s) integrable_condExp.integrableOn (hS.integrable 0).integrableOn
      hfinite
    change (∫ ω in s, μ[c N | ℱ 0] ω ∂μ) ≤ ∫ ω in s, S 0 ω ∂μ at hi
    rwa [setIntegral_condExp (ℱ.le 0) (hci N) hs] at hi
  suffices hh : μ[f | ℱ 0] ≤ᵐ[μ.trim (ℱ.le 0)] S 0 by
    exact ae_le_of_ae_le_trim hh
  apply ae_le_of_forall_setIntegral_le
    (integrable_condExp.trim (ℱ.le 0) stronglyMeasurable_condExp)
    ((hS.integrable 0).trim (ℱ.le 0) (hS.stronglyMeasurable 0))
  intro s hs _
  rw [← setIntegral_trim (ℱ.le 0) stronglyMeasurable_condExp hs,
    ← setIntegral_trim (ℱ.le 0) (hS.stronglyMeasurable 0) hs,
    setIntegral_condExp (ℱ.le 0) hfi hs]
  exact hset s hs

theorem certified_time_uniform_conditional_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (S : ℕ → Ω → ℝ) (hS : Supermartingale S ℱ μ)
    (hn : ∀ n ω, 0 ≤ S n ω) (d R : ℝ) (h0 : S 0 = fun _ => d)
    (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n))
    (hcert : ∀ n ω, ω ∈ A n → Real.exp R ≤ S n ω) :
    μ[((⋃ n, A n).indicator (fun _ => (1:ℝ))) | ℱ 0] ≤ᵐ[μ]
      fun _ => d*Real.exp (-R) := by
  classical
  let B : Set Ω := {ω | ∃ n, Real.exp R ≤ S n ω}
  have hB : MeasurableSet B := by
    have he : B = ⋃ n, {ω | Real.exp R ≤ S n ω} := by ext; simp [B]
    rw [he]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_le measurable_const ((hS.stronglyMeasurable n).mono (ℱ.le n)).measurable
  have hiA : Integrable ((⋃ n, A n).indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const 1).indicator (MeasurableSet.iUnion hA)
  have hiB : Integrable (B.indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const 1).indicator hB
  have hAB : ((⋃ n, A n).indicator (fun _ => (1:ℝ))) ≤ᵐ[μ] B.indicator (fun _ => (1:ℝ)) := by
    refine Eventually.of_forall fun ω => ?_
    by_cases h : ω ∈ ⋃ n, A n
    · obtain ⟨n,hnω⟩ := Set.mem_iUnion.mp h
      have hb : ω ∈ B := ⟨n,hcert n ω hnω⟩
      simp [Set.indicator_of_mem h,Set.indicator_of_mem hb]
    · simp [Set.indicator_of_notMem h,Set.indicator_nonneg (fun _ _ => zero_le_one)]
  have hab := condExp_mono (m := ℱ 0) hiA hiB hAB
  have hall := supermartingale_all_time_crossing μ ℱ S hS hn (Real.exp R) (Real.exp_pos R).le
  rw [h0] at hall
  have he : B.indicator (fun _ => Real.exp R) = Real.exp R • B.indicator (fun _ => (1:ℝ)) := by
    ext ω
    by_cases h : ω ∈ B <;> simp [Set.indicator_of_mem,Set.indicator_of_notMem,h]
  change μ[B.indicator (fun _ => Real.exp R) | ℱ 0] ≤ᵐ[μ] (fun _ => d) at hall
  rw [he] at hall
  filter_upwards [hab,hall,condExp_smul (μ := μ) (Real.exp R) (B.indicator (fun _ => (1:ℝ))) (ℱ 0)] with ω hle hbound hsmul
  rw [hsmul] at hbound
  change Real.exp R * μ[B.indicator (fun _ => (1:ℝ)) | ℱ 0] ω ≤ d at hbound
    -- The conditional scalar pull-out is a.e., so rewrite it before dividing.
  have hb : μ[B.indicator (fun _ => (1:ℝ)) | ℱ 0] ω ≤ d / Real.exp R := by
    apply (le_div_iff₀ (Real.exp_pos R)).2
    have hx := hbound
    rw [mul_comm]
    exact hx
  calc
    _ ≤ μ[B.indicator (fun _ => (1:ℝ)) | ℱ 0] ω := hle
    _ ≤ d / Real.exp R := hb
    _ = d*Real.exp (-R) := by rw [Real.exp_neg]; rfl

end GramCov
