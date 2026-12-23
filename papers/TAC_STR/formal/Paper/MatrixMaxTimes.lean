import Paper.MatrixMaxLayers

set_option autoImplicit false
namespace GramCov
open Real MeasureTheory Set
open scoped BigOperators

noncomputable def matrixmaxLayerStart {Ω : Type*} (β : ℕ → Ω → ℝ) (T k : ℕ) (ω : Ω) : ℕ := by
  classical
  exact Nat.find (show ∃ n : ℕ,(2:ℝ)^k≤β n ω ∨ n=T from ⟨T,Or.inr rfl⟩)

noncomputable def matrixmaxLayerEnd {Ω : Type*} (β : ℕ → Ω → ℝ) (T k : ℕ) (ω : Ω) : ℕ := by
  classical
  exact Nat.findGreatest (fun n => β n ω<(2:ℝ)^(k+1)) T

theorem matrixmax_layer_times_measurable {Ω : Type*} [MeasurableSpace Ω]
    (β : ℕ → Ω → ℝ) (hβ : ∀ n,Measurable (β n)) (T k : ℕ) :
    Measurable (matrixmaxLayerStart β T k) ∧ Measurable (matrixmaxLayerEnd β T k) := by
  classical
  constructor
  · exact measurable_find _ (fun n =>
      (measurableSet_le measurable_const (hβ n)).union (MeasurableSet.const (n=T)))
  · exact measurable_findGreatest (fun n _ => measurableSet_lt (hβ n) measurable_const)

theorem matrixmax_layer_times_bounds {Ω : Type*} (β : ℕ → Ω → ℝ) (T k : ℕ) (ω : Ω) :
    matrixmaxLayerStart β T k ω≤T ∧ matrixmaxLayerEnd β T k ω≤T := by
  classical
  exact ⟨Nat.find_min' _ (Or.inr rfl),Nat.findGreatest_le T⟩

theorem matrixmax_layer_window {Ω : Type*} (β : ℕ → Ω → ℝ) (T k t : ℕ) (ω : Ω)
    (ht : t≤T) (hlower : (2:ℝ)^k≤β t ω) (hupper : β t ω<(2:ℝ)^(k+1)) :
    matrixmaxLayerStart β T k ω≤t ∧ t≤matrixmaxLayerEnd β T k ω ∧
      (2:ℝ)^k≤β (matrixmaxLayerStart β T k ω) ω := by
  classical
  have hs : matrixmaxLayerStart β T k ω≤t := Nat.find_min' _ (Or.inl hlower)
  refine ⟨hs,Nat.le_findGreatest ht hupper,?_⟩
  have hspec : (2:ℝ)^k≤β (matrixmaxLayerStart β T k ω) ω ∨ matrixmaxLayerStart β T k ω=T :=
    by simpa only [matrixmaxLayerStart] using
      (Nat.find_spec (show ∃ n : ℕ,(2:ℝ)^k≤β n ω ∨ n=T from ⟨T,Or.inr rfl⟩))
  rcases hspec with hspec|hspec
  · exact hspec
  · have he : matrixmaxLayerStart β T k ω=t := hs.antisymm (ht.trans_eq hspec.symm)
    simpa only [he] using hlower

theorem matrixmax_layer_endpoint_ratio {Ω : Type*} (β : ℕ → Ω → ℝ)
    (hβ : ∀ ω,Monotone (fun n => β n ω)) (hzero : ∀ ω,β 0 ω=1)
    (T k : ℕ) (ω : Ω) :
    β (matrixmaxLayerEnd β T k ω) ω≤2*β (matrixmaxLayerStart β T k ω) ω := by
  classical
  have hz : (1:ℝ)<2^(k+1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)
  have hend : β (matrixmaxLayerEnd β T k ω) ω<(2:ℝ)^(k+1) := by
    exact Nat.findGreatest_spec (P := fun n => β n ω<(2:ℝ)^(k+1))
      (Nat.zero_le T) (by simpa only [hzero ω] using hz)
  have hspec : (2:ℝ)^k≤β (matrixmaxLayerStart β T k ω) ω ∨ matrixmaxLayerStart β T k ω=T :=
    by simpa only [matrixmaxLayerStart] using
      (Nat.find_spec (show ∃ n : ℕ,(2:ℝ)^k≤β n ω ∨ n=T from ⟨T,Or.inr rfl⟩))
  rcases hspec with hspec|hspec
  · rw [pow_succ] at hend
    linarith
  · have ht := (matrixmax_layer_times_bounds β T k ω).2
    have ht' : matrixmaxLayerEnd β T k ω≤matrixmaxLayerStart β T k ω := ht.trans_eq hspec.symm
    have hmon : β (matrixmaxLayerEnd β T k ω) ω≤β (matrixmaxLayerStart β T k ω) ω := hβ ω ht'
    have hpos : 0≤β (matrixmaxLayerStart β T k ω) ω := by
      have h : β 0 ω≤β (matrixmaxLayerStart β T k ω) ω := hβ ω (Nat.zero_le (matrixmaxLayerStart β T k ω))
      rw [hzero ω] at h
      linarith
    linarith

end GramCov
