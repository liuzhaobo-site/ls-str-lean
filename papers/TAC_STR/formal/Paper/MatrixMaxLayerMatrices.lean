import Paper.MatrixMaxDeterminant
import Paper.MatrixMaxTimes

set_option autoImplicit false
namespace GramCov
open Real Matrix RLS MeasureTheory Set
open scoped MatrixOrder BigOperators

noncomputable def matrixmaxDetRatio {Ω : Type*} {d : ℕ} (B : ℕ → Ω → Mat d) (t : ℕ) (ω : Ω) : ℝ :=
  (B t ω).det/(B 0 ω).det

theorem matrixmax_det_ratio_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (B : ℕ → Ω → Mat d) (hB : ∀ t,Measurable (B t)) (t : ℕ) :
    Measurable (matrixmaxDetRatio B t) := by
  have hdet : Measurable (fun A : Mat d => A.det) := continuous_id.matrix_det.measurable
  exact (hdet.comp (hB t)).div (hdet.comp (hB 0))

theorem matrixmax_det_ratio_initial {Ω : Type*} {d : ℕ}
    (B : ℕ → Ω → Mat d) (hB : ∀ t ω,(B t ω).PosDef) (ω : Ω) : matrixmaxDetRatio B 0 ω=1 := by
  exact div_self (hB 0 ω).det_pos.ne'

theorem matrixmax_det_ratio_mono {Ω : Type*} {d : ℕ}
    (B : ℕ → Ω → Mat d) (hB : ∀ t ω,(B t ω).PosDef) (hmono : ∀ ω,Monotone (fun t => B t ω))
    (ω : Ω) : Monotone (fun t => matrixmaxDetRatio B t ω) := by
  intro t u htu
  exact div_le_div_of_nonneg_right (matrixmax_det_mono (B t ω) (B u ω) (hB t ω) (hB u ω)
    (hmono ω htu)) (hB 0 ω).det_pos.le

theorem matrixmax_layer_endpoint_matrices {Ω : Type*} {d : ℕ}
    (B : ℕ → Ω → Mat d) (hB : ∀ t ω,(B t ω).PosDef) (hmono : ∀ ω,Monotone (fun t => B t ω))
    (T k : ℕ) (ω : Ω) :
    B (matrixmaxLayerEnd (matrixmaxDetRatio B) T k ω) ω≤
      (2:ℝ) • B (matrixmaxLayerStart (matrixmaxDetRatio B) T k ω) ω := by
  let β := matrixmaxDetRatio B
  let a := matrixmaxLayerStart β T k ω
  let b := matrixmaxLayerEnd β T k ω
  have hratio := matrixmax_layer_endpoint_ratio β (matrixmax_det_ratio_mono B hB hmono)
    (matrixmax_det_ratio_initial B hB) T k ω
  have hdet : (B b ω).det≤2*(B a ω).det := by
    change (B b ω).det/(B 0 ω).det≤2*((B a ω).det/(B 0 ω).det) at hratio
    have hden := (hB 0 ω).det_pos
    apply (div_le_div_iff_of_pos_right hden).mp
    simpa only [mul_div_assoc] using hratio
  by_cases hab : a≤b
  · exact matrixmax_relative_det_comparison (B a ω) (B b ω) (hB a ω) (hB b ω) (hmono ω hab) 2 hdet
  · apply (hmono ω (Nat.le_of_lt (Nat.lt_of_not_ge hab))).trans
    have hpos : 0≤B a ω := (hB a ω).posSemidef.nonneg
    simpa only [two_smul] using le_add_of_nonneg_right hpos

theorem matrixmax_layer_gram_budget {Ω : Type*} {d : ℕ}
    (B : ℕ → Ω → Mat d) (hB : ∀ t ω,(B t ω).PosDef) (hmono : ∀ ω,Monotone (fun t => B t ω))
    (v : ℕ → Ω → Vec d) (K : ℝ) (hK : 0≤K)
    (hbudget : ∀ t ω,(∑ j ∈ Finset.range t,vecMulVec (v j ω) (v j ω))≤K • B t ω)
    (T k : ℕ) (ω : Ω) :
    (∑ j ∈ Finset.range (matrixmaxLayerEnd (matrixmaxDetRatio B) T k ω),
      vecMulVec (v j ω) (v j ω))≤
        (2*K) • B (matrixmaxLayerStart (matrixmaxDetRatio B) T k ω) ω := by
  have hb := hbudget (matrixmaxLayerEnd (matrixmaxDetRatio B) T k ω) ω
  have hc := matrixmax_layer_endpoint_matrices B hB hmono T k ω
  have hscale : K • B (matrixmaxLayerEnd (matrixmaxDetRatio B) T k ω) ω≤
      (2*K) • B (matrixmaxLayerStart (matrixmaxDetRatio B) T k ω) ω := by
    have h := (Matrix.le_iff.mp hc).smul hK
    apply Matrix.le_iff.mpr
    simpa only [smul_sub,smul_smul,mul_comm K 2] using h
  exact hb.trans hscale

end GramCov
