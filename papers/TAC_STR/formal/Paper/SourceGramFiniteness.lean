import Paper.AnalyticSchurUniform
set_option autoImplicit false
namespace GramCov.RecordMeasure
open Matrix MeasureTheory
open scoped ENNReal

theorem positive_zeroth_gram_implies_finite {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (z : Ω→ℂ) (k : ℕ) (W : GramCov.RLS.Mat (k+1))
    (hW : W.map (algebraMap ℝ ℂ)=GramCov.measuredGram μ z) (hpos : 0<W 0 0) :
    IsFiniteMeasure μ := by
  by_contra hn
  have hinf : μ Set.univ=∞:=not_isFiniteMeasure_iff.mp hn
  have h00:=congrFun (congrFun hW (0:Fin (k+1))) (0:Fin (k+1))
  simp only [Matrix.map_apply,GramCov.measuredGram,Fin.val_zero,pow_zero,star_one,mul_one,integral_const] at h00
  have hzero : μ.real Set.univ=0:=by simp only [Measure.real,hinf,ENNReal.toReal_top]
  rw [hzero,zero_smul] at h00
  have hh : W 0 0=0:=by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_zero] using h00
  linarith

end GramCov.RecordMeasure
