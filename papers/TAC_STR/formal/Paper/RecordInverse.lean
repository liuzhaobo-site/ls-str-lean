import Paper.RecordApplication
import Paper.SourceRational

set_option autoImplicit false
namespace GramCov.RecordMeasure
open MeasureTheory Matrix AddCircle RLS
open scoped BigOperators Topology NNReal ENNReal ComplexConjugate
local instance inversePeriodPositive : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

noncomputable def realRecordGram (h : ℤ →₀ ℝ) (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ t∈recordTimes h d,Matrix.vecMulVec (fun i : Fin d=>h (t-(i:ℤ))) (fun i : Fin d=>h (t-(i:ℤ)))

noncomputable def realRecordCross {m : ℕ} (h : ℤ →₀ ℝ) (c : Fin m → ℕ → ℝ) (d : ℕ) : Matrix (Fin m) (Fin d) ℝ :=
  ∑ t∈recordTimes h d,Matrix.vecMulVec (fun s=>realRecordResponse h (c s) t) (fun j : Fin d=>h (t-(j:ℤ)))

/-- The inverse estimate for the source's actual two Fourier records: neither moment-matrix identity is assumed. -/
theorem actual_rational_records_inverse_uniform {m d : ℕ} (P : Fin m → Polynomial ℝ)
    (B : Polynomial ℝ) (hB : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0) :
    ∃ c : Fin m → ℕ → ℝ,∃ K : ℝ,0≤K ∧
      (∀ s,Summable (fun n=>|c s n|)) ∧
      (∀ s,∃ a C : ℝ,0<a ∧ a<1 ∧ 0<C ∧ ∀ n : ℕ,|c s n|≤C*a^n) ∧
      (∀ s,(B : PowerSeries ℝ)*PowerSeries.mk (c s)=(P s : PowerSeries ℝ)) ∧
      ∀ (h g : ℤ →₀ ℝ)
        (G : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin m) (Fin d) ℝ)
        (W Ew : Matrix (Fin d) (Fin d) ℝ) (Z Ec : Matrix (Fin m) (Fin d) ℝ)
        (M₀ : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) ℝ)
        (v : ℕ → Fin m ⊕ Fin d → ℝ) (time : ℕ) (L a H K₀ : ℝ),
        0<L → 0≤a → H≤L/2 →
        (M₀-L • (1:Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) ℝ)).PosSemidef →
        Matrix.fromBlocks G C Cᵀ W=M₀+(time:ℝ) • strongProjection (Fin m) (Fin d)+
          (∑ j∈Finset.range time,Matrix.vecMulVec (v j) (v j))+a • weakProjection (Fin m) (Fin d) →
        W=realRecordGram h d+realRecordGram g d+a • (1:Matrix (Fin d) (Fin d) ℝ)+Ew →
        C=realRecordCross h c d+realRecordCross g c d+Z+Ec →
        ‖euclideanOperator Ew‖+‖euclideanOperator Ec‖≤H →
        ‖euclideanOperator Z‖≤K₀*L →
        ‖euclideanOperator (strongProjection (Fin m) (Fin d)*(Matrix.fromBlocks G C Cᵀ W)⁻¹)‖≤
          (K+K₀)/(L+(time:ℝ)) := by
  classical
  obtain ⟨R,hR,hT⟩:=GramCov.SourceWeak.minimum_phase_rational_vector_analytic m B P hB
  obtain ⟨K,hK,hbound⟩:=analytic_filter_schur_uniform (d:=d)
    (fun s z=>Polynomial.aeval z (P s)/Polynomial.aeval z B) R hR hT
  obtain ⟨c,hcabs,hcgeom,hclaw,hrecords⟩:=source_rational_pair_record_representation (d:=d) P B hB
  refine ⟨c,K,hK,hcabs,hcgeom,hclaw,?_⟩
  intro h g G C W Ew Z Ec M₀ v time L a H K₀ hL ha hH hM hblock hW hC hE hZ
  letI:=pair_record_measure_finite h g
  have hz : ∀ x : AddCircle (1:ℝ),‖fourier 1 x‖≤1 :=by
    intro x
    simp only [fourier_apply,Circle.norm_coe,le_refl]
  exact hbound (recordMeasure h+recordMeasure g) (fun x=>fourier 1 x)
    (fourier 1).continuous.measurable hz G C W (realRecordGram h d+realRecordGram g d) Ew
    (realRecordCross h c d+realRecordCross g c d) Z Ec M₀ v time L a H K₀
    hL ha hH hM hblock hW hC hE hZ (hrecords h g).1 (hrecords h g).2

end GramCov.RecordMeasure
