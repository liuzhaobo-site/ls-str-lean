import Paper.RecordFourier
import Paper.SourceKernel

set_option autoImplicit false
namespace GramCov.RecordMeasure
open MeasureTheory Matrix AddCircle
open scoped BigOperators Topology NNReal ENNReal ComplexConjugate
local instance applicationPeriodPositive : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

noncomputable def realRecordResponse (h : ℤ →₀ ℝ) (c : ℕ → ℝ) (t : ℤ) : ℝ :=
  ∑ l∈h.support,h l*(if 0≤t-l then c (t-l).toNat else 0)

theorem record_response_real_cast (h : ℤ →₀ ℝ) (c : ℕ → ℝ) (t : ℤ) :
    (realRecordResponse h c t:ℂ)=recordResponse h (fun n=>(c n:ℂ)) t := by
  simp only [realRecordResponse,recordResponse,causalCoefficient]
  push_cast
  apply Finset.sum_congr rfl
  intro l hl
  split_ifs <;> simp only [Complex.ofReal_zero]

theorem actual_real_record_gram (h : ℤ →₀ ℝ) (d : ℕ) :
    ((∑ t∈recordTimes h d,Matrix.vecMulVec (fun i : Fin d=>h (t-(i:ℤ)))
      (fun i : Fin d=>h (t-(i:ℤ)))).map (algebraMap ℝ ℂ))=
      measuredGram (d:=d) (recordMeasure h) (fun x=>fourier 1 x) := by
  rw [record_measure_actual_weak_gram]
  ext i j
  simp only [Matrix.map_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,map_sum,map_mul]
  rfl

theorem actual_real_record_cross {m d : ℕ} (h : ℤ →₀ ℝ)
    (c : Fin m → ℕ → ℝ) (hc : ∀ s,Summable (fun n=>|c s n|))
    (T : Fin m → ℂ → ℂ)
    (hT : ∀ s z,‖z‖=1 → HasSum (fun n : ℕ=>(c s n:ℂ)*z^n) (T s z)) :
    ((∑ t∈recordTimes h d,Matrix.vecMulVec
      (fun s=>realRecordResponse h (c s) t) (fun j : Fin d=>h (t-(j:ℤ)))).map (algebraMap ℝ ℂ))=
      measuredCross (d:=d) (recordMeasure h) (fun x=>fourier 1 x) T := by
  rw [record_measure_actual_cross h (fun s n=>(c s n:ℂ))
    (fun s=>by simpa only [Complex.norm_real,Real.norm_eq_abs] using hc s) T hT]
  ext i j
  simp only [Matrix.map_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,map_sum,map_mul]
  simp only [show algebraMap ℝ ℂ=Complex.ofRealHom by rfl,Complex.ofRealHom_eq_coe,
    record_response_real_cast]

theorem source_rational_record_representation {m d : ℕ} (P : Fin m → Polynomial ℝ)
    (B : Polynomial ℝ) (hB : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0) :
    ∃ c : Fin m → ℕ → ℝ,(∀ s,Summable (fun n=>|c s n|)) ∧
      (∀ s,∃ a C : ℝ,0<a ∧ a<1 ∧ 0<C ∧ ∀ n : ℕ,|c s n|≤C*a^n) ∧
      (∀ s,(B : PowerSeries ℝ)*PowerSeries.mk (c s)=(P s : PowerSeries ℝ)) ∧
      ∀ h : ℤ →₀ ℝ,
        ((∑ t∈recordTimes h d,Matrix.vecMulVec (fun i : Fin d=>h (t-(i:ℤ)))
          (fun i : Fin d=>h (t-(i:ℤ)))).map (algebraMap ℝ ℂ))=
            measuredGram (d:=d) (recordMeasure h) (fun x=>fourier 1 x) ∧
        ((∑ t∈recordTimes h d,Matrix.vecMulVec
          (fun s=>realRecordResponse h (c s) t) (fun j : Fin d=>h (t-(j:ℤ)))).map (algebraMap ℝ ℂ))=
            measuredCross (d:=d) (recordMeasure h) (fun x=>fourier 1 x)
              (fun s z=>Polynomial.aeval z (P s)/Polynomial.aeval z B) := by
  classical
  choose c hcabs hcgeom hcseries using (fun s=>GramCov.SourceWeak.minimum_phase_rational_real_kernel (P s) B hB)
  refine ⟨c,hcabs,hcgeom,?_,?_⟩
  · intro s
    exact GramCov.SourceWeak.rational_kernel_formal_series (P s) B (c s) (hcabs s) hB (hcseries s)
  · intro h
    exact ⟨actual_real_record_gram h d,actual_real_record_cross h c hcabs _
      (fun s z hz=>hcseries s z hz.le)⟩

theorem pair_record_measure_finite (h g : ℤ →₀ ℝ) :
    IsFiniteMeasure (recordMeasure h+recordMeasure g) := by
  letI:=record_measure_finite h
  letI:=record_measure_finite g
  infer_instance

theorem measured_gram_add_records {d : ℕ} (h g : ℤ →₀ ℝ) :
    measuredGram (d:=d) (recordMeasure h+recordMeasure g) (fun x=>fourier 1 x)=
      measuredGram (d:=d) (recordMeasure h) (fun x=>fourier 1 x)+
        measuredGram (d:=d) (recordMeasure g) (fun x=>fourier 1 x) := by
  letI:=record_measure_finite h
  letI:=record_measure_finite g
  ext i j
  simp only [measuredGram,Matrix.add_apply]
  apply integral_add_measure
  · exact (((fourier 1).continuous.pow (i:ℕ)).mul
      ((fourier 1).continuous.pow (j:ℕ)).star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (((fourier 1).continuous.pow (i:ℕ)).mul
      ((fourier 1).continuous.pow (j:ℕ)).star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem measured_cross_add_records {m d : ℕ} (h g : ℤ →₀ ℝ)
    (T : Fin m → ℂ → ℂ) (hT : ∀ s,ContinuousOn (T s) (Metric.closedBall 0 1)) :
    measuredCross (d:=d) (recordMeasure h+recordMeasure g) (fun x=>fourier 1 x) T=
      measuredCross (d:=d) (recordMeasure h) (fun x=>fourier 1 x) T+
        measuredCross (d:=d) (recordMeasure g) (fun x=>fourier 1 x) T := by
  letI:=record_measure_finite h
  letI:=record_measure_finite g
  ext s j
  simp only [measuredCross,Matrix.add_apply]
  have hcont : Continuous (fun x : AddCircle (1:ℝ)=>T s (fourier 1 x)*star ((fourier 1 x)^(j:ℕ))) := by
    apply Continuous.mul _ (((fourier 1).continuous.pow (j:ℕ)).star)
    apply (hT s).comp_continuous (fourier 1).continuous
    intro x
    simp only [Metric.mem_closedBall,dist_zero_right,fourier_apply,Circle.norm_coe,le_refl]
  exact integral_add_measure (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem actual_real_record_pair_gram (h g : ℤ →₀ ℝ) (d : ℕ) :
    (((∑ t∈recordTimes h d,Matrix.vecMulVec (fun i : Fin d=>h (t-(i:ℤ)))
      (fun i : Fin d=>h (t-(i:ℤ))))+
      (∑ t∈recordTimes g d,Matrix.vecMulVec (fun i : Fin d=>g (t-(i:ℤ)))
        (fun i : Fin d=>g (t-(i:ℤ))))).map (algebraMap ℝ ℂ))=
      measuredGram (d:=d) (recordMeasure h+recordMeasure g) (fun x=>fourier 1 x) := by
  rw [measured_gram_add_records,←actual_real_record_gram h d,←actual_real_record_gram g d]
  ext i j
  simp only [Matrix.map_apply,Matrix.add_apply,map_add]

theorem actual_real_record_pair_cross {m d : ℕ} (h g : ℤ →₀ ℝ)
    (c : Fin m → ℕ → ℝ) (hc : ∀ s,Summable (fun n=>|c s n|))
    (T : Fin m → ℂ → ℂ) (hTc : ∀ s,ContinuousOn (T s) (Metric.closedBall 0 1))
    (hT : ∀ s z,‖z‖=1 → HasSum (fun n : ℕ=>(c s n:ℂ)*z^n) (T s z)) :
    (((∑ t∈recordTimes h d,Matrix.vecMulVec
      (fun s=>realRecordResponse h (c s) t) (fun j : Fin d=>h (t-(j:ℤ))))+
      (∑ t∈recordTimes g d,Matrix.vecMulVec
        (fun s=>realRecordResponse g (c s) t) (fun j : Fin d=>g (t-(j:ℤ))))).map (algebraMap ℝ ℂ))=
      measuredCross (d:=d) (recordMeasure h+recordMeasure g) (fun x=>fourier 1 x) T := by
  rw [measured_cross_add_records h g T hTc,←actual_real_record_cross h c hc T hT,
    ←actual_real_record_cross g c hc T hT]
  ext i j
  simp only [Matrix.map_apply,Matrix.add_apply,map_add]

theorem source_rational_pair_record_representation {m d : ℕ} (P : Fin m → Polynomial ℝ)
    (B : Polynomial ℝ) (hB : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0) :
    ∃ c : Fin m → ℕ → ℝ,(∀ s,Summable (fun n=>|c s n|)) ∧
      (∀ s,∃ a C : ℝ,0<a ∧ a<1 ∧ 0<C ∧ ∀ n : ℕ,|c s n|≤C*a^n) ∧
      (∀ s,(B : PowerSeries ℝ)*PowerSeries.mk (c s)=(P s : PowerSeries ℝ)) ∧
      ∀ h g : ℤ →₀ ℝ,
        (((∑ t∈recordTimes h d,Matrix.vecMulVec (fun i : Fin d=>h (t-(i:ℤ)))
          (fun i : Fin d=>h (t-(i:ℤ))))+
          (∑ t∈recordTimes g d,Matrix.vecMulVec (fun i : Fin d=>g (t-(i:ℤ)))
            (fun i : Fin d=>g (t-(i:ℤ))))).map (algebraMap ℝ ℂ))=
            measuredGram (d:=d) (recordMeasure h+recordMeasure g) (fun x=>fourier 1 x) ∧
        (((∑ t∈recordTimes h d,Matrix.vecMulVec
          (fun s=>realRecordResponse h (c s) t) (fun j : Fin d=>h (t-(j:ℤ))))+
          (∑ t∈recordTimes g d,Matrix.vecMulVec
            (fun s=>realRecordResponse g (c s) t) (fun j : Fin d=>g (t-(j:ℤ))))).map (algebraMap ℝ ℂ))=
            measuredCross (d:=d) (recordMeasure h+recordMeasure g) (fun x=>fourier 1 x)
              (fun s z=>Polynomial.aeval z (P s)/Polynomial.aeval z B) := by
  classical
  choose c hcabs hcgeom hcseries using (fun s=>GramCov.SourceWeak.minimum_phase_rational_real_kernel (P s) B hB)
  have hTc (s : Fin m) : ContinuousOn (fun z : ℂ=>Polynomial.aeval z (P s)/Polynomial.aeval z B)
      (Metric.closedBall 0 1) := by
    apply (P s).continuous_aeval.continuousOn.div B.continuous_aeval.continuousOn
    intro z hz
    exact hB z (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)
  refine ⟨c,hcabs,hcgeom,?_,?_⟩
  · intro s
    exact GramCov.SourceWeak.rational_kernel_formal_series (P s) B (c s) (hcabs s) hB (hcseries s)
  · intro h g
    exact ⟨actual_real_record_pair_gram h g d,actual_real_record_pair_cross h g c hcabs _ hTc
      (fun s z hz=>hcseries s z hz.le)⟩

end GramCov.RecordMeasure
