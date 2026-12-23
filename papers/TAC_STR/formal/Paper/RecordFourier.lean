import Paper.AnalyticRegression
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
namespace GramCov.RecordMeasure
open MeasureTheory Matrix AddCircle
open scoped BigOperators Topology NNReal ENNReal ComplexConjugate

local instance periodPositive : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

noncomputable def recordFourier (h : ℤ →₀ ℝ) : C(AddCircle (1:ℝ),ℂ) :=
  ∑ j∈h.support,(h j:ℂ) •(fourier j:C(AddCircle (1:ℝ),ℂ))

theorem record_fourier_apply (h : ℤ →₀ ℝ) (x : AddCircle (1:ℝ)) :
    recordFourier h x=∑ j∈h.support,(h j:ℂ)*fourier j x := by
  simp [recordFourier]

theorem record_fourier_norm_bound (h : ℤ →₀ ℝ) (x : AddCircle (1:ℝ)) :
    ‖recordFourier h x‖≤∑ j∈h.support,‖h j‖ := by
  rw [record_fourier_apply]
  calc
    _ ≤ ∑ j∈h.support,‖(h j:ℂ)*fourier j x‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [norm_mul,Complex.norm_real,fourier_apply,Circle.norm_coe,mul_one]

theorem record_fourier_orthogonality (i j : ℤ) :
    (∫ x : AddCircle (1:ℝ),fourier i x*star (fourier j x) ∂haarAddCircle)=
      if i=j then (1:ℂ) else 0 := by
  have hh:=(orthonormal_iff_ite.mp (orthonormal_fourier (T:=(1:ℝ)))) j i
  rw [ContinuousMap.inner_toLp haarAddCircle (fourier j) (fourier i)] at hh
  simpa only [eq_comm] using hh

/-- The source's actual positive Fourier record measure, with its genuine finite-record density. -/
noncomputable def recordMeasure (h : ℤ →₀ ℝ) : Measure (AddCircle (1:ℝ)) :=
  haarAddCircle.withDensity (fun x=>(‖recordFourier h x‖₊^2:ℝ≥0∞))

theorem record_measure_finite (h : ℤ →₀ ℝ) : IsFiniteMeasure (recordMeasure h) := by
  let B : ℝ≥0:=∑ j∈h.support,‖h j‖₊
  have hB (x : AddCircle (1:ℝ)) : ‖recordFourier h x‖₊≤B := by
    apply NNReal.coe_le_coe.mp
    simpa only [B,NNReal.coe_sum,coe_nnnorm] using record_fourier_norm_bound h x
  have hbound : (∫⁻ x : AddCircle (1:ℝ),(‖recordFourier h x‖₊^2:ℝ≥0∞) ∂haarAddCircle)≤
      ∫⁻ _x : AddCircle (1:ℝ),(B^2:ℝ≥0∞) ∂haarAddCircle := by
    apply lintegral_mono
    intro x
    change (↑(‖recordFourier h x‖₊^2):ℝ≥0∞) ≤ ↑(B^2)
    exact ENNReal.coe_le_coe.mpr (pow_le_pow_left₀ (by positivity) (hB x) 2)
  have hfinite : (∫⁻ _x : AddCircle (1:ℝ),(B^2:ℝ≥0∞) ∂haarAddCircle)<∞ := by simp
  exact isFiniteMeasure_withDensity (hbound.trans_lt hfinite).ne

/-- Integrating against the actual record measure is exactly the original normalized-circle density integral. -/
theorem record_measure_integral (h : ℤ →₀ ℝ) (g : AddCircle (1:ℝ) → ℂ) :
    (∫ x,g x ∂recordMeasure h)=∫ x,(‖recordFourier h x‖₊^2:ℝ≥0) •g x ∂haarAddCircle := by
  exact integral_withDensity_eq_integral_smul ((recordFourier h).continuous.nnnorm.pow 2).measurable g

theorem fourier_nat_pow (i : ℕ) (x : AddCircle (1:ℝ)) :
    fourier (i:ℤ) x=(fourier 1 x)^i := by
  induction i with
  | zero => simp only [Nat.cast_zero,fourier_zero,pow_zero]
  | succ n hn => simpa only [Nat.cast_add,Nat.cast_one,fourier_add,hn,pow_succ]

theorem fourier_pair_integrable (i j : ℤ) :
    Integrable (fun x : AddCircle (1:ℝ) => fourier i x*star (fourier j x)) haarAddCircle := by
  exact ((fourier i).continuous.mul (fourier j).continuous.star).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem record_density_complex (h : ℤ →₀ ℝ) (x : AddCircle (1:ℝ)) (g : ℂ) :
    (‖recordFourier h x‖₊^2:ℝ≥0) • g=
      g*(recordFourier h x)*star (recordFourier h x) := by
  simp only [NNReal.smul_def,NNReal.coe_pow,coe_nnnorm,Complex.real_smul]
  rw [Complex.ofReal_pow,←Complex.mul_conj']
  simp only [Complex.star_def]
  ring

theorem record_measure_integral_complex (h : ℤ →₀ ℝ) (g : AddCircle (1:ℝ) → ℂ) :
    (∫ x,g x ∂recordMeasure h)=
      ∫ x,g x*(recordFourier h x)*star (recordFourier h x) ∂haarAddCircle := by
  rw [record_measure_integral]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x=>record_density_complex h x (g x))

theorem record_density_fourier_pair (h : ℤ →₀ ℝ) (i j : ℤ) (x : AddCircle (1:ℝ)) :
    (fourier i x*star (fourier j x))*(recordFourier h x)*star (recordFourier h x)=
      ∑ l∈h.support, ∑ r∈h.support,
        ((h l:ℂ)*(h r:ℂ))*(fourier (i+l) x*star (fourier (j+r) x)) := by
  simp only [record_fourier_apply,Complex.star_def,map_sum,map_mul,Complex.conj_ofReal,
    fourier_add,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.sum_congr rfl
  intro r hr
  ring

theorem record_measure_fourier_pair (h : ℤ →₀ ℝ) (i j : ℤ) :
    (∫ x : AddCircle (1:ℝ),fourier i x*star (fourier j x) ∂recordMeasure h)=
      ∑ l∈h.support, ∑ r∈h.support,
        ((h l:ℂ)*(h r:ℂ))*(if i+l=j+r then (1:ℂ) else 0) := by
  rw [record_measure_integral_complex]
  simp_rw [record_density_fourier_pair]
  rw [integral_finset_sum h.support]
  · apply Finset.sum_congr rfl
    intro l hl
    rw [integral_finset_sum h.support]
    · apply Finset.sum_congr rfl
      intro r hr
      rw [integral_const_mul,record_fourier_orthogonality]
    · intro r hr
      exact (fourier_pair_integrable (i+l) (j+r)).const_mul _
  · intro l hl
    exact integrable_finset_sum _ (fun r hr => (fourier_pair_integrable (i+l) (j+r)).const_mul _)

theorem record_measure_autocorrelation (h : ℤ →₀ ℝ) (i j : ℤ) :
    (∫ x : AddCircle (1:ℝ),fourier i x*star (fourier j x) ∂recordMeasure h)=
      ∑ l∈h.support,(h l:ℂ)*(h (i+l-j):ℂ) := by
  rw [record_measure_fourier_pair]
  apply Finset.sum_congr rfl
  intro l hl
  by_cases hc : i+l-j∈h.support
  · rw [Finset.sum_eq_single_of_mem (i+l-j) hc]
    · have he : i+l=j+(i+l-j) := by omega
      simp only [if_pos he,mul_one]
    · intro r hr hrne
      have he : i+l≠j+r := by omega
      simp only [he,ite_false,mul_zero]
  · have hz := Finsupp.notMem_support_iff.mp hc
    rw [hz,Complex.ofReal_zero,mul_zero]
    apply Finset.sum_eq_zero
    intro r hr
    have he : i+l≠j+r := by
      intro hh
      have heq : r=i+l-j := by omega
      exact hc (heq ▸ hr)
    simp only [he,ite_false,mul_zero]

/-- Precisely the finite times at which a retained record has at least one nonzero lag. -/
noncomputable def recordTimes (h : ℤ →₀ ℝ) (d : ℕ) : Finset ℤ :=
  h.support.biUnion (fun l=>(Finset.range d).image (fun i : ℕ=>l+(i:ℤ)))

theorem record_shift_support_subset (h : ℤ →₀ ℝ) (d : ℕ) (i : Fin d) :
    h.support.image (fun l=>l+(i:ℤ)) ⊆ recordTimes h d := by
  intro t ht
  obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp ht
  exact Finset.mem_biUnion.mpr ⟨l,hl,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr i.isLt,rfl⟩⟩

theorem record_lag_gram_autocorrelation (h : ℤ →₀ ℝ) (d : ℕ) (i j : Fin d) :
    (∑ t∈recordTimes h d,(h (t-(i:ℤ)):ℂ)*(h (t-(j:ℤ)):ℂ))=
      ∑ l∈h.support,(h l:ℂ)*(h ((i:ℤ)+l-(j:ℤ)):ℂ) := by
  classical
  have hsum := Finset.sum_subset (record_shift_support_subset h d i)
    (f:=fun t=>(h (t-(i:ℤ)):ℂ)*(h (t-(j:ℤ)):ℂ))
  rw [←hsum]
  · rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro l hl
      have he : l+(i:ℤ)-(i:ℤ)=l := by omega
      have he' : l+(i:ℤ)-(j:ℤ)=(i:ℤ)+l-(j:ℤ) := by omega
      simp only [he,he']
    · intro a ha b hb hab
      exact add_right_cancel hab
  · intro t ht hnot
    have hz : h (t-(i:ℤ))=0 := by
      apply Finsupp.notMem_support_iff.mp
      intro hh
      apply hnot
      exact Finset.mem_image.mpr ⟨t-(i:ℤ),hh,by omega⟩
    simp only [hz,Complex.ofReal_zero,zero_mul]

theorem record_measure_actual_weak_gram (h : ℤ →₀ ℝ) (d : ℕ) :
    measuredGram (d:=d) (recordMeasure h) (fun x=>fourier 1 x)=
      (∑ t∈recordTimes h d,Matrix.vecMulVec
        (fun i : Fin d=>(h (t-(i:ℤ)):ℂ)) (fun i : Fin d=>(h (t-(i:ℤ)):ℂ))) := by
  ext i j
  simp only [measuredGram,Matrix.sum_apply,Matrix.vecMulVec_apply]
  simp_rw [←fourier_nat_pow]
  rw [record_measure_autocorrelation,record_lag_gram_autocorrelation]

noncomputable def causalCoefficient (c : ℕ → ℂ) (n : ℤ) : ℂ :=
  if 0≤n then c n.toNat else 0

theorem causal_coefficient_summable (c : ℕ → ℂ) (l r : ℤ) :
    Summable (fun n : ℕ=>c n*(if (n:ℤ)+l=r then (1:ℂ) else 0)) := by
  apply summable_of_ne_finset_zero (s:={(r-l).toNat})
  intro n hn
  have hn' : n≠(r-l).toNat := by simpa only [Finset.mem_singleton] using hn
  have hne : (n:ℤ)+l≠r := by
    intro hh
    apply hn'
    omega
  simp only [if_neg hne,mul_zero]

theorem causal_coefficient_tsum (c : ℕ → ℂ) (l r : ℤ) :
    (∑' n : ℕ,c n*(if (n:ℤ)+l=r then (1:ℂ) else 0))=causalCoefficient c (r-l) := by
  by_cases hh : 0≤r-l
  · rw [tsum_eq_single (r-l).toNat]
    · have he : (((r-l).toNat:ℕ):ℤ)+l=r := by omega
      simp only [if_pos he,mul_one,causalCoefficient,if_pos hh]
    · intro n hn
      have hne : (n:ℤ)+l≠r := by omega
      simp only [if_neg hne,mul_zero]
  · have hz (n : ℕ) : c n*(if (n:ℤ)+l=r then (1:ℂ) else 0)=0 := by
      have hne : (n:ℤ)+l≠r := by omega
      simp only [if_neg hne,mul_zero]
    simp only [hz,tsum_zero,causalCoefficient,if_neg hh]

theorem record_measure_series_integral (h : ℤ →₀ ℝ) (c : ℕ → ℂ)
    (hc : Summable (fun n=>‖c n‖)) (T : ℂ → ℂ)
    (hT : ∀ z : ℂ,‖z‖=1 → HasSum (fun n : ℕ=>c n*z^n) (T z)) (j : ℤ) :
    (∫ x : AddCircle (1:ℝ),T (fourier 1 x)*star (fourier j x) ∂recordMeasure h)=
      ∑' n : ℕ,c n*(∫ x : AddCircle (1:ℝ),
        fourier (n:ℤ) x*star (fourier j x) ∂recordMeasure h) := by
  letI :=record_measure_finite h
  let F : ℕ → AddCircle (1:ℝ) → ℂ := fun n x=>c n*(fourier (n:ℤ) x*star (fourier j x))
  have hFi (n : ℕ) : Integrable (F n) (recordMeasure h) := by
    exact (continuous_const.mul ((fourier (n:ℤ)).continuous.mul (fourier j).continuous.star)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hFnorm (n : ℕ) (x : AddCircle (1:ℝ)) : ‖F n x‖=‖c n‖ := by
    simp only [F,norm_mul,norm_star,fourier_apply,Circle.norm_coe,mul_one]
  have hsum : Summable (fun n=>∫ x,‖F n x‖ ∂recordMeasure h) := by
    simp_rw [hFnorm]
    simpa only [integral_const,smul_eq_mul,mul_comm] using hc.mul_right ((recordMeasure h).real Set.univ)
  have heq (x : AddCircle (1:ℝ)) : (∑' n : ℕ,F n x)=T (fourier 1 x)*star (fourier j x) := by
    have hs:=(hT (fourier 1 x) (by simp only [fourier_apply,Circle.norm_coe])).mul_right (star (fourier j x))
    rw [←hs.tsum_eq]
    apply tsum_congr
    intro n
    dsimp only [F]
    rw [fourier_nat_pow]
    ring
  have hi :=integral_tsum_of_summable_integral_norm hFi hsum
  simp_rw [heq] at hi
  rw [←hi]
  apply tsum_congr
  intro n
  exact integral_const_mul _ _

theorem record_measure_actual_cross_coefficients (h : ℤ →₀ ℝ) (c : ℕ → ℂ)
    (hc : Summable (fun n=>‖c n‖)) (T : ℂ → ℂ)
    (hT : ∀ z : ℂ,‖z‖=1 → HasSum (fun n : ℕ=>c n*z^n) (T z)) (j : ℤ) :
    (∫ x : AddCircle (1:ℝ),T (fourier 1 x)*star (fourier j x) ∂recordMeasure h)=
      ∑ l∈h.support, ∑ r∈h.support,
        ((h l:ℂ)*(h r:ℂ))*causalCoefficient c (j+r-l) := by
  rw [record_measure_series_integral h c hc T hT j]
  simp_rw [record_measure_fourier_pair,Finset.mul_sum]
  have hs (l r : ℤ) : Summable (fun n : ℕ=>c n*(((h l:ℂ)*(h r:ℂ)) *
      (if (n:ℤ)+l=j+r then (1:ℂ) else 0))) := by
    convert (causal_coefficient_summable c l (j+r)).mul_left ((h l:ℂ)*(h r:ℂ)) using 1
    funext n
    ring
  rw [Summable.tsum_finsetSum (fun l hl=>summable_sum (fun r hr=>hs l r))]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Summable.tsum_finsetSum (fun r hr=>hs l r)]
  apply Finset.sum_congr rfl
  intro r hr
  rw [show (fun n : ℕ=>c n*(((h l:ℂ)*(h r:ℂ)) *
      (if (n:ℤ)+l=j+r then (1:ℂ) else 0)))=
      (fun n : ℕ=>((h l:ℂ)*(h r:ℂ))*(c n*(if (n:ℤ)+l=j+r then (1:ℂ) else 0))) by
        funext n; ring]
  rw [tsum_mul_left,causal_coefficient_tsum]

/-- The actual causal convolution of the retained finite record, without a Fourier identity premise. -/
noncomputable def recordResponse (h : ℤ →₀ ℝ) (c : ℕ → ℂ) (t : ℤ) : ℂ :=
  ∑ l∈h.support,(h l:ℂ)*causalCoefficient c (t-l)

theorem record_lag_cross_coefficients (h : ℤ →₀ ℝ) (c : ℕ → ℂ) (d : ℕ) (j : Fin d) :
    (∑ t∈recordTimes h d,recordResponse h c t*(h (t-(j:ℤ)):ℂ))=
      ∑ l∈h.support, ∑ r∈h.support,
        ((h l:ℂ)*(h r:ℂ))*causalCoefficient c ((j:ℤ)+r-l) := by
  classical
  have hsum := Finset.sum_subset (record_shift_support_subset h d j)
    (f:=fun t=>recordResponse h c t*(h (t-(j:ℤ)):ℂ))
  rw [←hsum]
  · rw [Finset.sum_image]
    · simp only [recordResponse,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l hl
      apply Finset.sum_congr rfl
      intro r hr
      have he : r+(j:ℤ)-(j:ℤ)=r := by omega
      have he' : r+(j:ℤ)-l=(j:ℤ)+r-l := by omega
      rw [he,he']
      ring
    · intro a ha b hb hab
      exact add_right_cancel hab
  · intro t ht hnot
    have hz : h (t-(j:ℤ))=0 := by
      apply Finsupp.notMem_support_iff.mp
      intro hh
      apply hnot
      exact Finset.mem_image.mpr ⟨t-(j:ℤ),hh,by omega⟩
    simp only [hz,Complex.ofReal_zero,mul_zero]

theorem record_measure_actual_cross {m d : ℕ} (h : ℤ →₀ ℝ)
    (c : Fin m → ℕ → ℂ) (hc : ∀ s,Summable (fun n=>‖c s n‖))
    (T : Fin m → ℂ → ℂ)
    (hT : ∀ s z,‖z‖=1 → HasSum (fun n : ℕ=>c s n*z^n) (T s z)) :
    measuredCross (d:=d) (recordMeasure h) (fun x=>fourier 1 x) T=
      ∑ t∈recordTimes h d,Matrix.vecMulVec
        (fun s=>recordResponse h (c s) t) (fun j : Fin d=>(h (t-(j:ℤ)):ℂ)) := by
  ext s j
  simp only [measuredCross,Matrix.sum_apply,Matrix.vecMulVec_apply]
  simp_rw [←fourier_nat_pow]
  rw [record_measure_actual_cross_coefficients h (c s) (hc s) (T s) (hT s),
    record_lag_cross_coefficients]

/-- The source record retained on [a,b), separately zero outside that exact interval. -/
noncomputable def retainedRecord (a b : ℤ) (q : ℤ → ℝ) : ℤ →₀ ℝ :=
  Finsupp.onFinset (Finset.Ico a b) (fun n=>if n∈Finset.Ico a b then q n else 0)
    (by intro n hn; by_contra hh; exact hn (if_neg hh))

theorem retained_record_apply (a b : ℤ) (q : ℤ → ℝ) (n : ℤ) :
    retainedRecord a b q n=if a≤n ∧ n<b then q n else 0 := by
  simp only [retainedRecord,Finsupp.onFinset_apply,Finset.mem_Ico]

theorem retained_record_support (a b : ℤ) (q : ℤ → ℝ) :
    (retainedRecord a b q).support⊆Finset.Ico a b := by
  intro n hn
  have hn':=Finsupp.mem_support_iff.mp hn
  by_contra hh
  exact hn' (by simp only [retainedRecord,Finsupp.onFinset_apply,if_neg hh])

theorem retained_record_times_bounds (a b : ℤ) (q : ℤ → ℝ) (d : ℕ) (t : ℤ)
    (ht : t∈recordTimes (retainedRecord a b q) d) : a≤t ∧ t<b+(d:ℤ)-1 := by
  obtain ⟨l,hl,ht⟩:=Finset.mem_biUnion.mp ht
  obtain ⟨i,hi,heq⟩:=Finset.mem_image.mp ht
  have hl':=Finset.mem_Ico.mp (retained_record_support a b q hl)
  have hi':=Finset.mem_range.mp hi
  omega

theorem retained_record_lag_matches (a b : ℤ) (q : ℤ → ℝ) (d : ℕ)
    (t : ℤ) (htlo : a+(d:ℤ)-1≤t) (hthi : t<b) (i : Fin d) :
    retainedRecord a b q (t-(i:ℤ))=q (t-(i:ℤ)) := by
  rw [retained_record_apply,if_pos]
  have hi:=i.isLt
  omega

theorem record_lag_outside_times (h : ℤ →₀ ℝ) (d : ℕ) (t : ℤ)
    (ht : t∉recordTimes h d) (i : Fin d) : h (t-(i:ℤ))=0 := by
  apply Finsupp.notMem_support_iff.mp
  intro hh
  apply ht
  exact (record_shift_support_subset h d i) (Finset.mem_image.mpr ⟨t-(i:ℤ),hh,by omega⟩)

theorem record_gram_over_superset (h : ℤ →₀ ℝ) (d : ℕ) (I : Finset ℤ)
    (hI : recordTimes h d⊆I) :
    measuredGram (d:=d) (recordMeasure h) (fun x=>fourier 1 x)=
      (∑ t∈I,Matrix.vecMulVec (fun i : Fin d=>(h (t-(i:ℤ)):ℂ))
        (fun i : Fin d=>(h (t-(i:ℤ)):ℂ))) := by
  rw [record_measure_actual_weak_gram]
  apply Finset.sum_subset hI
  intro t ht hnot
  ext i j
  simp only [Matrix.vecMulVec_apply,Matrix.zero_apply,
    record_lag_outside_times h d t hnot i,Complex.ofReal_zero,zero_mul]

theorem record_cross_over_superset {m d : ℕ} (h : ℤ →₀ ℝ)
    (c : Fin m → ℕ → ℂ) (hc : ∀ s,Summable (fun n=>‖c s n‖))
    (T : Fin m → ℂ → ℂ)
    (hT : ∀ s z,‖z‖=1 → HasSum (fun n : ℕ=>c s n*z^n) (T s z))
    (I : Finset ℤ) (hI : recordTimes h d⊆I) :
    measuredCross (d:=d) (recordMeasure h) (fun x=>fourier 1 x) T=
      ∑ t∈I,Matrix.vecMulVec
        (fun s=>recordResponse h (c s) t) (fun j : Fin d=>(h (t-(j:ℤ)):ℂ)) := by
  rw [record_measure_actual_cross h c hc T hT]
  apply Finset.sum_subset hI
  intro t ht hnot
  ext i j
  simp only [Matrix.vecMulVec_apply,Matrix.zero_apply,
    record_lag_outside_times h d t hnot j,Complex.ofReal_zero,mul_zero]

theorem observed_record_boundary_support (k N : ℕ) (q : ℤ → ℝ) :
    recordTimes (retainedRecord (-(k:ℤ)) (N:ℤ) q) (k+1)⊆
      Finset.Ico (-(k:ℤ)) ((N:ℤ)+(k:ℤ)) := by
  intro t ht
  have hh:=retained_record_times_bounds (-(k:ℤ)) (N:ℤ) q (k+1) t ht
  exact Finset.mem_Ico.mpr (by push_cast at hh; omega)

theorem observed_record_interior_lags (k N : ℕ) (q : ℤ → ℝ) (t : ℤ)
    (ht : t∈Finset.Ico (0:ℤ) (N:ℤ)) (i : Fin (k+1)) :
    retainedRecord (-(k:ℤ)) (N:ℤ) q (t-(i:ℤ))=q (t-(i:ℤ)) := by
  apply retained_record_lag_matches
  · have :=(Finset.mem_Ico.mp ht).1
    push_cast
    omega
  · exact (Finset.mem_Ico.mp ht).2

theorem reference_record_boundary_support (k T : ℕ) (q : ℤ → ℝ) :
    recordTimes (retainedRecord 0 (T:ℤ) q) (k+1)⊆
      Finset.Ico (0:ℤ) ((T:ℤ)+(k:ℤ)) := by
  intro t ht
  have hh:=retained_record_times_bounds 0 (T:ℤ) q (k+1) t ht
  exact Finset.mem_Ico.mpr (by push_cast at hh; omega)

theorem reference_record_interior_lags (k T : ℕ) (q : ℤ → ℝ)
    (hq : ∀ t : ℤ,t<0 → q t=0) (t : ℤ)
    (ht : t∈Finset.Ico (0:ℤ) (T:ℤ)) (i : Fin (k+1)) :
    retainedRecord 0 (T:ℤ) q (t-(i:ℤ))=q (t-(i:ℤ)) := by
  rw [retained_record_apply]
  by_cases hn : 0≤t-(i:ℤ)
  · rw [if_pos]
    have hi:=i.isLt
    have hh:=Finset.mem_Ico.mp ht
    omega
  · rw [if_neg (by tauto),hq _ (by omega)]

end GramCov.RecordMeasure
