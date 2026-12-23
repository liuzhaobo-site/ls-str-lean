import LegacyPaper002.FirErrorEnergy
import LegacyPaper002.ConditionalNoiseTail

set_option autoImplicit false
open Matrix MeasureTheory ProbabilityTheory Set Filter
namespace Paper002.Moment

noncomputable def firstFailure (P : ℕ → Prop) : WithTop ℕ := by
  classical
  exact if h : ∃ n, P n then (Nat.find h:WithTop ℕ) else ⊤

theorem first_failure_le_iff (P : ℕ → Prop) (n : ℕ) :
    firstFailure P ≤ (n:WithTop ℕ) ↔ ∃ j ≤ n, P j := by
  classical
  by_cases h : ∃ j, P j
  · simp only [firstFailure,dif_pos h,WithTop.coe_le_coe]
    constructor
    · intro hn
      exact ⟨Nat.find h,by exact_mod_cast hn,Nat.find_spec h⟩
    · rintro ⟨j,hjn,hj⟩
      exact_mod_cast (Nat.find_le (h:=h) hj).trans hjn
  · simp [firstFailure,h]
    rintro j _ hj
    exact h ⟨j,hj⟩

theorem first_failure_finite (P : ℕ → Prop) : firstFailure P < ⊤ ↔ ∃ j, P j := by
  classical
  by_cases h : ∃ j, P j <;> simp [firstFailure,h]

theorem first_failure_before (P : ℕ → Prop) (n : ℕ) (hn : (n:WithTop ℕ) < firstFailure P) : ¬P n := by
  intro hp
  exact not_le_of_gt hn ((first_failure_le_iff P n).mpr ⟨n,le_rfl,hp⟩)

noncomputable def noiseTime (lev w : ℕ → ℝ) (a : ℝ) : WithTop ℕ :=
  firstFailure (fun n => 0 < n ∧ noiseBad (lev (n-1)) a (w (n-1)))

theorem noise_time_finite (lev w : ℕ → ℝ) (a : ℝ) :
    noiseTime lev w a < ⊤ ↔ ∃ j, noiseBad (lev j) a (w j) := by
  rw [noiseTime,first_failure_finite]
  constructor
  · rintro ⟨n,hn,hb⟩
    exact ⟨n-1,hb⟩
  · rintro ⟨j,hj⟩
    exact ⟨j+1,by omega,by simpa only [Nat.add_sub_cancel] using hj⟩

theorem noise_time_before (lev w : ℕ → ℝ) (a : ℝ) (j : ℕ)
    (hj : (j+1:ℕ) < noiseTime lev w a) (hlev : 0 < lev j) : |w j| ≤ (lev j)^(-a) := by
  have hn := first_failure_before (fun n => 0 < n ∧ noiseBad (lev (n-1)) a (w (n-1))) (j+1) hj
  by_contra hb
  apply hn
  exact ⟨by omega,by simpa only [Nat.add_sub_cancel] using And.intro hlev (lt_of_not_ge hb)⟩

theorem noise_time_measurable_prefix {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (lev w : ℕ → Ω → ℝ) (a : ℝ)
    (hl : ∀ j, Measurable[F 0] (lev j)) (hw : ∀ j, Measurable[F (j+1)] (w j)) (n : ℕ) :
    MeasurableSet[F n] {ω | noiseTime (fun j => lev j ω) (fun j => w j ω) a ≤ (n:WithTop ℕ)} := by
  have heq : {ω | noiseTime (fun j => lev j ω) (fun j => w j ω) a ≤ (n:WithTop ℕ)}=
      ⋃ j : ℕ, ⋃ (_h : j+1 ≤ n), {ω | noiseBad (lev j ω) a (w j ω)} := by
    ext ω
    rw [Set.mem_setOf_eq,noiseTime,first_failure_le_iff]
    simp only [Set.mem_iUnion,Set.mem_setOf_eq]
    constructor
    · rintro ⟨k,hkn,hk,hbad⟩
      exact ⟨k-1,by omega,hbad⟩
    · rintro ⟨j,hjn,hj⟩
      exact ⟨j+1,hjn,by omega,by simpa only [Nat.add_sub_cancel] using hj⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro j
  apply MeasurableSet.iUnion
  intro hj
  have hlm := (hl j).mono (F.mono (Nat.zero_le n)) le_rfl
  have hwm := (hw j).mono (F.mono hj) le_rfl
  exact (measurableSet_lt measurable_const hlm).inter (measurableSet_lt (hlm.pow_const (-a)) (continuous_abs.measurable.comp hwm))

end Paper002.Moment
