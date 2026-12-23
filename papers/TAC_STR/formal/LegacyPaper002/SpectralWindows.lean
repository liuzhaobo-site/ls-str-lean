import LegacyPaper002.InitialDirections

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology MatrixOrder
namespace Paper002.Moment

noncomputable def quadraticLower {d : ℕ} (L : ℝ) (A : Mat d) : Prop :=
  ∀ x : Vec d, L*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A*ᵥx)

theorem quadratic_lower_closed (d : ℕ) :
    IsClosed {s : ℝ × Mat d | quadraticLower s.1 s.2} := by
  simp only [quadraticLower,setOf_forall]
  apply isClosed_iInter
  intro x
  exact isClosed_le (continuous_fst.mul continuous_const)
    (continuous_const.dotProduct (continuous_snd.matrix_mulVec continuous_const))

theorem quadratic_lower_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (L : Ω → ℝ) (A : Ω → Mat d) (hL : Measurable L) (hA : Measurable A) :
    MeasurableSet {ω | quadraticLower (L ω) (A ω)} :=
  (quadratic_lower_closed d).measurableSet.preimage (hL.prodMk hA)

theorem quadratic_lower_monotone {d : ℕ} (A B : Mat d) (L : ℝ)
    (hA : quadraticLower L A) (hle : ∀ x : Vec d, x ⬝ᵥ(A*ᵥx) ≤ x ⬝ᵥ(B*ᵥx)) :
    quadraticLower L B := fun x => (hA x).trans (hle x)

theorem not_lower_unit_direction {d : ℕ} (A : Mat d) (L : ℝ) (h : ¬quadraticLower L A) :
    ∃ x : Vec d, x ⬝ᵥ x = 1 ∧ x ⬝ᵥ(A*ᵥx) < L := by
  classical
  simp only [quadraticLower,not_forall,not_le] at h
  obtain ⟨x,hx⟩ := h
  have hx0 : x ≠ 0 := by intro hz; simp only [hz,mulVec_zero,zero_dotProduct,mul_zero,lt_self_iff_false] at hx
  have hq0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
  have hq : 0 < x ⬝ᵥ x := lt_of_le_of_ne hq0 (Ne.symm (fun hz => hx0 (dotProduct_self_eq_zero.mp hz)))
  let r := Real.sqrt (x ⬝ᵥ x)
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have hrsq : r^2 = x ⬝ᵥ x := Real.sq_sqrt hq0
  refine ⟨r⁻¹ • x,?_,?_⟩
  · simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul]
    rw [← hrsq]
    field_simp
  · simp only [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    have he : r⁻¹*(r⁻¹*(x ⬝ᵥ(A*ᵥx))) = (x ⬝ᵥ(A*ᵥx))/(r^2) := by ring
    rw [he]
    apply (div_lt_iff₀ (pow_pos hr 2)).mpr
    rw [hrsq]
    exact hx

theorem spectral_interval_convex {d : ℕ} (A : ℕ → Mat d) (L : ℝ)
    (hmono : ∀ n m, n ≤ m → ∀ x : Vec d, x ⬝ᵥ(A n*ᵥx) ≤ x ⬝ᵥ(A m*ᵥx))
    (r t s : ℕ) (hrt : r ≤ t) (hts : t ≤ s)
    (hr : quadraticLower L (A r)) (hs : ¬quadraticLower (2*L) (A s)) :
    quadraticLower L (A t) ∧ ¬quadraticLower (2*L) (A t) := by
  refine ⟨quadratic_lower_monotone _ _ _ hr (hmono r t hrt),?_⟩
  intro ht
  exact hs (quadratic_lower_monotone _ _ _ ht (hmono t s hts))

noncomputable def finiteLast {Ω : Type*} (P : ℕ → Ω → Prop) (T : Ω → ℕ) (ω : Ω) : ℕ := by
  classical
  exact Nat.findGreatest (fun t => P t ω) (T ω)

theorem finite_last_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : ℕ → Ω → Prop) (hP : ∀ t, MeasurableSet {ω | P t ω}) (T : Ω → ℕ) (hT : Measurable T) :
    Measurable (finiteLast P T) := by
  classical
  unfold finiteLast
  exact measurable_natural_selection (fun n ω => Nat.findGreatest (fun t => P t ω) n)
    (fun n => measurable_findGreatest (fun k hk => hP k)) T hT

theorem finite_last_spec {Ω : Type*} (P : ℕ → Ω → Prop) (T : Ω → ℕ)
    (ω : Ω) (t : ℕ) (htT : t ≤ T ω) (ht : P t ω) :
    P (finiteLast P T ω) ω ∧ t ≤ finiteLast P T ω ∧ finiteLast P T ω ≤ T ω := by
  classical
  unfold finiteLast
  exact ⟨Nat.findGreatest_spec (P := fun t => P t ω) htT ht,Nat.le_findGreatest (P := fun t => P t ω) htT ht,Nat.findGreatest_le (P := fun t => P t ω) _⟩

noncomputable def finiteFirst {Ω : Type*} (P : ℕ → Ω → Prop) (T : Ω → ℕ) (ω : Ω) : ℕ :=
  T ω-finiteLast (fun n ω => P (T ω-n) ω) T ω

theorem finite_first_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : ℕ → Ω → Prop) (hP : ∀ t, MeasurableSet {ω | P t ω}) (T : Ω → ℕ) (hT : Measurable T) :
    Measurable (finiteFirst P T) := by
  have hrev (n : ℕ) : MeasurableSet {ω | P (T ω-n) ω} := by
    have h : Measurable (fun ω => T ω-n) := hT.sub measurable_const
    have he : {ω | P (T ω-n) ω} = ⋃ t : ℕ, {ω | T ω-n=t} ∩ {ω | P t ω} := by
      ext ω
      simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]
      constructor
      · intro hp;exact ⟨T ω-n,rfl,hp⟩
      · rintro ⟨t,ht,hp⟩;simpa only [ht] using hp
    rw [he]
    exact MeasurableSet.iUnion (fun t => (h (measurableSet_singleton t)).inter (hP t))
  exact hT.sub (finite_last_measurable _ hrev T hT)

theorem finite_first_spec {Ω : Type*} (P : ℕ → Ω → Prop) (T : Ω → ℕ)
    (ω : Ω) (t : ℕ) (htT : t ≤ T ω) (ht : P t ω) :
    P (finiteFirst P T ω) ω ∧ finiteFirst P T ω ≤ t := by
  have he : T ω-(T ω-t)=t := Nat.sub_sub_self htT
  have h := finite_last_spec (fun n ω => P (T ω-n) ω) T ω (T ω-t) (Nat.sub_le _ _)
    (by simpa only [he] using ht)
  refine ⟨h.1,?_⟩
  dsimp only [finiteFirst]
  omega

theorem spectral_bin_cover {d : ℕ} (j : Fin d) (A : Mat d) (L : ℝ) (hL : 0 < L)
    (hlower : quadraticLower L A) :
    ∃ k : ℕ, quadraticLower ((2 : ℝ)^k*L) A ∧ ¬quadraticLower ((2 : ℝ)^(k+1)*L) A := by
  classical
  obtain ⟨n,hn⟩ := add_one_pow_unbounded_of_pos (A j j/L) (by norm_num : (0 : ℝ) < 1)
  have hbig : A j j < (2 : ℝ)^n*L := (div_lt_iff₀ hL).mp (by simpa only [one_add_one_eq_two] using hn)
  have hnot : ¬quadraticLower ((2 : ℝ)^n*L) A := by
    intro h
    have he := h (Pi.single j 1)
    have ht : (2 : ℝ)^n*L ≤ A j j := by simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using he
    exact (not_le_of_gt hbig) ht
  have hex : ∃ n : ℕ, ¬quadraticLower ((2 : ℝ)^n*L) A := ⟨n,hnot⟩
  let n₀ := Nat.find hex
  have hn0 : n₀ ≠ 0 := by
    intro hz
    have h := Nat.find_spec hex
    rw [show Nat.find hex=0 from hz] at h
    exact h (by simpa only [pow_zero,one_mul] using hlower)
  refine ⟨n₀-1,?_,?_⟩
  · exact not_not.mp (Nat.find_min hex (by dsimp only [n₀]; omega))
  · have he : n₀-1+1=n₀ := by omega
    rw [he]
    exact Nat.find_spec hex

theorem measurable_frame_on_event {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (j : Fin d) (A : Ω → Mat d) (L : ℝ) (hL : 0 < L) (hA : Measurable A)
    (S : Set Ω) (hS : MeasurableSet S) (hbad : ∀ ω ∈ S, ¬quadraticLower (2*L) (A ω)) :
    ∃ Q : Ω → Mat d, Measurable Q ∧ (∀ ω, (Q ω)ᵀ*Q ω=1) ∧
      ∀ ω ∈ S, ((Q ω)ᵀ*A ω*Q ω) j j < 2*L := by
  classical
  let B := fun ω => if ω ∈ S then A ω else 0
  have hB : Measurable B := hA.ite hS measurable_const
  have hnot (ω : Ω) : ¬quadraticLower (2*L) (B ω) := by
    by_cases hω : ω ∈ S
    · simpa only [B,if_pos hω] using hbad ω hω
    · intro h
      have he := h (Pi.single j 1)
      simp only [B,if_neg hω,zero_mulVec,dotProduct_zero] at he
      have hf : 2*L ≤ 0 := by simpa [dotProduct,Pi.single_apply] using he
      linarith
  obtain ⟨Q,hQ,hall⟩ := measurable_low_frame j B (fun _ => 2*L) hB measurable_const
    (fun ω => not_lower_unit_direction _ _ (hnot ω))
  refine ⟨Q,hQ,fun ω => (hall ω).1,?_⟩
  intro ω hω
  simpa only [B,if_pos hω] using (hall ω).2

namespace InverseMomentModel
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {F : Filtration ℕ mΩ} {d : ℕ} {K c p C₂ Cₛ : ℝ}

noncomputable def referenceInformation (M : InverseMomentModel μ F d K c p C₂ Cₛ) (n : ℕ) (ω : Ω) : Mat d :=
  informationPrefix (M.prior ω) (fun j => M.known j ω) n

theorem reference_information_measurable (M : InverseMomentModel μ F d K c p C₂ Cₛ) (n : ℕ) :
    Measurable[F 0] (M.referenceInformation n) :=
  information_prefix_measurable (mΩ := F 0) M.prior M.known M.prior_measurable M.known_measurable n

theorem reference_information_positive (M : InverseMomentModel μ F d K c p C₂ Cₛ) (n : ℕ) (ω : Ω) :
    (M.referenceInformation n ω).PosDef := information_prefix_positive _ (M.prior_positive ω) _
      (fun j => M.known_positive j ω) n

theorem reference_information_monotone (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (r n : ℕ) (hrn : r ≤ n) (ω : Ω) (x : Vec d) :
    x ⬝ᵥ(M.referenceInformation r ω*ᵥx) ≤ x ⬝ᵥ(M.referenceInformation n ω*ᵥx) := by
  have he : n=r+(n-r) := (Nat.add_sub_of_le hrn).symm
  conv_rhs => rw [he]
  simp only [referenceInformation]
  rw [information_prefix_restart]
  simp only [information_prefix_quadratic]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => by
    simpa only [star_trivial] using (M.known_positive (r+j) ω).2 x))

noncomputable def spectralWindow (M : InverseMomentModel μ F d K c p C₂ Cₛ) (L : ℝ) (k t : ℕ) (ω : Ω) : Prop :=
  quadraticLower ((2 : ℝ)^k*L) (M.referenceInformation t ω) ∧
    ¬quadraticLower ((2 : ℝ)^(k+1)*L) (M.referenceInformation t ω)

theorem spectral_window_measurable (M : InverseMomentModel μ F d K c p C₂ Cₛ) (L : ℝ) (k t : ℕ) :
    MeasurableSet[F 0] {ω | M.spectralWindow L k t ω} :=
  (quadratic_lower_measurable (mΩ := F 0) _ _ measurable_const (M.reference_information_measurable t)).inter
    (quadratic_lower_measurable (mΩ := F 0) _ _ measurable_const (M.reference_information_measurable t)).compl

theorem spectral_window_first_last (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (L : ℝ) (k : ℕ) (T : Ω → ℕ) (hT : Measurable[F 0] T) :
    Measurable[F 0] (finiteFirst (M.spectralWindow L k) T) ∧
      Measurable[F 0] (finiteLast (M.spectralWindow L k) T) :=
  ⟨finite_first_measurable (mΩ := F 0) _ (M.spectral_window_measurable L k) T hT,
    finite_last_measurable (mΩ := F 0) _ (M.spectral_window_measurable L k) T hT⟩

theorem spectral_window_event_measurable (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (L : ℝ) (k : ℕ) (T : Ω → ℕ) (hT : Measurable[F 0] T) :
    MeasurableSet[F 0] {ω | ∃ t : ℕ, t ≤ T ω ∧ M.spectralWindow L k t ω} := by
  have he : {ω | ∃ t : ℕ, t ≤ T ω ∧ M.spectralWindow L k t ω} =
      ⋃ t : ℕ, {ω | t ≤ T ω} ∩ {ω | M.spectralWindow L k t ω} := by ext ω;simp
  rw [he]
  exact MeasurableSet.iUnion (fun t => (measurableSet_le measurable_const hT).inter (M.spectral_window_measurable L k t))

theorem spectral_window_frame (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (j : Fin d) (L : ℝ) (hL : 0 < L) (k : ℕ) (T : Ω → ℕ) (hT : Measurable[F 0] T) :
    ∃ Q : Ω → Mat d, Measurable[F 0] Q ∧ (∀ ω, (Q ω)ᵀ*Q ω=1) ∧
      ∀ ω, (∃ s : ℕ, s ≤ T ω ∧ M.spectralWindow L k s ω) →
        ∀ t : ℕ, t ≤ finiteLast (M.spectralWindow L k) T ω →
          ((Q ω)ᵀ*M.referenceInformation t ω*Q ω) j j < 2*((2 : ℝ)^k*L) := by
  let R := finiteLast (M.spectralWindow L k) T
  let S := {ω | ∃ s : ℕ, s ≤ T ω ∧ M.spectralWindow L k s ω}
  have hS : MeasurableSet[F 0] S := M.spectral_window_event_measurable L k T hT
  have hR : Measurable[F 0] R := (M.spectral_window_first_last L k T hT).2
  have hA : Measurable[F 0] (fun ω => M.referenceInformation (R ω) ω) :=
    measurable_natural_selection (mΩ := F 0) M.referenceInformation M.reference_information_measurable R hR
  have hbad (ω : Ω) (hω : ω ∈ S) : ¬quadraticLower (2*((2 : ℝ)^k*L)) (M.referenceInformation (R ω) ω) := by
    obtain ⟨s,hs,hsp⟩ := hω
    have hr := (finite_last_spec (M.spectralWindow L k) T ω s hs hsp).1
    have he : (2 : ℝ)^(k+1)*L = 2*((2 : ℝ)^k*L) := by rw [pow_succ];ring
    simpa only [spectralWindow,he] using hr.2
  obtain ⟨Q,hQ,horth,hend⟩ := measurable_frame_on_event (mΩ := F 0) j _ ((2 : ℝ)^k*L)
    (mul_pos (pow_pos (by norm_num) k) hL) hA S hS hbad
  refine ⟨Q,hQ,horth,?_⟩
  intro ω hω t ht
  have hmono := M.reference_information_monotone t (R ω) ht ω (Q ω*ᵥPi.single j 1)
  have hpair (n : ℕ) : ((Q ω)ᵀ*M.referenceInformation n ω*Q ω) j j =
      (Q ω*ᵥPi.single j 1) ⬝ᵥ(M.referenceInformation n ω*ᵥ(Q ω*ᵥPi.single j 1)) := by
    simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using
      congruence_pairing (Q ω) (M.referenceInformation n ω) (Pi.single j 1) (Pi.single j 1)
  rw [← hpair t,← hpair (R ω)] at hmono
  exact hmono.trans_lt (hend ω hω)

end InverseMomentModel
end Paper002.Moment
