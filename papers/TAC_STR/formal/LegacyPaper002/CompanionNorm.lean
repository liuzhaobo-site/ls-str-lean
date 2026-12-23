import LegacyPaper002.CompanionOrbit

set_option autoImplicit false
open Matrix Polynomial
namespace Paper002.Moment

noncomputable def companionLinear {q : ℕ} (b : Vec (q+1)) : Vec (q+1) →ₗ[ℝ] Vec (q+1) where
  toFun := inputCompanion b
  map_add' x y := by
    have he : Fin.init (x+y)=Fin.init x+Fin.init y := rfl
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [inputCompanion,Fin.cons_zero,Pi.add_apply,he,dotProduct_add]
      ring
    · rfl
  map_smul' a x := by
    have he : Fin.init (a • x)=a • Fin.init x := rfl
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [inputCompanion,Fin.cons_zero,Pi.smul_apply,he,dotProduct_smul,smul_eq_mul,RingHom.id_apply]
      ring
    · rfl

theorem companion_orbit_add {q : ℕ} (b x y : Vec (q+1)) (n : ℕ) :
    companionOrbit b (x+y) n=companionOrbit b x n+companionOrbit b y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change companionLinear b (companionOrbit b (x+y) n)=_
    rw [ih,map_add]
    rfl

theorem companion_orbit_smul {q : ℕ} (b x : Vec (q+1)) (a : ℝ) (n : ℕ) :
    companionOrbit b (a • x) n=a • companionOrbit b x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change companionLinear b (companionOrbit b (a • x) n)=_
    rw [ih,map_smul]
    rfl

theorem companion_orbit_next {q : ℕ} (b x : Vec (q+1)) (n : ℕ) :
    companionOrbit b (inputCompanion b x) n=companionOrbit b x (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change inputCompanion b (companionOrbit b (inputCompanion b x) n)=_
    rw [ih]
    rfl

noncomputable def coordinateAbs {q : ℕ} (x : Vec q) : ℝ := ∑ i, |x i|

theorem coordinate_abs_add {q : ℕ} (x y : Vec q) : coordinateAbs (x+y) ≤ coordinateAbs x+coordinateAbs y := by
  unfold coordinateAbs
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => abs_add_le _ _)

theorem coordinate_abs_smul {q : ℕ} (a : ℝ) (x : Vec q) : coordinateAbs (a • x)=|a| *coordinateAbs x := by
  simp only [coordinateAbs,Pi.smul_apply,smul_eq_mul,abs_mul,Finset.mul_sum]

theorem euclidean_norm_le_coordinate_abs {q : ℕ} (x : Vec q) : ‖WithLp.toLp 2 x‖ ≤ coordinateAbs x := by
  have he : WithLp.toLp 2 x=∑ i : Fin q, WithLp.toLp 2 (Pi.single i (x i)) := by
    change (WithLp.linearEquiv 2 ℝ (Vec q)).symm x=
      ∑ i : Fin q, (WithLp.linearEquiv 2 ℝ (Vec q)).symm (Pi.single i (x i))
    rw [←map_sum]
    congr 1
    ext i
    simp
  rw [he]
  exact (norm_sum_le _ _).trans_eq (by simp only [PiLp.norm_toLp_single,Real.norm_eq_abs,coordinateAbs])

theorem companion_orbit_summable {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (x : Vec (q+1)) : Summable (fun n => coordinateAbs (companionOrbit b x n)) := by
  exact summable_sum (fun i _ => companion_orbit_coordinate_summable b hB x i)

noncomputable def companionNorm {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0) :
    Seminorm ℝ (Vec (q+1)) := Seminorm.of (fun x => ∑' n, coordinateAbs (companionOrbit b x n))
  (by
    intro x y
    rw [←(companion_orbit_summable b hB x).tsum_add (companion_orbit_summable b hB y)]
    apply (companion_orbit_summable b hB (x+y)).tsum_le_tsum
      (fun n => by rw [companion_orbit_add];exact coordinate_abs_add _ _)
      ((companion_orbit_summable b hB x).add (companion_orbit_summable b hB y)))
  (by
    intro a x
    simp only [companion_orbit_smul,coordinate_abs_smul,Real.norm_eq_abs,tsum_mul_left])

theorem companion_norm_lower {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (x : Vec (q+1)) : coordinateAbs x ≤ companionNorm b hB x := by
  exact (companion_orbit_summable b hB x).le_tsum 0 (fun n _ => Finset.sum_nonneg (fun i _ => abs_nonneg _))

theorem companion_norm_shift {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (x : Vec (q+1)) : companionNorm b hB (inputCompanion b x)=companionNorm b hB x-coordinateAbs x := by
  change (∑' n, coordinateAbs (companionOrbit b (inputCompanion b x) n))=
    (∑' n, coordinateAbs (companionOrbit b x n))-coordinateAbs x
  simp only [companion_orbit_next]
  rw [(companion_orbit_summable b hB x).tsum_eq_zero_add]
  simp only [companionOrbit,add_sub_cancel_left]


theorem companion_norm_eq_zero_iff {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (x : Vec (q+1)) : companionNorm b hB x=0 ↔ x=0 := by
  constructor
  · intro hx
    have hn : ‖WithLp.toLp 2 x‖=0 := le_antisymm
      (((euclidean_norm_le_coordinate_abs x).trans (companion_norm_lower b hB x)).trans_eq hx) (norm_nonneg _)
    exact (WithLp.toLp_injective 2) (by simpa only [WithLp.toLp_zero] using norm_eq_zero.mp hn)
  · rintro rfl
    exact map_zero _

end Paper002.Moment
