import LegacyPaper002.FirUpdate
import Mathlib.Analysis.Seminorm

set_option autoImplicit false
open Matrix Polynomial
namespace Paper002.Moment

noncomputable def companionOrbit {q : ℕ} (b : Vec (q+1)) (x : Vec (q+1)) : ℕ → Vec (q+1)
  | 0 => x
  | n+1 => inputCompanion b (companionOrbit b x n)

noncomputable def orbitInput {q : ℕ} (b : Vec (q+1)) (x : Vec (q+1)) (k : ℤ) : ℝ :=
  if 0 ≤ k then companionOrbit b x (k.toNat+1) 0
    else if h : (-k-1).toNat < q+1 then x ⟨(-k-1).toNat,h⟩ else 0

theorem companion_orbit_history {q : ℕ} (b : Vec (q+1)) (x : Vec (q+1))
    (n : ℕ) (i : Fin (q+1)) :
    companionOrbit b x n i=orbitInput b x ((n:ℤ)-1-(i:ℕ)) := by
  induction n generalizing i with
  | zero =>
    have hn : ¬0 ≤ (0:ℤ)-1-(i:ℕ) := by omega
    have he : (-((0:ℤ)-1-(i:ℕ))-1).toNat=i.val := by omega
    change x i=orbitInput b x ((0:ℤ)-1-(i:ℕ))
    rw [orbitInput,if_neg hn]
    simp only [he,dif_pos i.isLt]
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have he : ((n+1:ℕ):ℤ)-1-((0:Fin (q+1)):ℕ)=n := by simp
      rw [he]
      simp only [orbitInput,Nat.cast_nonneg,ite_true,Int.toNat_natCast]
    · change companionOrbit b x n j.castSucc=_
      rw [ih]
      congr 1
      simp only [Fin.coe_castSucc,Fin.val_succ]
      omega

theorem companion_orbit_plant {q : ℕ} (b : Vec (q+1)) (hb : b 0 ≠ 0)
    (x : Vec (q+1)) (n : ℕ) :
    (∑ i : Fin (q+1), b i*orbitInput b x ((n:ℤ)-(i:ℕ)))=0 := by
  have hh : b 0*companionOrbit b x (n+1) 0+
      Fin.tail b ⬝ᵥFin.init (companionOrbit b x n)=0 := by
    change b 0*(-(b 0)⁻¹*(Fin.tail b ⬝ᵥFin.init (companionOrbit b x n)))+_=0
    field_simp
    ring
  rw [Fin.sum_univ_succ]
  have hzero : orbitInput b x ((n:ℤ)-((0:Fin (q+1)):ℕ))=companionOrbit b x (n+1) 0 := by
    simp only [Fin.val_zero,Nat.cast_zero,sub_zero,orbitInput,Nat.cast_nonneg,ite_true,Int.toNat_natCast]
  rw [hzero]
  convert hh using 2
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Fin.tail,Fin.init]
  rw [companion_orbit_history]
  congr 2
  simp only [Fin.val_succ,Fin.coe_castSucc]
  omega

theorem input_polynomial_of_coefficients {q : ℕ} (b : Vec q) :
    inputPolynomial q (Polynomial.ofFn q b).coeff=Polynomial.ofFn q b := by
  unfold inputPolynomial
  rw [←Fin.sum_univ_eq_sum_range]
  simp only [Polynomial.ofFn_coeff_eq_val_of_lt _ (Fin.isLt _),Polynomial.C_mul_X_pow_eq_monomial]
  exact (Polynomial.ofFn_eq_sum_monomial b).symm

theorem companion_input_summable {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (x : Vec (q+1)) : Summable (fun n : ℕ => |orbitInput b x n|) := by
  have hb : b 0 ≠ 0 := by
    have hz := hB 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero] using hz
  have hp (n : ℕ) : (0:ℝ)+(∑ i ∈ Finset.range 0, (0:ℝ)*0)=
      (∑ j ∈ Finset.range (q+1), (Polynomial.ofFn (q+1) b).coeff j*orbitInput b x ((n:ℤ)-j))+0 := by
    simp only [Finset.range_zero,Finset.sum_empty,add_zero]
    symm
    rw [←Fin.sum_univ_eq_sum_range]
    simpa only [Polynomial.ofFn_coeff_eq_val_of_lt _ (Fin.isLt _)] using companion_orbit_plant b hb x n
  have hh := arx_finite_history_decomposition 0 (q+1) (fun _ => 0)
    (Polynomial.ofFn (q+1) b).coeff (fun _ => 0) (orbitInput b x) (fun _ => 0) hp
    (by simpa only [input_polynomial_of_coefficients] using hB)
  have hmk : PowerSeries.mk (fun _ : ℕ => (0:ℝ))=0 := by
    ext j
    simp only [PowerSeries.coeff_mk,map_zero]
  have he : ∀ n : ℕ, orbitInput b x n=
      causalConvolution (fun k => PowerSeries.coeff k (inputPolynomial (q+1) (Polynomial.ofFn (q+1) b).coeff : PowerSeries ℝ)⁻¹)
        (initialCorrection 0 (q+1) (fun _ => 0) (Polynomial.ofFn (q+1) b).coeff (fun _ => 0) (orbitInput b x)) n := by
    intro n
    simpa only [positiveExtension,ite_self,Finset.range_zero,Finset.sum_empty,add_zero,sub_zero,
      hmk,mul_zero,map_zero,zero_add] using hh.1 n
  simpa only [←he] using hh.2.1

theorem companion_orbit_coordinate_summable {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (x : Vec (q+1)) (i : Fin (q+1)) : Summable (fun n => |companionOrbit b x n i|) := by
  apply (summable_nat_add_iff (i.val+1)).mp
  convert companion_input_summable b hB x using 1
  ext n
  rw [companion_orbit_history]
  congr 2
  omega

end Paper002.Moment
