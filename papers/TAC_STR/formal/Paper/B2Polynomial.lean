import Mathlib.Data.Fin.Rev
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace GramCov
open Polynomial Filter
open scoped BigOperators Topology

noncomputable def finitePolynomial {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : ℝ[X] :=
  Polynomial.ofFn n (WithLp.ofLp v)

noncomputable def productCoefficients {m k : ℕ}
    (v : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin (m+k)) :=
  WithLp.toLp 2 (Polynomial.toFn (m+k) (finitePolynomial v * finitePolynomial h))

theorem finite_polynomial_injective {n : ℕ} :
    Function.Injective (finitePolynomial : EuclideanSpace ℝ (Fin n) → ℝ[X]) := by
  intro x y h
  apply WithLp.ofLp_injective
  exact Polynomial.injective_ofFn n h

theorem product_coefficients_eq_zero {m k : ℕ}
    (v : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin k)) :
    productCoefficients v h = 0 ↔ v = 0 ∨ h = 0 := by
  by_cases hm : m=0
  · subst m
    have hv : v = 0 := Subsingleton.elim _ _
    simp [hv, productCoefficients, finitePolynomial]
  by_cases hk : k=0
  · subst k
    have hh : h = 0 := Subsingleton.elim _ _
    simp [hh, productCoefficients, finitePolynomial]
  have hinj := Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt
    (show (finitePolynomial v * finitePolynomial h).natDegree < m+k from by
      exact (Polynomial.natDegree_mul_le).trans_lt (by
        have hv := Polynomial.ofFn_natDegree_lt (Nat.one_le_iff_ne_zero.mpr hm) (WithLp.ofLp v)
        have hh := Polynomial.ofFn_natDegree_lt (Nat.one_le_iff_ne_zero.mpr hk) (WithLp.ofLp h)
        dsimp [finitePolynomial]
        omega))
  constructor
  · intro he
    have hz : finitePolynomial v * finitePolynomial h = 0 := by
      rw [← hinj]
      have hvec : Polynomial.toFn (m+k) (finitePolynomial v * finitePolynomial h) = 0 :=
        WithLp.toLp_injective 2 he
      rw [hvec, map_zero]
    rcases mul_eq_zero.mp hz with hv | hh
    · left
      exact finite_polynomial_injective (by simpa [finitePolynomial] using hv)
    · right
      exact finite_polynomial_injective (by simpa [finitePolynomial] using hh)
  · rintro (rfl|rfl) <;> simp [productCoefficients, finitePolynomial]

theorem product_coefficients_continuous {m k : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) =>
      productCoefficients p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro r
  simp only [Polynomial.toFn, LinearMap.pi_apply, Polynomial.lcoeff_apply]
  change Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) =>
    (finitePolynomial p.1 * finitePolynomial p.2).coeff r)
  simp only [Polynomial.coeff_mul]
  apply continuous_finset_sum
  intro a ha
  apply Continuous.mul
  · by_cases hai : a.1 < m
    · simp only [finitePolynomial, Polynomial.ofFn_coeff_eq_val_of_lt _ hai]
      exact (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) ⟨a.1,hai⟩).comp continuous_fst
    · simp only [finitePolynomial, Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hai)]
      exact continuous_const
  · by_cases hai : a.2 < k
    · simp only [finitePolynomial, Polynomial.ofFn_coeff_eq_val_of_lt _ hai]
      exact (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) ⟨a.2,hai⟩).comp continuous_snd
    · simp only [finitePolynomial, Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hai)]
      exact continuous_const

theorem product_coefficients_smul {m k : ℕ}
    (v : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin k)) (r s : ℝ) :
    productCoefficients (r • v) (s • h) = (r*s) • productCoefficients v h := by
  apply WithLp.ofLp_injective
  simp only [productCoefficients, finitePolynomial, WithLp.ofLp_toLp,
    WithLp.ofLp_smul, map_smul, smul_mul_smul]

theorem finite_product_uniform_gain (m k : ℕ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧
      ∀ (v : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin k)),
      c*‖v‖*‖h‖ ≤ ‖productCoefficients v h‖ ∧
      ‖productCoefficients v h‖ ≤ C*‖v‖*‖h‖ := by
  let S := Metric.sphere (0:EuclideanSpace ℝ (Fin m)) 1 ×ˢ
    Metric.sphere (0:EuclideanSpace ℝ (Fin k)) 1
  have hS : IsCompact S := (isCompact_sphere 0 1).prod (isCompact_sphere 0 1)
  have hc : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) =>
      ‖productCoefficients p.1 p.2‖) := product_coefficients_continuous.norm
  obtain ⟨c,hc0,hcS⟩ := hS.exists_forall_le' hc.continuousOn (a:=0) (by
    intro p hp
    apply norm_pos_iff.mpr
    intro he
    have he := (product_coefficients_eq_zero p.1 p.2).mp he
    have hp1 : ‖p.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hp.1
    have hp2 : ‖p.2‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hp.2
    rcases he with he|he <;> simp [he] at *)
  obtain ⟨C,hCS⟩ := (hS.image hc).bddAbove
  let C' := max 1 C
  refine ⟨c,C',hc0,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro v h
  by_cases hv : v=0
  · simp [hv,productCoefficients,finitePolynomial]
  by_cases hh : h=0
  · simp [hh,productCoefficients,finitePolynomial]
  have hv0 : 0<‖v‖ := norm_pos_iff.mpr hv
  have hh0 : 0<‖h‖ := norm_pos_iff.mpr hh
  let p := (‖v‖⁻¹ • v, ‖h‖⁻¹ • h)
  have hp : p ∈ S := by
    constructor
    · rw [mem_sphere_zero_iff_norm]
      change ‖‖v‖⁻¹ • v‖ = 1
      simp only [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hv0.ne']
    · rw [mem_sphere_zero_iff_norm]
      change ‖‖h‖⁻¹ • h‖ = 1
      simp only [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hh0.ne']
  have hnorm : ‖productCoefficients p.1 p.2‖ =
      (‖v‖*‖h‖)⁻¹*‖productCoefficients v h‖ := by
    rw [product_coefficients_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    simp [mul_inv_rev,mul_comm]
  have hlow := hcS p hp
  have hupp : ‖productCoefficients p.1 p.2‖ ≤ C' :=
    (hCS (Set.mem_image_of_mem _ hp)).trans (le_max_right _ _)
  rw [hnorm] at hlow hupp
  have hscale : (‖v‖*‖h‖)*((‖v‖*‖h‖)⁻¹*‖productCoefficients v h‖) =
      ‖productCoefficients v h‖ := by
    rw [← mul_assoc,mul_inv_cancel₀ (mul_ne_zero hv0.ne' hh0.ne'),one_mul]
  constructor
  · have he := mul_le_mul_of_nonneg_left hlow (mul_pos hv0 hh0).le
    rw [hscale] at he
    simpa only [mul_assoc,mul_left_comm,mul_comm] using he
  · have he := mul_le_mul_of_nonneg_left hupp (mul_pos hv0 hh0).le
    rw [hscale] at he
    simpa only [mul_assoc,mul_left_comm,mul_comm] using he

theorem finite_product_uniform_squared_gain (m k : ℕ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧
      ∀ (v : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin k)),
      c*‖v‖^2*‖h‖^2 ≤ ‖productCoefficients v h‖^2 ∧
      ‖productCoefficients v h‖^2 ≤ C*‖v‖^2*‖h‖^2 := by
  obtain ⟨c,C,hc,hC,hgain⟩ := finite_product_uniform_gain m k
  refine ⟨c^2,C^2,sq_pos_of_pos hc,sq_pos_of_pos hC,?_⟩
  intro v h
  constructor
  · have hh := mul_self_le_mul_self (by positivity : 0 ≤ c*‖v‖*‖h‖) (hgain v h).1
    simpa only [← pow_two,mul_pow] using hh
  · have hh := mul_self_le_mul_self (norm_nonneg _) (hgain v h).2
    simpa only [← pow_two,mul_pow] using hh

theorem injective_coefficient_map_gain {m n : ℕ}
    (N : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hN : Function.Injective N) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ v,
      c*‖v‖ ≤ ‖N v‖ ∧ ‖N v‖ ≤ C*‖v‖ := by
  obtain ⟨K,hK,hanti⟩ := N.injective_iff_antilipschitz.mp hN
  let C : ℝ := max 1 ‖N.toContinuousLinearMap‖
  have hKr : 0<(K:ℝ) := by exact_mod_cast hK
  refine ⟨(K:ℝ)⁻¹,C,inv_pos.mpr hKr,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro v
  constructor
  · have he := hanti.le_mul_dist v 0
    simp only [dist_zero_right,map_zero] at he
    calc
      _ ≤ (K:ℝ)⁻¹*((K:ℝ)*‖N v‖) := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hKr.le)
      _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hKr.ne',one_mul]
  · exact (N.toContinuousLinearMap.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem annihilator_polynomial_residual_gain {m n k : ℕ}
    (N : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hN : Function.Injective N) (D : EuclideanSpace ℝ (Fin k)) (hD : D ≠ 0) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ β,
      c*‖β‖^2 ≤ ‖productCoefficients (N β) D‖^2 ∧
      ‖productCoefficients (N β) D‖^2 ≤ C*‖β‖^2 := by
  obtain ⟨a,A,ha,hA,hprod⟩ := finite_product_uniform_gain n k
  obtain ⟨b,B,hb,hB,hgain⟩ := injective_coefficient_map_gain N hN
  have hDp : 0<‖D‖ := norm_pos_iff.mpr hD
  refine ⟨(a*b*‖D‖)^2,(A*B*‖D‖)^2,by positivity,by positivity,?_⟩
  intro β
  have hlow : (a*b*‖D‖)*‖β‖ ≤ ‖productCoefficients (N β) D‖ := by
    calc
      _ = a*(b*‖β‖)*‖D‖ := by ring
      _ ≤ a*‖N β‖*‖D‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hgain β).1 ha.le) hDp.le
      _ ≤ _ := (hprod (N β) D).1
  have hupp : ‖productCoefficients (N β) D‖ ≤ (A*B*‖D‖)*‖β‖ := by
    calc
      _ ≤ A*‖N β‖*‖D‖ := (hprod (N β) D).2
      _ ≤ A*(B*‖β‖)*‖D‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hgain β).2 hA.le) hDp.le
      _ = _ := by ring
  constructor
  · simpa only [← pow_two,mul_pow] using
      mul_self_le_mul_self (by positivity : 0 ≤ (a*b*‖D‖)*‖β‖) hlow
  · simpa only [← pow_two,mul_pow] using mul_self_le_mul_self (norm_nonneg _) hupp

theorem annihilator_polynomial_weak_gain {m n k : ℕ}
    (N : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hN : Function.Injective N) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧
      ∀ (β : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin k)),
      c*‖β‖^2*‖h‖^2 ≤ ‖productCoefficients (N β) h‖^2 ∧
      ‖productCoefficients (N β) h‖^2 ≤ C*‖β‖^2*‖h‖^2 := by
  obtain ⟨a,A,ha,hA,hprod⟩ := finite_product_uniform_gain n k
  obtain ⟨b,B,hb,hB,hgain⟩ := injective_coefficient_map_gain N hN
  refine ⟨(a*b)^2,(A*B)^2,by positivity,by positivity,?_⟩
  intro β h
  have hlow : a*b*‖β‖*‖h‖ ≤ ‖productCoefficients (N β) h‖ := by
    calc
      _ = a*(b*‖β‖)*‖h‖ := by ring
      _ ≤ a*‖N β‖*‖h‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hgain β).1 ha.le) (norm_nonneg _)
      _ ≤ _ := (hprod (N β) h).1
  have hupp : ‖productCoefficients (N β) h‖ ≤ A*B*‖β‖*‖h‖ := by
    calc
      _ ≤ A*‖N β‖*‖h‖ := (hprod (N β) h).2
      _ ≤ A*(B*‖β‖)*‖h‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hgain β).2 hA.le) (norm_nonneg _)
      _ = _ := by ring
  constructor
  · simpa only [← pow_two,mul_pow] using
      mul_self_le_mul_self (by positivity : 0 ≤ a*b*‖β‖*‖h‖) hlow
  · simpa only [← pow_two,mul_pow] using mul_self_le_mul_self (norm_nonneg _) hupp

noncomputable def nonconstantCoefficients (n : ℕ) (P : ℝ[X]) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => P.coeff (i.val+1))

theorem nonconstant_product_coefficients {m k : ℕ}
    (v : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin k)) :
    nonconstantCoefficients (m+k) (finitePolynomial h * (X*finitePolynomial v)) =
      productCoefficients v h := by
  apply WithLp.ofLp_injective
  ext i
  change (finitePolynomial h * (X*finitePolynomial v)).coeff (i.val+1) =
    (finitePolynomial v * finitePolynomial h).coeff i.val
  rw [show finitePolynomial h * (X*finitePolynomial v) =
    X*(finitePolynomial v * finitePolynomial h) by ring,Polynomial.coeff_X_mul]

theorem annihilator_nonconstant_residual_gain {m n k : ℕ}
    (N : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hN : Function.Injective N) (D : EuclideanSpace ℝ (Fin k)) (hD : D ≠ 0) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ β,
      c*‖β‖^2 ≤ ‖nonconstantCoefficients (n+k)
        (finitePolynomial D * (X*finitePolynomial (N β)))‖^2 ∧
      ‖nonconstantCoefficients (n+k)
        (finitePolynomial D * (X*finitePolynomial (N β)))‖^2 ≤ C*‖β‖^2 := by
  simpa only [nonconstant_product_coefficients] using
    annihilator_polynomial_residual_gain N hN D hD

theorem annihilator_nonconstant_weak_gain {m n k : ℕ}
    (N : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hN : Function.Injective N) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧
      ∀ (β : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin k)),
      c*‖β‖^2*‖h‖^2 ≤ ‖nonconstantCoefficients (n+k)
        (finitePolynomial h * (X*finitePolynomial (N β)))‖^2 ∧
      ‖nonconstantCoefficients (n+k)
        (finitePolynomial h * (X*finitePolynomial (N β)))‖^2 ≤ C*‖β‖^2*‖h‖^2 := by
  simpa only [nonconstant_product_coefficients] using
    annihilator_polynomial_weak_gain (k:=k) N hN

end GramCov

namespace GramCov.SourceWeak
open Polynomial Matrix
open scoped BigOperators Topology

noncomputable def coefficientVector (n : ℕ) (P : ℝ[X]) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Polynomial.toFn n P)

theorem coefficient_norm_drop_zero_last (n : ℕ) (P : ℝ[X]) (hP : P.coeff n=0) :
    ‖coefficientVector (n+1) P‖ = ‖coefficientVector n P‖ := by
  have hsq : ‖coefficientVector (n+1) P‖^2 = ‖coefficientVector n P‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    change (∑ i : Fin (n+1), ‖P.coeff i.val‖^2) = ∑ i : Fin n, ‖P.coeff i.val‖^2
    rw [Fin.sum_univ_castSucc]
    simp [hP]
  nlinarith [norm_nonneg (coefficientVector (n+1) P),norm_nonneg (coefficientVector n P)]

noncomputable def shortProductCoefficients {m k : ℕ}
    (v : EuclideanSpace ℝ (Fin m)) (g : EuclideanSpace ℝ (Fin (k+1))) :
    EuclideanSpace ℝ (Fin (m+k)) := coefficientVector (m+k) (finitePolynomial v*finitePolynomial g)

theorem product_last_coefficient_zero {m k : ℕ}
    (v : EuclideanSpace ℝ (Fin m)) (g : EuclideanSpace ℝ (Fin (k+1))) :
    (finitePolynomial v*finitePolynomial g).coeff (m+k)=0 := by
  by_cases hm : m=0
  · subst m
    simp [finitePolynomial]
  have hv : (finitePolynomial v).natDegree<m := Polynomial.ofFn_natDegree_lt (Nat.one_le_iff_ne_zero.mpr hm) (WithLp.ofLp v)
  have hg : (finitePolynomial g).natDegree<k+1 := Polynomial.ofFn_natDegree_lt (Nat.succ_le_succ (Nat.zero_le k)) (WithLp.ofLp g)
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  exact Polynomial.natDegree_mul_le.trans_lt (by omega)

theorem short_product_norm_eq {m k : ℕ}
    (v : EuclideanSpace ℝ (Fin m)) (g : EuclideanSpace ℝ (Fin (k+1))) :
    ‖shortProductCoefficients v g‖ = ‖productCoefficients v g‖ := by
  have hh := coefficient_norm_drop_zero_last (m+k) (finitePolynomial v*finitePolynomial g)
    (product_last_coefficient_zero v g)
  simpa only [shortProductCoefficients,productCoefficients,coefficientVector,Nat.add_succ] using hh.symm

theorem nonconstant_short_product_coefficients {m k : ℕ}
    (v : EuclideanSpace ℝ (Fin m)) (g : EuclideanSpace ℝ (Fin (k+1))) :
    nonconstantCoefficients (m+k) (finitePolynomial g*(X*finitePolynomial v)) =
      shortProductCoefficients v g := by
  apply WithLp.ofLp_injective
  ext i
  change (finitePolynomial g*(X*finitePolynomial v)).coeff (i.val+1) =
    (finitePolynomial v*finitePolynomial g).coeff i.val
  rw [show finitePolynomial g*(X*finitePolynomial v)=X*(finitePolynomial v*finitePolynomial g) by ring,
    Polynomial.coeff_X_mul]

theorem short_product_uniform_squared_gain (m k : ℕ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧
      ∀ (v : EuclideanSpace ℝ (Fin m)) (g : EuclideanSpace ℝ (Fin (k+1))),
      c*‖v‖^2*‖g‖^2 ≤ ‖shortProductCoefficients v g‖^2 ∧
      ‖shortProductCoefficients v g‖^2 ≤ C*‖v‖^2*‖g‖^2 := by
  simpa only [short_product_norm_eq] using finite_product_uniform_squared_gain m (k+1)

-- Genuine frozen noise projection for the source weak increment (-Ac*G,Bc*G).
noncomputable def weakNoisePolynomial (Ac Bc Ah Bh G : ℝ[X]) : ℝ[X] :=
  -(Ac*G)*Bh+(Bc*G)*(Ah-1)

noncomputable def physicalNumerator (Ac Bc Ah Bh : ℝ[X]) : ℝ[X] :=
  Bc*(Ah-1)-Ac*Bh

theorem weak_noise_polynomial_product (Ac Bc Ah Bh G : ℝ[X]) :
    weakNoisePolynomial Ac Bc Ah Bh G=G*physicalNumerator Ac Bc Ah Bh := by
  dsimp [weakNoisePolynomial,physicalNumerator]
  ring

theorem physical_numerator_increments (D Ac Bc dA dB : ℝ[X]) :
    physicalNumerator Ac Bc (1+D*Ac+dA) (D*Bc+dB)=Bc*dA-Ac*dB := by
  dsimp [physicalNumerator]
  ring

noncomputable def weakNoiseMatrix (b k : ℕ) (Ac Bc Ah Bh : ℝ[X]) :
    Matrix (Fin (k+1)) (Fin b) ℝ := fun i j =>
      (weakNoisePolynomial Ac Bc Ah Bh (X^i.val)).coeff (j.val+1)

noncomputable def weakNoiseCovariance (b k : ℕ) (Ac Bc Ah Bh : ℝ[X]) :
    Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  weakNoiseMatrix b k Ac Bc Ah Bh*(weakNoiseMatrix b k Ac Bc Ah Bh)ᵀ

theorem finite_polynomial_sum_monomials {k : ℕ} (g : EuclideanSpace ℝ (Fin k)) :
    finitePolynomial g=∑ i, C (g i)*X^i.val := by
  rw [finitePolynomial,Polynomial.ofFn_eq_sum_monomial]
  apply Finset.sum_congr rfl
  intro i hi
  exact Polynomial.C_mul_X_pow_eq_monomial.symm

theorem weak_noise_polynomial_linear_combination {k : ℕ}
    (Ac Bc Ah Bh : ℝ[X]) (g : EuclideanSpace ℝ (Fin (k+1))) :
    weakNoisePolynomial Ac Bc Ah Bh (finitePolynomial g)=
      ∑ i, C (g i)*weakNoisePolynomial Ac Bc Ah Bh (X^i.val) := by
  simp_rw [weak_noise_polynomial_product]
  rw [finite_polynomial_sum_monomials,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem actual_weak_matrix_transpose_apply (b k : ℕ) (Ac Bc Ah Bh : ℝ[X])
    (g : EuclideanSpace ℝ (Fin (k+1))) :
    WithLp.toLp 2 ((weakNoiseMatrix b k Ac Bc Ah Bh)ᵀ *ᵥ WithLp.ofLp g)=
      nonconstantCoefficients b (weakNoisePolynomial Ac Bc Ah Bh (finitePolynomial g)) := by
  apply WithLp.ofLp_injective
  ext j
  change (∑ i, (weakNoisePolynomial Ac Bc Ah Bh (X^i.val)).coeff (j.val+1)*g i)=
    (weakNoisePolynomial Ac Bc Ah Bh (finitePolynomial g)).coeff (j.val+1)
  rw [weak_noise_polynomial_linear_combination,Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.coeff_C_mul]
  ring

theorem actual_weak_covariance_energy (b k : ℕ) (Ac Bc Ah Bh : ℝ[X])
    (g : EuclideanSpace ℝ (Fin (k+1))) :
    (WithLp.ofLp g) ⬝ᵥ (weakNoiseCovariance b k Ac Bc Ah Bh *ᵥ WithLp.ofLp g)=
      ‖nonconstantCoefficients b (weakNoisePolynomial Ac Bc Ah Bh (finitePolynomial g))‖^2 := by
  rw [← actual_weak_matrix_transpose_apply]
  rw [EuclideanSpace.norm_sq_eq]
  change (WithLp.ofLp g) ⬝ᵥ (weakNoiseCovariance b k Ac Bc Ah Bh *ᵥ WithLp.ofLp g)=
    ∑ j, ‖((weakNoiseMatrix b k Ac Bc Ah Bh)ᵀ *ᵥ WithLp.ofLp g) j‖^2
  simp only [Real.norm_eq_abs,sq_abs]
  dsimp [weakNoiseCovariance]
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]
  simp only [dotProduct,pow_two]

end GramCov.SourceWeak

namespace GramCov.SourceWeak
open Polynomial Matrix
open scoped BigOperators Topology

theorem polynomial_from_nonconstant_coefficients (m : ℕ) (P : ℝ[X])
    (hzero : P.coeff 0=0) (hdeg : P.natDegree≤m) :
    X*finitePolynomial (nonconstantCoefficients m P)=P := by
  ext j
  cases j with
  | zero => simp only [Polynomial.coeff_X_mul_zero,hzero]
  | succ j =>
    rw [Polynomial.coeff_X_mul]
    by_cases hj : j<m
    · simp only [finitePolynomial,nonconstantCoefficients,WithLp.ofLp_toLp,
        Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
    · have hj0 := Polynomial.coeff_eq_zero_of_natDegree_lt (p:=P) (show P.natDegree<j+1 by omega)
      simp only [finitePolynomial,nonconstantCoefficients,WithLp.ofLp_toLp,
        Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hj),hj0]

theorem physical_numerator_constant_zero (Ac Bc Ah Bh : ℝ[X])
    (hAc : Ac.coeff 0=0) (hAh : Ah.coeff 0=1) :
    (physicalNumerator Ac Bc Ah Bh).coeff 0=0 := by
  simp [physicalNumerator,Polynomial.mul_coeff_zero,hAc,hAh]

theorem actual_weak_energy_short_product (m k : ℕ) (Ac Bc Ah Bh : ℝ[X])
    (hzero : (physicalNumerator Ac Bc Ah Bh).coeff 0=0)
    (hdeg : (physicalNumerator Ac Bc Ah Bh).natDegree≤m)
    (g : EuclideanSpace ℝ (Fin (k+1))) :
    (WithLp.ofLp g) ⬝ᵥ (weakNoiseCovariance (m+k) k Ac Bc Ah Bh *ᵥ WithLp.ofLp g)=
      ‖shortProductCoefficients (nonconstantCoefficients m (physicalNumerator Ac Bc Ah Bh)) g‖^2 := by
  rw [actual_weak_covariance_energy,weak_noise_polynomial_product]
  have hp := polynomial_from_nonconstant_coefficients m (physicalNumerator Ac Bc Ah Bh) hzero hdeg
  conv_lhs => rw [← hp,nonconstant_short_product_coefficients]

theorem actual_weak_covariance_polynomial_gain (m k : ℕ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ (Ac Bc Ah Bh : ℝ[X]),
      (physicalNumerator Ac Bc Ah Bh).coeff 0=0 →
      (physicalNumerator Ac Bc Ah Bh).natDegree≤m →
      ∀ g : EuclideanSpace ℝ (Fin (k+1)),
      c*‖nonconstantCoefficients m (physicalNumerator Ac Bc Ah Bh)‖^2*‖g‖^2 ≤
        (WithLp.ofLp g) ⬝ᵥ (weakNoiseCovariance (m+k) k Ac Bc Ah Bh *ᵥ WithLp.ofLp g) ∧
      (WithLp.ofLp g) ⬝ᵥ (weakNoiseCovariance (m+k) k Ac Bc Ah Bh *ᵥ WithLp.ofLp g) ≤
        C*‖nonconstantCoefficients m (physicalNumerator Ac Bc Ah Bh)‖^2*‖g‖^2 := by
  obtain ⟨c,C,hc,hC,hgain⟩ := short_product_uniform_squared_gain m k
  refine ⟨c,C,hc,hC,?_⟩
  intro Ac Bc Ah Bh hzero hdeg g
  rw [actual_weak_energy_short_product m k Ac Bc Ah Bh hzero hdeg g]
  exact hgain _ _

end GramCov.SourceWeak

namespace GramCov.SourceWeak
open Polynomial Matrix
open scoped BigOperators Topology

theorem physical_numerator_independent_of_weak_error (D Ac Bc dA dB G : ℝ[X]) :
    physicalNumerator Ac Bc (1+D*Ac+dA+Ac*G) (D*Bc+dB+Bc*G)=Bc*dA-Ac*dB := by
  dsimp [physicalNumerator]
  ring

theorem actual_weak_covariance_beta_gain {a m k : ℕ}
    (N : EuclideanSpace ℝ (Fin a) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hN : Function.Injective N) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ (β : EuclideanSpace ℝ (Fin a))
      (Ac Bc Ah Bh : ℝ[X]),
      physicalNumerator Ac Bc Ah Bh=X*finitePolynomial (N β) →
      ∀ g : EuclideanSpace ℝ (Fin (k+1)),
      c*‖β‖^2*‖g‖^2 ≤
        (WithLp.ofLp g) ⬝ᵥ (weakNoiseCovariance (m+k) k Ac Bc Ah Bh *ᵥ WithLp.ofLp g) ∧
      (WithLp.ofLp g) ⬝ᵥ (weakNoiseCovariance (m+k) k Ac Bc Ah Bh *ᵥ WithLp.ofLp g) ≤
        C*‖β‖^2*‖g‖^2 := by
  obtain ⟨c,C,hc,hC,hgain⟩ := annihilator_polynomial_weak_gain (k:=k+1) N hN
  refine ⟨c,C,hc,hC,?_⟩
  intro β Ac Bc Ah Bh hnum g
  rw [actual_weak_covariance_energy,weak_noise_polynomial_product,hnum,
    nonconstant_short_product_coefficients,short_product_norm_eq]
  exact hgain β g

end GramCov.SourceWeak

namespace GramCov.SourceWeak
open Polynomial Matrix
open scoped BigOperators Topology

theorem nonconstant_polynomial_sum (p : ℕ) (P : ℝ[X])
    (hzero : P.coeff 0=0) (hdeg : P.natDegree≤p) :
    P=∑ i : Fin p, C (P.coeff (i.val+1))*X^(i.val+1) := by
  calc
    P=X*finitePolynomial (nonconstantCoefficients p P) :=
      (polynomial_from_nonconstant_coefficients p P hzero hdeg).symm
    _ = _ := by
      rw [finite_polynomial_sum_monomials,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      change X*(C (P.coeff (i.val+1))*X^i.val)=C (P.coeff (i.val+1))*X^(i.val+1)
      rw [pow_succ]
      ring

theorem polynomial_sum_all_coefficients (q : ℕ) (P : ℝ[X]) (hdeg : P.natDegree<q) :
    P=∑ i : Fin q, C (P.coeff i.val)*X^i.val := by
  have hp : finitePolynomial (coefficientVector q P)=P := by
    exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hdeg
  calc
    P=finitePolynomial (coefficientVector q P) := hp.symm
    _ = ∑ i : Fin q, C ((coefficientVector q P) i)*X^i.val := finite_polynomial_sum_monomials _
    _ = _ := rfl

-- Source raw regressors are positive output lags and input lags. The minus
-- sign lies in the parameter direction (-Ac*G,Bc*G), as in eq:nullideal.
noncomputable def rawNoisePolynomial (p q : ℕ) (Ah Bh : ℝ[X]) :
    Fin p ⊕ Fin q → ℝ[X] := Sum.elim
  (fun i => X^(i.val+1)*Bh) (fun j => X^j.val*(Ah-1))

noncomputable def rawNoiseMatrix (b p q : ℕ) (Ah Bh : ℝ[X]) :
    Matrix (Fin p ⊕ Fin q) (Fin b) ℝ := fun i j =>
  (rawNoisePolynomial p q Ah Bh i).coeff (j.val+1)

noncomputable def weakDirectionMatrix (p q k : ℕ) (Ac Bc : ℝ[X]) :
    Matrix (Fin p ⊕ Fin q) (Fin (k+1)) ℝ := fun a i => Sum.elim
  (fun j => -(Ac*X^i.val).coeff (j.val+1)) (fun j => (Bc*X^i.val).coeff j.val) a

theorem raw_weak_projection_polynomial (p q k : ℕ) (Ac Bc Ah Bh : ℝ[X])
    (i : Fin (k+1)) (hAc : Ac.coeff 0=0)
    (hdegA : (Ac*X^i.val).natDegree≤p) (hdegB : (Bc*X^i.val).natDegree<q) :
    (∑ a : Fin p ⊕ Fin q,
      C (weakDirectionMatrix p q k Ac Bc a i)*rawNoisePolynomial p q Ah Bh a)=
      weakNoisePolynomial Ac Bc Ah Bh (X^i.val) := by
  have hA := nonconstant_polynomial_sum p (Ac*X^i.val)
    (by simp [Polynomial.mul_coeff_zero,hAc]) hdegA
  have hB := polynomial_sum_all_coefficients q (Bc*X^i.val) hdegB
  rw [Fintype.sum_sum_type]
  change (∑ j : Fin p, C (-(Ac*X^i.val).coeff (j.val+1))*(X^(j.val+1)*Bh))+
      (∑ j : Fin q, C ((Bc*X^i.val).coeff j.val)*(X^j.val*(Ah-1)))=_
  calc
    _ = -(∑ j : Fin p, C ((Ac*X^i.val).coeff (j.val+1))*X^(j.val+1))*Bh+
        (∑ j : Fin q, C ((Bc*X^i.val).coeff j.val)*X^j.val)*(Ah-1) := by
      rw [neg_mul,Finset.sum_mul,Finset.sum_mul,← Finset.sum_neg_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        simp only [map_neg]
        ring
      · apply Finset.sum_congr rfl
        intro j hj
        ring
    _ = _ := by rw [← hA,← hB]; rfl

theorem raw_noise_weak_columns (b p q k : ℕ) (Ac Bc Ah Bh : ℝ[X])
    (hAc : Ac.coeff 0=0)
    (hdegA : ∀ i : Fin (k+1), (Ac*X^i.val).natDegree≤p)
    (hdegB : ∀ i : Fin (k+1), (Bc*X^i.val).natDegree<q) :
    (weakDirectionMatrix p q k Ac Bc)ᵀ*rawNoiseMatrix b p q Ah Bh=
      weakNoiseMatrix b k Ac Bc Ah Bh := by
  ext i j
  change (∑ a : Fin p ⊕ Fin q,
      weakDirectionMatrix p q k Ac Bc a i*(rawNoisePolynomial p q Ah Bh a).coeff (j.val+1))=
    (weakNoisePolynomial Ac Bc Ah Bh (X^i.val)).coeff (j.val+1)
  have h := congrArg (fun P : ℝ[X] => P.coeff (j.val+1))
    (raw_weak_projection_polynomial p q k Ac Bc Ah Bh i hAc (hdegA i) (hdegB i))
  simpa only [Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul] using h

theorem raw_weak_block_covariance (b p q k : ℕ) (Ac Bc Ah Bh : ℝ[X])
    (hAc : Ac.coeff 0=0)
    (hdegA : ∀ i : Fin (k+1), (Ac*X^i.val).natDegree≤p)
    (hdegB : ∀ i : Fin (k+1), (Bc*X^i.val).natDegree<q) :
    let Cw := (weakDirectionMatrix p q k Ac Bc)ᵀ*rawNoiseMatrix b p q Ah Bh
    Cw*Cwᵀ=weakNoiseCovariance b k Ac Bc Ah Bh := by
  dsimp only
  rw [raw_noise_weak_columns b p q k Ac Bc Ah Bh hAc hdegA hdegB]
  rfl

end GramCov.SourceWeak

namespace GramCov.SourceWeak
open Polynomial Matrix
open scoped BigOperators Topology

theorem weak_direction_degree_bounds (p q k : ℕ) (Ac Bc : ℝ[X])
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q) :
    (∀ i : Fin (k+1), (Ac*X^i.val).natDegree≤p) ∧
    (∀ i : Fin (k+1), (Bc*X^i.val).natDegree<q) := by
  constructor
  · intro i
    rcases hA with hzero|hdeg
    · simp [hzero]
    · have hp := Polynomial.natDegree_mul_le (p:=Ac) (q:=X^i.val)
      simp only [Polynomial.natDegree_X_pow] at hp
      have hi := i.isLt
      omega
  · intro i
    have hp := Polynomial.natDegree_mul_le (p:=Bc) (q:=X^i.val)
    simp only [Polynomial.natDegree_X_pow] at hp
    have hi := i.isLt
    omega

theorem raw_weak_covariance_beta_gain {a m k : ℕ}
    (N : EuclideanSpace ℝ (Fin a) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hN : Function.Injective N) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ (β : EuclideanSpace ℝ (Fin a))
      (p q : ℕ) (Ac Bc Ah Bh : ℝ[X]),
      Ac.coeff 0=0 → (Ac=0 ∨ Ac.natDegree+k≤p) → Bc.natDegree+k<q →
      physicalNumerator Ac Bc Ah Bh=X*finitePolynomial (N β) →
      ∀ g : EuclideanSpace ℝ (Fin (k+1)),
      let Cw := (weakDirectionMatrix p q k Ac Bc)ᵀ*rawNoiseMatrix (m+k) p q Ah Bh
      c*‖β‖^2*‖g‖^2 ≤ (WithLp.ofLp g) ⬝ᵥ ((Cw*Cwᵀ) *ᵥ WithLp.ofLp g) ∧
      (WithLp.ofLp g) ⬝ᵥ ((Cw*Cwᵀ) *ᵥ WithLp.ofLp g) ≤ C*‖β‖^2*‖g‖^2 := by
  obtain ⟨c,C,hc,hC,hgain⟩ := actual_weak_covariance_beta_gain (k:=k) N hN
  refine ⟨c,C,hc,hC,?_⟩
  intro β p q Ac Bc Ah Bh hAc hdegA hdegB hnum g
  dsimp only
  have hdegrees := weak_direction_degree_bounds p q k Ac Bc hdegA hdegB
  rw [raw_weak_block_covariance (m+k) p q k Ac Bc Ah Bh hAc hdegrees.1 hdegrees.2]
  exact hgain β Ac Bc Ah Bh hnum g

end GramCov.SourceWeak

namespace GramCov.SourceWeak
open Polynomial Matrix
open scoped BigOperators Topology

theorem raw_noise_constant_zero (p q : ℕ) (Ah Bh : ℝ[X]) (hAh : Ah.coeff 0=1)
    (a : Fin p ⊕ Fin q) : (rawNoisePolynomial p q Ah Bh a).coeff 0=0 := by
  cases a with
  | inl i => simp [rawNoisePolynomial,Polynomial.mul_coeff_zero,pow_succ]
  | inr j => simp [rawNoisePolynomial,Polynomial.mul_coeff_zero,hAh]

theorem raw_noise_degree_bound (p q : ℕ) (Ah Bh : ℝ[X])
    (hAh : (Ah-1).natDegree≤p) (hBh : Bh.natDegree<q)
    (a : Fin p ⊕ Fin q) : (rawNoisePolynomial p q Ah Bh a).natDegree≤p+q-1 := by
  cases a with
  | inl i =>
    change (X^(i.val+1)*Bh).natDegree≤p+q-1
    have hmul := Polynomial.natDegree_mul_le (p:=X^(i.val+1)) (q:=Bh)
    simp only [Polynomial.natDegree_X_pow] at hmul
    have hi := i.isLt
    omega
  | inr j =>
    change (X^j.val*(Ah-1)).natDegree≤p+q-1
    have hmul := Polynomial.natDegree_mul_le (p:=X^j.val) (q:=Ah-1)
    simp only [Polynomial.natDegree_X_pow] at hmul
    have hj := j.isLt
    omega

theorem raw_noise_coefficients_after_horizon (p q : ℕ) (Ah Bh : ℝ[X])
    (hAh : (Ah-1).natDegree≤p) (hBh : Bh.natDegree<q)
    (a : Fin p ⊕ Fin q) (j : ℕ) (hj : p+q-1<j) :
    (rawNoisePolynomial p q Ah Bh a).coeff j=0 := by
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    ((raw_noise_degree_bound p q Ah Bh hAh hBh a).trans_lt hj)

theorem covariance_sandwich_of_quadratic_bounds {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosSemidef)
    (c C : ℝ) (hc : 0≤c) (hC : 0≤C)
    (hbounds : ∀ g : EuclideanSpace ℝ (Fin d),
      c*‖g‖^2≤WithLp.ofLp g ⬝ᵥ (Q *ᵥ WithLp.ofLp g) ∧
      WithLp.ofLp g ⬝ᵥ (Q *ᵥ WithLp.ofLp g)≤C*‖g‖^2) :
    (Q-c•(1:Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
      (C•(1:Matrix (Fin d) (Fin d) ℝ)-Q).PosSemidef := by
  have hcI : (c•(1:Matrix (Fin d) (Fin d) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hc
  have hCI : (C•(1:Matrix (Fin d) (Fin d) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hC
  constructor
  · refine ⟨hQ.isHermitian.sub hcI.isHermitian,?_⟩
    intro x
    have h := (hbounds (WithLp.toLp 2 x)).1
    have hn : ‖WithLp.toLp 2 x‖^2=x ⬝ᵥ x := by
      rw [EuclideanSpace.norm_sq_eq]
      change (∑ i, ‖x i‖^2)=x ⬝ᵥ x
      calc
        _ = ∑ i, x i^2 := by simp only [Real.norm_eq_abs,sq_abs]
        _ = _ := by simp only [dotProduct,pow_two]
    simp only [WithLp.ofLp_toLp,hn] at h
    simp only [star_trivial,Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,
      Matrix.one_mulVec,dotProduct_smul,smul_eq_mul]
    linarith
  · refine ⟨hCI.isHermitian.sub hQ.isHermitian,?_⟩
    intro x
    have h := (hbounds (WithLp.toLp 2 x)).2
    have hn : ‖WithLp.toLp 2 x‖^2=x ⬝ᵥ x := by
      rw [EuclideanSpace.norm_sq_eq]
      change (∑ i, ‖x i‖^2)=x ⬝ᵥ x
      calc
        _ = ∑ i, x i^2 := by simp only [Real.norm_eq_abs,sq_abs]
        _ = _ := by simp only [dotProduct,pow_two]
    simp only [WithLp.ofLp_toLp,hn] at h
    simp only [star_trivial,Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,
      Matrix.one_mulVec,dotProduct_smul,smul_eq_mul]
    linarith

theorem raw_weak_covariance_loewner_gain {a m k : ℕ}
    (N : EuclideanSpace ℝ (Fin a) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hN : Function.Injective N) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ (β : EuclideanSpace ℝ (Fin a))
      (p q : ℕ) (Ac Bc Ah Bh : ℝ[X]),
      Ac.coeff 0=0 → (Ac=0 ∨ Ac.natDegree+k≤p) → Bc.natDegree+k<q →
      physicalNumerator Ac Bc Ah Bh=X*finitePolynomial (N β) →
      let Cw := (weakDirectionMatrix p q k Ac Bc)ᵀ*rawNoiseMatrix (m+k) p q Ah Bh
      let Qw := Cw*Cwᵀ
      (Qw-(c*‖β‖^2)•(1:Matrix (Fin (k+1)) (Fin (k+1)) ℝ)).PosSemidef ∧
      ((C*‖β‖^2)•(1:Matrix (Fin (k+1)) (Fin (k+1)) ℝ)-Qw).PosSemidef := by
  obtain ⟨c,C,hc,hC,hgain⟩ := raw_weak_covariance_beta_gain (k:=k) N hN
  refine ⟨c,C,hc,hC,?_⟩
  intro β p q Ac Bc Ah Bh hAc hA hB hnum
  dsimp only
  apply covariance_sandwich_of_quadratic_bounds
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose
        ((weakDirectionMatrix p q k Ac Bc)ᵀ*rawNoiseMatrix (m+k) p q Ah Bh)
  · positivity
  · positivity
  · intro g
    simpa only [mul_assoc] using hgain β p q Ac Bc Ah Bh hAc hA hB hnum g

end GramCov.SourceWeak

namespace GramCov.SourceWeak
open Polynomial Matrix
open scoped BigOperators Topology

theorem short_nonconstant_residual_gain {a m k : ℕ}
    (N : EuclideanSpace ℝ (Fin a) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hN : Function.Injective N) (D : EuclideanSpace ℝ (Fin (k+1))) (hD : D≠0) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ β,
      c*‖β‖^2≤‖nonconstantCoefficients (m+k)
        (finitePolynomial D*(X*finitePolynomial (N β)))‖^2 ∧
      ‖nonconstantCoefficients (m+k)
        (finitePolynomial D*(X*finitePolynomial (N β)))‖^2≤C*‖β‖^2 := by
  simpa only [nonconstant_short_product_coefficients,short_product_norm_eq] using
    annihilator_polynomial_residual_gain N hN D hD

-- Source W_(t,b) lists oldest-to-newest innovations, while coefficient
-- vectors list lags 1,...,b. This exact column reversal preserves the Gram.
noncomputable def chronologicalMatrix {R : Type*} {b : ℕ} (C : Matrix R (Fin b) ℝ) :
    Matrix R (Fin b) ℝ := fun i j => C i j.rev

theorem chronological_gram {R : Type*} {b : ℕ} (C : Matrix R (Fin b) ℝ) :
    chronologicalMatrix C*(chronologicalMatrix C)ᵀ=C*Cᵀ := by
  ext i j
  change (∑ a : Fin b, C i a.rev*C j a.rev)=∑ a : Fin b, C i a*C j a
  simpa only [Fin.revPerm_apply] using
    Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin b)) (fun a => C i a*C j a)

theorem chronological_multiply {R A : Type*} [Fintype A] {b : ℕ}
    (M : Matrix R A ℝ) (C : Matrix A (Fin b) ℝ) :
    M*chronologicalMatrix C=chronologicalMatrix (M*C) := by
  ext i j
  rfl

theorem chronological_projected_gram {R A : Type*} [Fintype A] {b : ℕ}
    (M : Matrix R A ℝ) (C : Matrix A (Fin b) ℝ) :
    (M*chronologicalMatrix C)*(M*chronologicalMatrix C)ᵀ=(M*C)*(M*C)ᵀ := by
  rw [chronological_multiply,chronological_gram]

-- Actual hats contain both the strong error and the canonical weak error.
-- Only the as-yet separate strong-coordinate construction is an explicit input.
theorem frozen_weak_covariance_gain {a m k : ℕ}
    (N : EuclideanSpace ℝ (Fin a) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hN : Function.Injective N) (p q : ℕ) (D Ac Bc : ℝ[X])
    (dA dB : EuclideanSpace ℝ (Fin a) → ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q)
    (hsize : m+k=p+q-1)
    (hstrong : ∀ β, Bc*dA β-Ac*dB β=X*finitePolynomial (N β)) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ (β : EuclideanSpace ℝ (Fin a))
      (α : EuclideanSpace ℝ (Fin (k+1))),
      let Ah := 1+D*Ac+dA β+Ac*finitePolynomial α
      let Bh := D*Bc+dB β+Bc*finitePolynomial α
      let Cw := (weakDirectionMatrix p q k Ac Bc)ᵀ*chronologicalMatrix (rawNoiseMatrix (p+q-1) p q Ah Bh)
      let Qw := Cw*Cwᵀ
      (Qw-(c*‖β‖^2)•(1:Matrix (Fin (k+1)) (Fin (k+1)) ℝ)).PosSemidef ∧
      ((C*‖β‖^2)•(1:Matrix (Fin (k+1)) (Fin (k+1)) ℝ)-Qw).PosSemidef := by
  obtain ⟨c,C,hc,hC,hgain⟩ := raw_weak_covariance_loewner_gain (k:=k) N hN
  refine ⟨c,C,hc,hC,?_⟩
  intro β α
  dsimp only
  rw [chronological_projected_gram,← hsize]
  apply hgain β p q Ac Bc _ _ hAc hA hB
  rw [physical_numerator_independent_of_weak_error]
  exact hstrong β

end GramCov.SourceWeak
