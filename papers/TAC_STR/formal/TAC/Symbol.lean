import TAC.WindowNoise
import TAC.Selection
namespace TAC
open Polynomial Paper002 Paper002.Moment.BurstWindow Filter Matrix
open scoped Topology
noncomputable section
variable (p q : ℕ) (θ : Vec (p+(q+1)))

-- main.tex 210–216. Linear dependence on the direction, including p=0.
def symbolMap : Vec (p+(q+1)) →ₗ[ℝ] ℝ[X] where
  toFun v := (1-impulseOutputPolynomial p q θ)*impulseInputPolynomial p q v -
    impulseInputPolynomial p q θ*(-impulseOutputPolynomial p q v)
  map_add' v w := by
    simp only [impulseInputPolynomial,impulseOutputPolynomial,Pi.add_apply,map_add,
      add_mul,Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    simp only [impulseInputPolynomial,impulseOutputPolynomial,Pi.smul_apply,smul_eq_mul,
      map_mul,RingHom.id_apply,smul_eq_C_mul,mul_assoc,← Finset.mul_sum]
    ring

def coeffVector (m : ℕ) (P : ℝ[X]) : Vec (m+1) := fun i => P.coeff i.val

def symbolOp : EuclideanSpace ℝ (Fin (p+(q+1))) →L[ℝ] EuclideanSpace ℝ (Fin (p+q+1)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => WithLp.toLp 2 (coeffVector (p+q) (symbolMap p q θ (WithLp.ofLp v)))
    map_add' := by intros; ext; simp [coeffVector]
    map_smul' := by intros; ext; simp [coeffVector] }

theorem symbol_bound (v : Vec (p+(q+1))) :
    coordinateSquare (coeffVector (p+q) (symbolMap p q θ v)) ≤
      ‖symbolOp p q θ‖^2 * coordinateSquare v := by
  rw [coordinate_square_euclidean,coordinate_square_euclidean,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((symbolOp p q θ).le_opNorm (WithLp.toLp 2 v)) 2


-- main.tex 245–253. Convert complete windows to a full prefix.
theorem prefix_decay {d : ℕ} (A : Mat d) (hA : A.PosDef) (φ : ℕ → Vec d)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hg : Tendsto (fun k => gain A φ (n k)) atTop atTop)
    (L : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hL : ∀ᶠ k in atTop, 0 ≤ L k ∧ L k ≤ K * gain A φ (n k))
    (m : ℕ) (c D : ℝ) (hc : 0 < c) (hD : 0 ≤ D)
    (Z : ℕ → ℝ) (hz : ∀ k, 0 ≤ Z k)
    (hb : ∀ᶠ k in atTop, c * Z k * ↑(n k-m) ≤
      D * (coordinateSquare (direction A φ (n k)) * L k +
      ∑ j ∈ Finset.range (n k), (φ j ⬝ᵥ direction A φ (n k))^2)) :
    Tendsto (fun k => Z k * (n k:ℝ)) atTop (𝓝 0) := by
  refine small_noise A φ hA n L K hg hL hK _ (2*D/c) (by positivity) ?_
  filter_upwards [hb,hn.eventually (eventually_ge_atTop (2*m))] with k hk hm
  refine ⟨mul_nonneg (hz k) (by positivity),?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  have ht : (n k:ℝ) ≤ 2*↑(n k-m) := by exact_mod_cast (by omega : n k ≤ 2*(n k-m))
  nlinarith only [hk,mul_le_mul_of_nonneg_left ht (mul_nonneg hc.le (hz k))]
-- main.tex 245–253. Normalize both directions before taking the limit.
theorem projected_decay (A : Mat (p+(q+1))) (hA : A.PosDef) (φ : ℕ → Vec (p+(q+1)))
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hg : Tendsto (fun k => gain A φ (n k)) atTop atTop)
    (L : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hL : ∀ᶠ k in atTop, 0 ≤ L k ∧ L k ≤ K * gain A φ (n k))
    (v : ℕ → Vec (p+(q+1))) (hv : ∀ k, coordinateSquare (v k) = 1)
    (he : ∀ᶠ k in atTop, (∑ j ∈ Finset.range (n k), (φ j ⬝ᵥ v k)^2) ≤ L k)
    (c : ℝ) (hc : 0 < c) (Z : ℕ → ℝ) (hz : ∀ k, 0 ≤ Z k)
    (hb : ∀ᶠ k in atTop, c * Z k * ↑(n k-(p+q)) ≤
      2 * (coordinateSquare (coeffVector (p+q) (symbolMap p q θ (direction A φ (n k)))) *
        (↑(p+q+1:ℕ) * ∑ j ∈ Finset.range (n k), (φ j ⬝ᵥ v k)^2) +
        coordinateSquare (coeffVector (p+q) (symbolMap p q θ (v k))) *
        (↑(p+q+1:ℕ) * ∑ j ∈ Finset.range (n k), (φ j ⬝ᵥ direction A φ (n k))^2))) :
    Tendsto (fun k => Z k * (n k:ℝ)) atTop (𝓝 0) := by
  refine prefix_decay A hA φ n hn hg L K hK hL (p+q) c
    (2 * ‖symbolOp p q θ‖^2 * ↑(p+q+1:ℕ)) hc (by positivity) Z hz ?_
  filter_upwards [hb,he] with k hk he'
  have hu := symbol_bound p q θ (v k)
  rw [hv k,mul_one] at hu
  refine hk.trans ?_
  have hs (x : Vec (p+(q+1))) : 0 ≤ coordinateSquare x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 := mul_le_mul (symbol_bound p q θ (direction A φ (n k)))
    (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (p+q+1))) (by positivity)
    (mul_nonneg (sq_nonneg _) (hs _))
  have h2 := mul_le_mul_of_nonneg_right hu (show 0 ≤ (↑(p+q+1:ℕ):ℝ) *
    ∑ j ∈ Finset.range (n k), (φ j ⬝ᵥ direction A φ (n k))^2 by positivity)
  exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num : (0:ℝ) ≤ 2)).trans (by apply le_of_eq; ring)
end
end TAC
