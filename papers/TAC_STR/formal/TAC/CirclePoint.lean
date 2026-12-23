import TAC.Symbol
import TAC.WindowNoise
namespace TAC
open Polynomial GramCov.SourceWeak Paper002 Filter
open scoped Topology
set_option maxHeartbeats 800000
-- main.tex 254–258. The Cauchy bound uses a whole prefix and no individual noise estimates.
theorem prefix_filter_bound (m t : ℕ) (ht : m ≤ t) (P : ℝ[X]) (hp : P.natDegree ≤ m)
    (x : ℕ → ℝ) :
    polynomialFilter P (extendZero x) t ^ 2 ≤
      coordinateSquare (fun i : Fin (m+1) => P.coeff i.val) *
        ∑ i ∈ Finset.range (t+1), x i ^ 2 := by
  have h := padded_filter m (t-m) P hp x
  rw [Nat.add_sub_of_le ht] at h
  rw [h]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i : Fin (m+1) => P.coeff i.val)
    (fun i => x (t-i.val))).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let b := fun i : Fin (m+1) => t-i.val
  have hb : Function.Injective b := by
    intro i j h
    unfold b at h
    omega
  have hs : Finset.univ.image b ⊆ Finset.range (t+1) := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (by unfold b; omega)
  have he := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => x i ^ 2) hs
    (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_image hb.injOn] at he
  exact he

-- main.tex 254–258. Window envelope with vanishing factor.
theorem window_envelope (m : ℕ) (n N : ℕ → ℕ) (P Q Z : ℕ → ℝ[X])
    (x y : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (hn : Tendsto n atTop atTop)
    (hw : ∀ᶠ t : ℕ in atTop, ∑ i ∈ Finset.range t, w i^2 ≤ C*t)
    (hd : ∀ k, (P k).natDegree ≤ m ∧ (Q k).natDegree ≤ m ∧ (Z k).natDegree ≤ m)
    (he : ∀ k (t : ℕ), m ≤ t →
      polynomialFilter (P k) (extendZero (y k)) t - polynomialFilter (Q k) (extendZero (x k)) t =
      polynomialFilter (Z k) (extendZero w) t) :
    let sq := fun F : ℝ[X] => coordinateSquare (fun i : Fin (m+1) => F.coeff i.val)
    Tendsto (fun k => sq (P k) * ∑ i ∈ Finset.range (n k + N k), y k i ^ 2) atTop (𝓝 0) →
    Tendsto (fun k => sq (Z k) * (n k:ℝ)) atTop (𝓝 0) →
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, 0 ≤ a k ∧ ∀ j < N k,
        ‖∑ i ∈ Finset.range (m+1), ((Q k).coeff i : ℂ) * (x k (n k+j-i) : ℂ)‖ ≤ a k * (j+1 : ℝ) := by
  intro sq h1 h2
  let U := fun k => sq (P k) * ∑ i ∈ Finset.range (n k + N k), y k i ^ 2
  let V := fun k => sq (Z k) * (n k:ℝ) * (2*C)
  refine ⟨fun k => Real.sqrt (2*(U k + V k)),?_,?_⟩
  · simpa [U,V] using ((h1.add (h2.mul_const (2*C))).const_mul 2).sqrt
  obtain ⟨l,hl⟩ := eventually_atTop.mp hw
  filter_upwards [hn.eventually (eventually_ge_atTop (m+l+1))] with k hk
  refine ⟨Real.sqrt_nonneg _,?_⟩
  intro j hj
  have ht : m ≤ n k+j := by omega
  have hsq (F) : 0 ≤ sq F := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu : 0 ≤ U k := mul_nonneg (hsq _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hv : 0 ≤ V k := mul_nonneg (mul_nonneg (hsq _) (Nat.cast_nonneg _)) (by positivity)
  have hp := (prefix_filter_bound _ _ ht _ (hd k).1 (y k)).trans
    (show _ ≤ U k from mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => sq_nonneg _)) (hsq _))
  have hz := (prefix_filter_bound _ _ ht _ (hd k).2.2 w).trans
    (mul_le_mul_of_nonneg_left (hl (n k+j+1) (by omega)) (hsq _))
  have hj1 : 1 ≤ (j+1:ℝ)^2 := by nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hz' : polynomialFilter (Z k) (extendZero w) ((n k+j:ℕ):ℤ) ^ 2 ≤ V k*(j+1:ℝ)^2 := by
    refine hz.trans ?_
    have hnk : (1:ℝ) ≤ n k := by exact_mod_cast (show 1 ≤ n k by omega)
    have hn' : (↑(n k+j+1:ℕ) : ℝ) ≤ (n k:ℝ)*2*(j+1:ℝ)^2 := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hnk (show 0 ≤ (j:ℝ) by positivity),
        mul_le_mul_of_nonneg_left (show (j+1:ℝ) ≤ (j+1:ℝ)^2 by nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) (Nat.cast_nonneg (n k) : (0:ℝ) ≤ n k)]
    unfold V
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn' hc) (hsq (Z k))).trans_eq ?_
    ring
  have hq := padded_filter m (n k+j-m) (Q k) (hd k).2.1 (x k)
  rw [Nat.add_sub_of_le ht,Fin.sum_univ_eq_sum_range (fun i => (Q k).coeff i * x k (n k+j-i))] at hq
  simp only [← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,← hq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
  have he' := he k _ ht
  rw [show polynomialFilter (Q k) (extendZero (x k)) ((n k+j:ℕ):ℤ) = polynomialFilter (P k) (extendZero (y k)) ((n k+j:ℕ):ℤ) - polynomialFilter (Z k) (extendZero w) ((n k+j:ℕ):ℤ) by linarith]
  exact (show ∀ a b : ℝ, (a-b)^2 ≤ 2*(a^2+b^2) from fun a b => by nlinarith [sq_nonneg (a+b)]) _ _ |>.trans
    (by nlinarith [mul_le_mul_of_nonneg_left hj1 hu])

-- main.tex 245–258. The first projection contribution vanishes.
theorem projected_window_decay (p q : ℕ) (θ : Vec (p+(q+1)))
    (A : Mat (p+(q+1))) (hA : A.PosDef) (φ : ℕ → Vec (p+(q+1)))
    (n N : ℕ → ℕ) (hg : Tendsto (fun k => gain A φ (n k)) atTop atTop)
    (L : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hL : ∀ᶠ k in atTop, 0 ≤ L k ∧ L k ≤ K * gain A φ (n k))
    (v : ℕ → Vec (p+(q+1)))
    (he : ∀ᶠ k in atTop, (∑ j ∈ Finset.range (n k+N k), (φ j ⬝ᵥ v k)^2) ≤ L k) :
    Tendsto (fun k => coordinateSquare (coeffVector (p+q) (symbolMap p q θ (direction A φ (n k)))) *
      ∑ j ∈ Finset.range (n k+N k), (φ j ⬝ᵥ v k)^2) atTop (𝓝 0) := by
  have ht := (direction_decay A φ hA n L K hg hL hK).const_mul (‖symbolOp p q θ‖^2)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun k =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) ?_ ht
  filter_upwards [he] with k hk
  rw [← mul_assoc]
  exact mul_le_mul (symbol_bound p q θ _) hk (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
end TAC
