import TAC.Theta
import TAC.CirclePoint
import TAC.CircleNext
namespace TAC
open Paper002 Matrix Filter Paper002.Moment.BurstWindow
open scoped Topology
-- main.tex 254–258. Polynomial growth is enough at the right edge.
theorem tail_zero (N T : ℕ → ℕ) (ht : Tendsto T atTop atTop)
    (hn : ∀ᶠ k in atTop, T k ≤ N k) (A r : ℝ) (ha : 0 ≤ A) (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (fun k => r ^ N k * (A*T k + 1)) atTop (𝓝 0) := by
  have h := (summable_norm_pow_mul_geometric_of_norm_lt_one 1
    (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr.le])).tendsto_atTop_zero
  have ht' : Tendsto (fun n : ℕ => (n:ℝ)*r^n) atTop (𝓝 0) := by
    exact h.congr (fun n => by rw [pow_one,Real.norm_of_nonneg (by positivity)])
  have hu := ((ht'.comp ht).const_mul A).add ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).comp ht)
  rw [mul_zero,zero_add] at hu
  apply squeeze_zero' (Eventually.of_forall (fun k => by positivity)) _ hu
  filter_upwards [hn] with k hk
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le hr1.le hk) (by positivity : 0 ≤ A*T k+1)).trans ?_
  simp only [Function.comp_apply]
  exact le_of_eq (by ring)

theorem projection_edges {d : ℕ} (A : Mat d) (hA : A.PosDef) (φ : ℕ → Vec d)
    (n T : ℕ → ℕ) (hg : Tendsto (fun k => gain A φ (n k)) atTop atTop)
    (B : ℝ) (hb : ∀ᶠ k in atTop, regressorEnergy φ (2*T k) ≤ B*T k) :
    ∀ᶠ k in atTop,
      (∀ i < n k, |φ i ⬝ᵥ direction A φ (n k)| ≤ Real.sqrt (gain A φ (n k))⁻¹) ∧
      (∀ i < 2*T k, |φ i ⬝ᵥ direction A φ (n k)| ≤ B*T k+1) := by
  have hd := direction_decay A φ hA n (fun _ => 1) 1 hg
    ((hg.eventually (eventually_ge_atTop 1)).mono fun k hk => ⟨zero_le_one,by simpa⟩) zero_le_one
  filter_upwards [hb,hg.eventually (eventually_gt_atTop 0),hd.eventually (gt_mem_nhds zero_lt_one)]
    with k hk hp hu
  constructor
  · intro i hi
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((Finset.single_le_sum
      (f := fun j => (φ j ⬝ᵥ direction A φ (n k))^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr hi)).trans (direction_energy A φ hA _ hp).2)
  · intro i hi
    have hh := (Finset.single_le_sum (f := fun j => (φ j ⬝ᵥ direction A φ (n k))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hi)).trans
        (projection_sum φ (direction A φ (n k)) (2*T k))
    have he : 0 ≤ regressorEnergy φ (2*T k) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h := hh.trans (mul_le_of_le_one_right he (by simpa using hu.le))
    nlinarith [h.trans hk,sq_abs (φ i ⬝ᵥ direction A φ (n k)),sq_nonneg (|φ i ⬝ᵥ direction A φ (n k)|-1)]
end TAC
