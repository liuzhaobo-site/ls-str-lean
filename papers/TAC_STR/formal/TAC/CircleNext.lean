import TAC.Leverage
set_option maxHeartbeats 1500000
namespace TAC
open Filter
open scoped Topology
-- main.tex 254–258. Choose the first surviving coefficient and dominate its tail.
theorem symbol_circle (m : ℕ) (f : ℕ → ℕ → ℂ) (g : ℕ → ℂ)
    (ht : ∀ i < m, Tendsto (fun k => f k i) atTop (𝓝 (g i)))
    (hg : ∃ i < m, g i ≠ 0) :
    ∃ r c : ℝ, 0 < r ∧ r < 1 ∧ 0 < c ∧
      ∀ᶠ k in atTop, ∀ z : ℂ, ‖z‖ = r → c ≤ ‖∑ i ∈ Finset.range m, f k i * z^i‖ := by
  classical
  let s := Finset.range m
  let b := s.filter (fun i => g i ≠ 0)
  have hb : b.Nonempty := by simpa [b,s,Finset.Nonempty] using hg
  let j := b.min' hb
  obtain ⟨hj,hgj⟩ := Finset.mem_filter.mp (b.min'_mem hb)
  change g j ≠ 0 at hgj
  change j ∈ s at hj
  let B := ∑ i ∈ s, ‖g i‖
  have hB : ‖g j‖ ≤ B := Finset.single_le_sum (fun _ _ => norm_nonneg _) hj
  have hpos := norm_pos_iff.mpr hgj
  have hB' := hpos.trans_le hB
  let r := ‖g j‖ / (2*B)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := (div_lt_iff₀ (by positivity : 0 < 2*B)).mpr (by linarith)
  have he : r * B = ‖g j‖ / 2 := by unfold r; field_simp
  let c := ‖g j‖ * r^j / 4
  have hc : 0 < c := by unfold c; positivity
  refine ⟨r,c,hr,hr',hc,?_⟩
  have hlim : Tendsto (fun k => ∑ i ∈ s, ‖f k i - g i‖) atTop (𝓝 0) := by
    simpa using (tendsto_finset_sum s (fun i hi =>
      ((ht i (Finset.mem_range.mp hi)).sub (tendsto_const_nhds (x := g i))).norm))
  filter_upwards [hlim.eventually (gt_mem_nhds hc)] with k hk
  intro z hz
  have hu : ‖(∑ i ∈ s, f k i * z^i) - ∑ i ∈ s, g i * z^i‖ ≤ c := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans hk.le)
    intro i _
    rw [← sub_mul,norm_mul,norm_pow,hz]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.le hr'.le)
  have hl : ‖∑ i ∈ s.erase j, g i * z^i‖ ≤ 2*c := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (show B * r^(j+1) ≤ 2*c from by
      rw [pow_succ,show B * (r^j*r) = (r*B)*r^j by ring,he]; unfold c; linarith))
    unfold B
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset j s) (fun _ _ _ => mul_nonneg (norm_nonneg _) (by positivity : 0 ≤ r^(j+1))))
    intro i hi
    obtain ⟨hne,his⟩ := Finset.mem_erase.mp hi
    by_cases h : g i = 0
    · simp [h]
    have hji : j ≤ i := Finset.min'_le b i (Finset.mem_filter.mpr ⟨his,h⟩)
    rw [norm_mul,norm_pow,hz]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'.le (by omega)) (norm_nonneg _)
  have ha := norm_le_norm_add_norm_sub (∑ i ∈ s, g i * z^i) (g j * z^j)
  rw [← Finset.sum_erase_eq_sub hj,norm_mul,norm_pow,hz] at ha
  have hh := norm_le_norm_add_norm_sub (∑ i ∈ s, f k i * z^i) (∑ i ∈ s, g i * z^i)
  change c ≤ ‖∑ i ∈ s, f k i * z^i‖
  unfold c at *
  linarith

-- main.tex 254–258. A linear envelope in the shifted index suffices.
theorem weighted_circle (m n N : ℕ) (hm : m ≤ n + 1) (x f : ℕ → ℂ)
    (r a : ℝ) (hr : 0 < r) (hr' : r < 1) (ha : 0 ≤ a)
    (h : ∀ j < N, ‖∑ i ∈ Finset.range m, f i * x (n+j-i)‖ ≤ a * (j+1 : ℝ))
    (z : ℂ) (hz : ‖z‖ = r) :
    ‖∑ i ∈ Finset.range m, f i * window x z (n-i) N‖ ≤ a * (1-r)⁻¹ * (1-r)⁻¹ := by
  simp only [window,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hb (t : ℕ) : ∑ i ∈ Finset.range t, r^i ≤ (1-r)⁻¹ := by
    rw [geom_sum_eq hr'.ne, div_eq_mul_inv, show r-1 = -(1-r) by ring, inv_neg]
    nlinarith [mul_nonneg (by positivity : 0 ≤ r^t) (inv_nonneg.mpr (sub_nonneg.mpr hr'.le))]
  have hd : ∑ j ∈ Finset.range N, (j+1:ℝ)*r^j ≤ (1-r)⁻¹ * (1-r)⁻¹ := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N, if i ≤ j then r^i*r^(j-i) else 0 := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← Finset.sum_filter, show (Finset.range N).filter (fun i => i ≤ j) = Finset.range (j+1) by
          ext i; simp; have := Finset.mem_range.mp hj; omega]
        have he : ∀ i ∈ Finset.range (j+1), r^i*r^(j-i) = r^j := by
          intro i hi
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
        rw [Finset.sum_congr rfl he]
        simp
      _ ≤ _ := by
        rw [Finset.sum_comm]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb N) (inv_nonneg.mpr (sub_nonneg.mpr hr'.le)))
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← Finset.sum_filter, show (Finset.range N).filter (fun j => i ≤ j) = Finset.Ico i N by ext; simp [and_comm],
          Finset.sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left,← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hb _) (by positivity)
  rw [mul_assoc]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hd ha))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have he : ∀ i ∈ Finset.range m, f i * (x (n-i+j) * z^j) = f i * x (n+j-i) * z^j := by
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show n-i+j = n+j-i by omega,mul_assoc]
  rw [Finset.sum_congr rfl he,← Finset.sum_mul,norm_mul,norm_pow,hz,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h j (Finset.mem_range.mp hj)) (by positivity)

-- main.tex 254–258. Combine the circle, geometric and endpoint estimates.
theorem symbol_contradiction (m : ℕ) (x f : ℕ → ℕ → ℂ) (g : ℕ → ℂ)
    (ht : ∀ i < m, Tendsto (fun k => f k i) atTop (𝓝 (g i)))
    (hg : ∃ i < m, g i ≠ 0) (n N : ℕ → ℕ)
    (hN : ∀ k, 0 < N k) (hx : ∀ k, x k (n k) = 1)
    (P Q a : ℕ → ℝ) (hm : ∀ᶠ k in atTop, m ≤ n k + 1)
    (hp : ∀ᶠ k in atTop, ∀ j < n k, ‖x k j‖ ≤ P k)
    (hq : ∀ᶠ k in atTop, ∀ j < n k + N k, ‖x k j‖ ≤ Q k)
    (hp0 : Tendsto P atTop (𝓝 0))
    (hq0 : ∀ r : ℝ, 0 < r → r < 1 → Tendsto (fun k => r ^ N k * Q k) atTop (𝓝 0))
    (ha0 : Tendsto a atTop (𝓝 0))
    (ha : ∀ᶠ k in atTop, 0 ≤ a k ∧ ∀ j < N k,
      ‖∑ i ∈ Finset.range m, f k i * x k (n k+j-i)‖ ≤ a k * (j+1 : ℝ)) : False := by
  obtain ⟨r,c,hr,hr',hc,hl⟩ := symbol_circle m f g ht hg
  refine window_contradiction r c hr hr'.le hc x f n N m hN hx P Q hm hp hq ?_ hl ?_
  · have hlim := tendsto_finset_sum (Finset.range m) (fun i hi =>
      (ht i (Finset.mem_range.mp hi)).norm.mul_const (i:ℝ))
    simpa using hlim.mul (hp0.add (hq0 r hr hr'))
  · intro ε hε
    have ht' := (ha0.mul_const (1-r)⁻¹).mul_const (1-r)⁻¹
    simp only [zero_mul] at ht'
    filter_upwards [ha,hm,ht'.eventually (gt_mem_nhds hε)] with k hk hmk he
    exact fun z hz => (weighted_circle _ _ _ hmk _ _ _ _ hr hr' hk.1 hk.2 z hz).trans he.le
end TAC
