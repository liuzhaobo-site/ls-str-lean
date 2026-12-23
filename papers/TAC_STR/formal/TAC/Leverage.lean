import Mathlib.Algebra.Polynomial.OfFn
import LegacyPaper002.GrowthRLS
import TAC.SectionIII
open Paper002 Paper002.Moment.GrowthRLS Matrix Filter
open scoped Topology
namespace TAC
variable {d : ℕ} (A : Mat d) (φ : ℕ → Vec d)

noncomputable def gain (n : ℕ) := leverage (information A φ n) (φ n)
noncomputable def direction (n : ℕ) : Vec d := (gain A φ n)⁻¹ • ((information A φ n)⁻¹ *ᵥ φ n)

-- main.tex 245–249. Exact interpolant and its past energy.
theorem direction_energy (hA : A.PosDef) (n : ℕ) (hn : 0 < gain A φ n) :
    φ n ⬝ᵥ direction A φ n = 1 ∧
    (∑ j ∈ Finset.range n, (φ j ⬝ᵥ direction A φ n)^2) ≤ (gain A φ n)⁻¹ := by
  have h : φ n ⬝ᵥ direction A φ n = 1 := by
    rw [direction,dotProduct_smul,smul_eq_mul]
    exact inv_mul_cancel₀ hn.ne'
  refine ⟨h,?_⟩
  have hi : (information A φ n) *ᵥ direction A φ n = (gain A φ n)⁻¹ • φ n := by
    rw [direction,Matrix.mulVec_smul,inverse_action _ _ (information_positive_all _ _ hA _)]
  have he := information_quadratic A φ n (direction A φ n)
  rw [hi,dotProduct_smul,smul_eq_mul,dotProduct_comm,h,mul_one] at he
  have hp : 0 ≤ direction A φ n ⬝ᵥ (A *ᵥ direction A φ n) := by
    simpa using hA.posSemidef.2 (direction A φ n)
  linarith

-- main.tex 245–249. A quantitative trace estimate valid at every large leverage.
theorem direction_trace (n : ℕ) (hn : 1 ≤ gain A φ n) :
    coordinateSquare (direction A φ n) * gain A φ n ≤ 2*inverseTraceIncrement A φ n := by
  let u := (information A φ n)⁻¹ *ᵥ φ n
  have hs : coordinateSquare (direction A φ n) =
      (gain A φ n)⁻¹^2 * coordinateSquare u := by
    simp [coordinateSquare,direction,Pi.smul_apply,mul_pow,Finset.mul_sum,u]
  rw [hs]
  change _ ≤ 2 * (coordinateSquare u / (1+gain A φ n))
  have hp : 0 < gain A φ n := by linarith
  have hu : 0 ≤ coordinateSquare u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  field_simp
  nlinarith

-- main.tex 245–249. L can be random along a fixed sample path.
theorem direction_decay (hA : A.PosDef) (n : ℕ → ℕ) (L : ℕ → ℝ) (K : ℝ)
    (hg : Tendsto (fun k => gain A φ (n k)) atTop atTop)
    (hL : ∀ᶠ k in atTop, 0 ≤ L k ∧ L k ≤ K * gain A φ (n k)) (hK : 0 ≤ K) :
    Tendsto (fun k => coordinateSquare (direction A φ (n k)) * L k) atTop (𝓝 0) := by
  have ht : Tendsto n atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨C,hC⟩ := ((Finset.range b).finite_toSet.image (gain A φ)).bddAbove
    filter_upwards [hg.eventually (eventually_gt_atTop C)] with k hk
    by_contra! h
    exact hk.not_ge (hC ⟨n k,Finset.mem_range.mpr h,rfl⟩)
  have hu := (inverse_trace_increment_summable A φ hA).tendsto_atTop_zero.comp ht
  apply squeeze_zero' _ _ (show Tendsto (fun k => (2*K)*inverseTraceIncrement A φ (n k)) atTop (𝓝 0)
    from by simpa [Function.comp_def] using hu.const_mul (2*K))
  · filter_upwards [hL] with k hk using mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hk.1
  · filter_upwards [hL,hg.eventually (eventually_ge_atTop 1)] with k hk h
    have ha : 0 ≤ coordinateSquare (direction A φ (n k)) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_left hk.2 ha,
      mul_le_mul_of_nonneg_left (direction_trace A φ (n k) h) hK]

-- main.tex 254–257. Reindex one lag, keeping both edges exactly.
noncomputable def window (x : ℕ → ℂ) (z : ℂ) (n N : ℕ) :=
  ∑ j ∈ Finset.range N, x (n+j) * z^j

theorem window_split (x : ℕ → ℂ) (z : ℂ) (n i N : ℕ) :
    window x z n (i+N) = window x z n i + z^i * window x z (n+i) N := by
  unfold window
  rw [Finset.sum_range_add,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [← Nat.add_assoc,pow_add]; ring

theorem shifted_window (x : ℕ → ℂ) (z : ℂ) (n i N : ℕ) (hi : i ≤ n) :
    window x z (n-i) N - z^i * window x z n N =
      window x z (n-i) i - z^N * window x z (n-i+N) i := by
  have h := window_split x z (n-i) i N
  rw [Nat.sub_add_cancel hi, Nat.add_comm i N,window_split] at h
  linear_combination h

theorem edge_norm (x : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ ≤ 1) (n i : ℕ)
    (C : ℝ) (hc : ∀ j < i, ‖x (n+j)‖ ≤ C) :
    ‖window x z n i‖ ≤ i*C := by
  unfold window
  refine (norm_sum_le _ _).trans ?_
  have hs : (∑ _j ∈ Finset.range i, C) = i*C := by simp
  rw [← hs]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
    (hc j (Finset.mem_range.mp hj))

-- main.tex 254. The leading edge uses only past energy. The trailing edge
-- retains the factor z^N and is independent of the past-energy envelope.
theorem convolution_edges (x : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (n N m : ℕ) (f : ℕ → ℂ) (hm : m ≤ n+1)
    (P Q : ℝ) (hp : ∀ j < n, ‖x j‖ ≤ P)
    (hq : ∀ j < n+N, ‖x j‖ ≤ Q) :
    ‖(∑ i ∈ Finset.range m, f i * window x z (n-i) N) -
        (∑ i ∈ Finset.range m, f i * z^i) * window x z n N‖ ≤
      (∑ i ∈ Finset.range m, ‖f i‖ * i) * (P+‖z‖^N*Q) := by
  rw [Finset.sum_mul,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  rw [mul_assoc,← mul_sub,shifted_window x z n i N (by omega),norm_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_mul,norm_pow,mul_add,mul_left_comm (i:ℝ) (‖z‖^N)]
  exact add_le_add (edge_norm x z hz _ i P (fun j hj => hp _ (by omega)))
    (mul_le_mul_of_nonneg_left (edge_norm x z hz _ i Q (fun j hj => hq _ (by omega))) (by positivity))

-- main.tex 231–237. Squared finite-window convolution bound, with all lags
-- available from the first included observation onwards.
theorem lag_energy (m N : ℕ) (τ : Fin d → ℕ) (hτ : ∀ i, τ i ≤ m)
    (x : ℕ → ℝ) (u : Vec d) :
    ∑ j ∈ Finset.range N, (∑ i, u i * x (m+j-τ i))^2 ≤
      coordinateSquare u * (d * ∑ j ∈ Finset.range (m+N), x j^2) := by
  calc
    _ ≤ ∑ j ∈ Finset.range N, coordinateSquare u * ∑ i, x (m+j-τ i)^2 :=
      Finset.sum_le_sum fun j _ => Finset.sum_mul_sq_le_sq_mul_sq _ u (fun i => x (m+j-τ i))
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have e : (∑ _i : Fin d, ∑ j ∈ Finset.range (m+N), x j^2) =
          d * ∑ j ∈ Finset.range (m+N), x j^2 := by simp
      rw [← e]
      apply Finset.sum_le_sum
      intro i _
      have hi := hτ i
      let f := fun j => m+j-τ i
      have hf : Function.Injective f := by intro a b h; unfold f at h; omega
      rw [← Finset.sum_image (f := fun j => x j^2) hf.injOn]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
      intro j hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      simp only [Finset.mem_range,f] at *
      omega

-- main.tex 231–237. Apply the two convolution estimates to the noise Gram lower bound.
theorem direction_bound (m N : ℕ) (τ : Fin d → ℕ) (hτ : ∀ i, τ i ≤ m)
    (x y w : ℕ → ℝ) (u v : Vec d) (b : ℝ)
    (hl : b ≤ ∑ j ∈ Finset.range N, w j ^ 2)
    (he : ∀ j < N, w j = (∑ i, u i * x (m+j-τ i)) - ∑ i, v i * y (m+j-τ i)) :
    b ≤ 2 * (coordinateSquare u * (d * ∑ j ∈ Finset.range (m+N), x j^2) +
      coordinateSquare v * (d * ∑ j ∈ Finset.range (m+N), y j^2)) := by
  refine hl.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (lag_energy m N τ hτ x u) (lag_energy m N τ hτ y v)) (by norm_num : (0:ℝ) ≤ 2)))
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [he j (Finset.mem_range.mp hj)]
  exact (show ∀ a b : ℝ, (a-b)^2 ≤ 2*(a^2+b^2) from fun a b => by nlinarith [sq_nonneg (a+b)]) _ _

-- main.tex 239–243. Limit of the theta-direction estimate forces every
-- coefficient of the input perturbation to vanish if the symbol vanishes.
open Polynomial in
theorem nonzero_symbol {p q : ℕ} (a : Vec p) (b : Vec q)
    (hu : coordinateSquare a + coordinateSquare b = 1)
    (F G : Polynomial ℝ) (hG : G ≠ 0) (C : ℝ) (D : ℕ)
    (he : ∀ i : Fin q,
      ((F * ofFn q b - G * (-X * ofFn p a)) - ofFn q b).coeff i.val ^ 2 ≤
        C * ∑ j : Fin D, (F * ofFn q b - G * (-X * ofFn p a)).coeff j.val ^ 2) :
    F * ofFn q b - G * (-X * ofFn p a) ≠ 0 := by
  intro h
  have hb : b = 0 := by
    ext i
    have hi := he i
    rw [h] at hi
    simp [ofFn_coeff_eq_val_of_lt _ i.isLt] at hi
    exact hi
  have heq : ofFn q b = 0 := by simp [hb]
  rw [heq,mul_zero,zero_sub,neg_eq_zero] at h
  have ha := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hG)).resolve_left
    (neg_ne_zero.mpr X_ne_zero)
  have hz : a = 0 := by
    ext i
    have hi := congrArg (fun P : Polynomial ℝ => P.coeff i.val) ha
    simpa [ofFn_coeff_eq_val_of_lt _ i.isLt] using hi
  simp [hz,hb,coordinateSquare] at hu

-- main.tex 239–243. Pass the normalized theta-direction bound to the limit.
open Polynomial in
theorem limit_symbol {p q : ℕ} (a : Vec p) (b : Vec q)
    (hu : coordinateSquare a + coordinateSquare b = 1)
    (F G : Polynomial ℝ) (hG : G ≠ 0) (C : ℝ) (D : ℕ)
    (S B : ℕ → Polynomial ℝ) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hS : ∀ i, Tendsto (fun k => (S k).coeff i) atTop
      (𝓝 ((F * ofFn q b - G * (-X * ofFn p a)).coeff i)))
    (hB : ∀ i, Tendsto (fun k => (B k).coeff i) atTop (𝓝 ((ofFn q b).coeff i)))
    (h : ∀ᶠ k in atTop, ∀ i : Fin q,
      (S k - B k).coeff i.val ^ 2 ≤
        C * (e k + ∑ j : Fin D, (S k).coeff j.val ^ 2)) :
    F * ofFn q b - G * (-X * ofFn p a) ≠ 0 := by
  refine nonzero_symbol a b hu F G hG C D fun i => ?_
  rw [coeff_sub]
  have hl := ((hS i.val).sub (hB i.val)).pow 2
  have hr := (he.add (tendsto_finset_sum Finset.univ
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin D))) => (hS j.val).pow 2))).const_mul C
  rw [zero_add] at hr
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [h] with k hk using by simpa [coeff_sub] using hk i

-- main.tex 245–252. Both terms on the right of the squared directional
-- bound vanish. The left side is n times the squared noise coefficient norm.
theorem small_noise (hA : A.PosDef) (n : ℕ → ℕ) (L : ℕ → ℝ) (K : ℝ)
    (hg : Tendsto (fun k => gain A φ (n k)) atTop atTop)
    (hL : ∀ᶠ k in atTop, 0 ≤ L k ∧ L k ≤ K * gain A φ (n k)) (hK : 0 ≤ K)
    (u : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᶠ k in atTop, 0 ≤ u k ∧ u k ≤ C *
      (coordinateSquare (direction A φ (n k)) * L k +
      ∑ j ∈ Finset.range (n k), (φ j ⬝ᵥ direction A φ (n k))^2)) :
    Tendsto u atTop (𝓝 0) := by
  have ht := ((direction_decay A φ hA n L K hg hL hK).add
    (tendsto_inv_atTop_zero.comp hg)).const_mul C
  rw [zero_add,mul_zero] at ht
  apply squeeze_zero' (hb.mono fun _ h => h.1) _ ht
  filter_upwards [hb,hg.eventually (eventually_gt_atTop 0)] with k h hp
  exact h.2.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (direction_energy A φ hA _ hp).2) hC)

-- main.tex 254–258. The final contradiction only needs the three uniform
-- bounds before reindexing and a lower bound for the symbol on one circle.
theorem window_contradiction (r c : ℝ) (hr : 0 < r) (hr' : r ≤ 1) (hc : 0 < c)
    (x f : ℕ → ℕ → ℂ) (n N : ℕ → ℕ) (m : ℕ)
    (hN : ∀ k, 0 < N k) (hx : ∀ k, x k (n k) = 1)
    (P Q : ℕ → ℝ) (hm : ∀ᶠ k in atTop, m ≤ n k + 1)
    (hp : ∀ᶠ k in atTop, ∀ j < n k, ‖x k j‖ ≤ P k)
    (hq : ∀ᶠ k in atTop, ∀ j < n k + N k, ‖x k j‖ ≤ Q k)
    (hedge : Tendsto (fun k => (∑ i ∈ Finset.range m, ‖f k i‖ * i) *
      (P k + r ^ N k * Q k)) atTop (𝓝 0))
    (hl : ∀ᶠ k in atTop, ∀ z : ℂ, ‖z‖ = r → c ≤ ‖∑ i ∈ Finset.range m, f k i * z^i‖)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ z : ℂ, ‖z‖ = r →
      ‖∑ i ∈ Finset.range m, f k i * window (x k) z (n k-i) (N k)‖ ≤ ε) : False := by
  apply circle_contradiction hr hc (fun k z => window (x k) z (n k) (N k))
    (fun k z => ∑ i ∈ Finset.range m, f k i * z^i) _ _ hl
  · intro ε hε
    filter_upwards [hs (ε/2) (by linarith),hm,hp,hq,
      hedge.eventually (gt_mem_nhds (by linarith : 0 < ε/2))] with k hk hmk hpk hqk he
    intro z hz
    have hb := convolution_edges (x k) z (hz.le.trans hr') (n k) (N k) m (f k) hmk
      (P k) (Q k) hpk hqk
    rw [hz] at hb
    specialize hk z hz
    have aux (a b : ℂ) (ha : ‖a‖ ≤ ε/2) (hab : ‖a-b‖ ≤ ε/2) : ‖b‖ ≤ ε := by
      have h := norm_le_norm_sub_add b a
      rw [norm_sub_rev] at h
      linarith
    exact aux _ _ hk (hb.trans (le_of_lt he))
  · intro k
    unfold window
    fun_prop
  · intro k
    simp only [window]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (hN k))]
    · simp [hx]
    intro j _ hj
    simp [zero_pow hj]
end TAC
