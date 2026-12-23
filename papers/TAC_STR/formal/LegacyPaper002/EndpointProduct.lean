import LegacyPaper002.GrowthProduct

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ENNReal ProbabilityTheory Topology MatrixOrder BigOperators
namespace Paper002.Moment.EndpointProduct
open GrowthProduct

theorem finite_prefix_linear_product_bound (b : ℕ → ℝ) (hb : ∀ j,0≤b j) (N : ℕ)
    (H : ℝ) (hH : 1≤H) :
    (∏ j ∈ Finset.range N,(1+b j*H))≤(∏ j ∈ Finset.range N,(1+b j))*H^N := by
  calc
    _≤∏ j ∈ Finset.range N,((1+b j)*H) := Finset.prod_le_prod
      (fun j _ => by nlinarith [hb j]) (fun j _ => by nlinarith [hb j])
    _=_ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]

theorem nat_power_exp_bound (N : ℕ) (a : ℝ) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∀ H : ℝ,0≤H → H^N≤C*Real.exp (a*H) := by
  let C := (N.factorial:ℝ)/a^N
  have hf : 0<(N.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos N
  have haN : 0<a^N := pow_pos ha N
  refine ⟨C,div_pos hf haN,fun H hH => ?_⟩
  have hh := Real.pow_div_factorial_le_exp (a*H) (mul_nonneg ha.le hH) N
  have hmul := (div_le_iff₀ hf).1 hh
  rw [mul_pow] at hmul
  change H^N≤((N.factorial:ℝ)/a^N)*Real.exp (a*H)
  rw [show ((N.factorial:ℝ)/a^N)*Real.exp (a*H)=((N.factorial:ℝ)*Real.exp (a*H))/a^N by ring]
  apply (le_div_iff₀ haN).2
  nlinarith

theorem finite_horizon_feedback_product (ω Δ : ℕ → ℝ) (c A ε : ℝ)
    (hc : 0<c) (hA : 0<A) (hε : 0<ε) (hω : ∀ j,0≤ω j) (hΔ : ∀ j,0≤Δ j)
    (hsum : Summable Δ) :
    ∃ C : ℝ,0<C ∧ ∀ (H : ℝ),1≤H → ∀ n : ℕ,
      (∑ j ∈ Finset.range n,ω j)≤A*H → ∀ i : ℕ,
      (∏ j ∈ Finset.Ico i n,(1+c*ω j*Δ j*H))≤C*Real.exp (ε*H) := by
  obtain ⟨N,hN⟩ := summable_nonnegative_small_tail Δ hΔ hsum ((ε/2)^2/(4*c*A)) (by positivity)
  obtain ⟨Q,hQ,hpower⟩ := nat_power_exp_bound N (ε/2) (by positivity)
  let b := fun j => c*ω j*Δ j
  have hb : ∀ j,0≤b j := fun j => mul_nonneg (mul_nonneg hc.le (hω j)) (hΔ j)
  let P := ∏ j ∈ Finset.range N,(1+b j)
  have hP : 1≤P := product_one_le _ _ (fun j _ => le_add_of_nonneg_right (hb j))
  refine ⟨P*Q,mul_pos (lt_of_lt_of_le zero_lt_one hP) hQ,fun H hH n hbudget i => ?_⟩
  let f := fun j => 1+b j*H
  have hf : ∀ j,1≤f j := fun j => le_add_of_nonneg_right
    (mul_nonneg (hb j) (zero_le_one.trans hH))
  have hprefix : (∏ j ∈ Finset.range N,f j)≤P*Q*Real.exp ((ε/2)*H) := by
    have h1 := finite_prefix_linear_product_bound b hb N H hH
    have h2 := mul_le_mul_of_nonneg_left (hpower H (zero_le_one.trans hH)) (zero_le_one.trans hP)
    exact h1.trans (by nlinarith)
  have htail : (∏ j ∈ Finset.Ico N n,f j)≤Real.exp ((ε/2)*H) := by
    apply finite_product_from_log_sum (Finset.Ico N n) (fun j => b j*H)
      (fun j hj => mul_nonneg (hb j) (zero_le_one.trans hH))
    apply log_sum_from_moment_budget (Finset.Ico N n) ω Δ (fun _ => H) c A H (ε/2)
      hc hA (zero_le_one.trans hH) (by positivity) hω hΔ
      (fun _ => zero_le_one.trans hH) (fun _ _ => le_rfl)
    · exact (Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
        (fun j hj hjn => hω j)).trans hbudget
    · exact hN (Finset.Ico N n) (fun j hj => (Finset.mem_Ico.mp hj).1)
  have hfull : (∏ j ∈ Finset.range n,f j)≤P*Q*Real.exp (ε*H) := by
    by_cases hNn : N≤n
    · rw [←Finset.prod_range_mul_prod_Ico f hNn]
      have hmul := mul_le_mul hprefix htail
        (Finset.prod_nonneg fun j _ => zero_le_one.trans (hf j))
        (mul_nonneg (mul_nonneg (zero_le_one.trans hP) hQ.le) (Real.exp_nonneg _))
      have he : Real.exp ((ε/2)*H)*Real.exp ((ε/2)*H)=Real.exp (ε*H) := by
        rw [←Real.exp_add];congr 1;ring
      exact hmul.trans_eq (by rw [show P*Q*Real.exp ((ε/2)*H)*Real.exp ((ε/2)*H)=
        P*Q*(Real.exp ((ε/2)*H)*Real.exp ((ε/2)*H)) by ring,he])
    · have hsmall := product_subset_bound (Finset.range n) (Finset.range N) f
        (Finset.range_mono (le_of_not_ge hNn)) (fun j _ => hf j)
      have he : Real.exp ((ε/2)*H)≤Real.exp (ε*H) := Real.exp_le_exp.mpr (by nlinarith)
      exact hsmall.trans (hprefix.trans (mul_le_mul_of_nonneg_left he (mul_nonneg (zero_le_one.trans hP) hQ.le)))
  exact (product_subset_bound (Finset.Ico i n) (Finset.range n) f
    (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) (fun j _ => hf j)).trans hfull

theorem finite_horizon_state_bound (E ω Δ : ℕ → ℝ) (ρ c A ε : ℝ)
    (hρ0 : 0<ρ) (hρ1 : ρ<1) (hc : 0<c) (hA : 0<A) (hε : 0<ε)
    (hE0 : 0≤E 0) (hω : ∀ j,0≤ω j) (hΔ : ∀ j,0≤Δ j) (hsum : Summable Δ) :
    ∃ C : ℝ,0<C ∧ ∀ (N : ℕ) (H B : ℝ),1≤H → 0≤B →
      (∑ j ∈ Finset.range N,ω j)≤A*H →
      (∀ j<N,E (j+1)≤(ρ+c*ω j*Δ j*H)*E j+B) →
      ∀ k≤N,E k≤C*Real.exp (ε*H)*(E 0+B/(1-ρ)) := by
  obtain ⟨C,hC,hproduct⟩ := finite_horizon_feedback_product ω Δ (c/ρ) A ε
    (div_pos hc hρ0) hA hε hω hΔ hsum
  refine ⟨C,hC,fun N H B hH hB hbudget hrec k hk => ?_⟩
  let a := fun j => (c/ρ)*ω j*Δ j*H
  let F := fun j => E (j+1)-ρ*(1+a j)*E j
  have ha : ∀ j,0≤a j := fun j => mul_nonneg
    (mul_nonneg (mul_nonneg (div_nonneg hc.le hρ0.le) (hω j)) (hΔ j)) (zero_le_one.trans hH)
  have hglobal : ∀ j,E (j+1)≤ρ*(1+a j)*E j+F j := fun j => by dsimp [F];linarith
  have hF : ∀ j<k,F j≤B := by
    intro j hj
    have hr := hrec j (lt_of_lt_of_le hj hk)
    have heq : ρ*(1+a j)=ρ+c*ω j*Δ j*H := by
      dsimp [a]
      field_simp
      <;> ring
    dsimp [F]
    rw [heq]
    linarith
  have he := geometric_recursion_product_bound E a F ρ B hρ0.le hρ1 hE0 hB ha hglobal k hF
  have hbudgetk : (∑ j ∈ Finset.range k,ω j)≤A*H :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun j hj hjk => hω j)).trans hbudget
  have hp := hproduct H hH k hbudgetk 0
  rw [Nat.Ico_zero_eq_range] at hp
  have hV : 0≤E 0+B/(1-ρ) := add_nonneg hE0 (div_nonneg hB (by linarith))
  exact he.trans (by nlinarith [mul_le_mul_of_nonneg_left hp hV])

end Paper002.Moment.EndpointProduct
