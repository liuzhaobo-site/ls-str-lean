import LegacyPaper002.GuoGlobal

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ENNReal ProbabilityTheory Topology MatrixOrder BigOperators
namespace Paper002.Moment.GrowthProduct
universe u

theorem log_one_add_le_two_sqrt (x : ℝ) (hx : 0 ≤ x) :
    Real.log (1+x) ≤ 2*Real.sqrt x := by
  have hp : 0 < 1+x := by linarith
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at h
  have hroot : Real.sqrt (1+x) ≤ 1+Real.sqrt x := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hx,Real.sqrt_nonneg x]
  linarith

theorem finite_product_from_log_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (B : ℝ)
    (hsum : ∑ i ∈ s, Real.log (1+f i) ≤ B) :
    (∏ i ∈ s, (1+f i)) ≤ Real.exp B := by
  have hp : ∀ i ∈ s, 0 < 1+f i := fun i hi => by linarith [hf i hi]
  have hprod : 0 < ∏ i ∈ s, (1+f i) := Finset.prod_pos hp
  rw [← Real.exp_log hprod] 
  apply Real.exp_le_exp.mpr
  rwa [Real.log_prod s (fun i => 1+f i) (fun i hi => (hp i hi).ne')]

theorem log_sum_from_moment_budget {ι : Type*} (s : Finset ι)
    (ω Δ ℒ : ι → ℝ) (c A L ε : ℝ) (hc : 0 < c) (hA : 0 < A)
    (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hω : ∀ i, 0 ≤ ω i) (hΔ : ∀ i, 0 ≤ Δ i)
    (hℒ : ∀ i, 0 ≤ ℒ i) (hℒL : ∀ i ∈ s, ℒ i ≤ L)
    (hbudget : ∑ i ∈ s, ω i ≤ A*L)
    (htail : ∑ i ∈ s, Δ i ≤ ε^2/(4*c*A)) :
    ∑ i ∈ s, Real.log (1+c*ω i*Δ i*ℒ i) ≤ ε*L := by
  let S : ℝ := ∑ i ∈ s, Real.sqrt (ω i)*Real.sqrt (Δ i)
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => Real.sqrt (ω i)) (fun i => Real.sqrt (Δ i))
  simp only [Real.sq_sqrt (hω _),Real.sq_sqrt (hΔ _)] at hCS
  change S ≤ Real.sqrt (∑ i ∈ s, ω i)*Real.sqrt (∑ i ∈ s, Δ i) at hCS
  have hωsum : 0 ≤ ∑ i ∈ s, ω i := Finset.sum_nonneg fun i _ => hω i
  have hΔsum : 0 ≤ ∑ i ∈ s, Δ i := Finset.sum_nonneg fun i _ => hΔ i
  have hSsq : S^2 ≤ (∑ i ∈ s, ω i)*(∑ i ∈ s, Δ i) := by
    have h := pow_le_pow_left₀ hS hCS 2
    simpa only [mul_pow,Real.sq_sqrt hωsum,Real.sq_sqrt hΔsum] using h
  have hlog : (∑ i ∈ s, Real.log (1+c*ω i*Δ i*ℒ i)) ≤ 2*Real.sqrt (c*L)*S := by
    calc
      _ ≤ ∑ i ∈ s, 2*Real.sqrt (c*ω i*Δ i*ℒ i) := Finset.sum_le_sum fun i hi =>
        log_one_add_le_two_sqrt _ (mul_nonneg (mul_nonneg (mul_nonneg hc.le (hω i)) (hΔ i)) (hℒ i))
      _ ≤ ∑ i ∈ s, 2*(Real.sqrt (c*L)*(Real.sqrt (ω i)*Real.sqrt (Δ i))) := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hh : c*ω i*Δ i*ℒ i ≤ c*L*(ω i*Δ i) := by
          nlinarith [mul_le_mul_of_nonneg_left (hℒL i hi) (mul_nonneg (mul_nonneg hc.le (hω i)) (hΔ i))]
        have hh' := Real.sqrt_le_sqrt hh
        rw [Real.sqrt_mul (mul_nonneg hc.le hL),Real.sqrt_mul (hω i)] at hh'
        exact hh'
      _ = _ := by dsimp [S]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring
  have htail' : (4*c*A)*(∑ i ∈ s, Δ i) ≤ ε^2 := by
    simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0<4*c*A)).1 htail
  have hbudget' := mul_le_mul_of_nonneg_right hbudget hΔsum
  have hsquare : (2*Real.sqrt (c*L)*S)^2 ≤ (ε*L)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hc.le hL)]
    have hm := mul_le_mul_of_nonneg_left hSsq (show 0≤4*c*L by positivity)
    have hm' := mul_le_mul_of_nonneg_left hbudget' (show 0≤4*c*L by positivity)
    have ht := mul_le_mul_of_nonneg_right htail' (sq_nonneg L)
    nlinarith
  have hright : 2*Real.sqrt (c*L)*S ≤ ε*L := by
    nlinarith [mul_nonneg hε hL, mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (Real.sqrt_nonneg (c*L))) hS]
  exact hlog.trans hright

theorem summable_nonnegative_small_tail (Δ : ℕ → ℝ) (hΔ : ∀ n, 0 ≤ Δ n)
    (hsum : Summable Δ) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ s : Finset ℕ, (∀ j ∈ s, N ≤ j) → ∑ j ∈ s, Δ j ≤ η := by
  classical
  have he : ∀ᶠ N in atTop, (∑' j : ℕ, Δ (j+N)) < η :=
    (tendsto_sum_nat_add Δ).eventually (eventually_lt_nhds hη)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨N,fun s hs => ?_⟩
  let t := s.image (fun j => j-N)
  have hshift : Summable (fun j => Δ (j+N)) := (summable_nat_add_iff N).2 hsum
  have hinj : Set.InjOn (fun j => j-N) s := by
    intro i hi j hj hij
    have hiN := hs i hi
    have hjN := hs j hj
    change i-N = j-N at hij
    omega
  have heq : (∑ j ∈ t, Δ (j+N)) = ∑ j ∈ s, Δ j := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.sub_add_cancel (hs j hj)]
  rw [← heq]
  exact (hshift.sum_le_tsum t (fun j _ => hΔ (j+N))).trans (hN N le_rfl).le

theorem summable_small_tail_product (ω Δ ℒ : ℕ → ℝ) (c A ε : ℝ)
    (hc : 0<c) (hA : 0<A) (hε : 0<ε)
    (hω : ∀ j, 0≤ω j) (hΔ : ∀ j, 0≤Δ j) (hℒ : ∀ j, 0≤ℒ j)
    (hmono : Monotone ℒ) (hsum : Summable Δ)
    (hbudget : ∀ n, ∑ j ∈ Finset.range n, ω j ≤ A*ℒ n) :
    ∃ N : ℕ, ∀ i n : ℕ, N ≤ i →
      (∏ j ∈ Finset.Ico i n, (1+c*ω j*Δ j*ℒ j)) ≤ Real.exp (ε*ℒ n) := by
  obtain ⟨N,hN⟩ := summable_nonnegative_small_tail Δ hΔ hsum (ε^2/(4*c*A)) (by positivity)
  refine ⟨N,fun i n hi => ?_⟩
  apply finite_product_from_log_sum (Finset.Ico i n) (fun j => c*ω j*Δ j*ℒ j)
    (fun j hj => mul_nonneg (mul_nonneg (mul_nonneg hc.le (hω j)) (hΔ j)) (hℒ j))
  apply log_sum_from_moment_budget (Finset.Ico i n) ω Δ ℒ c A (ℒ n) ε hc hA (hℒ n)
    hε.le hω hΔ hℒ (fun j hj => hmono (Finset.mem_Ico.mp hj).2.le)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
      (fun j hj hjs => hω j)).trans (hbudget n)
  · exact hN (Finset.Ico i n) (fun j hj => hi.trans (Finset.mem_Ico.mp hj).1)

theorem product_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  have h := Finset.prod_le_prod (s := s) (f := fun _ => (1:ℝ))
    (g := f) (fun _ _ => zero_le_one) hf
  simpa only [Finset.prod_const_one] using h

theorem product_subset_bound {ι : Type*} (s t : Finset ι) (f : ι → ℝ)
    (hst : s ⊆ t) (hf : ∀ i ∈ t, 1 ≤ f i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ t, f i := by
  classical
  have hp : 0 ≤ ∏ i ∈ s, f i := (zero_le_one.trans (product_one_le s f (fun i hi => hf i (hst hi))))
  have ht : 1 ≤ ∏ i ∈ t\s, f i := product_one_le _ _ (fun i hi => hf i (Finset.mem_sdiff.mp hi).1)
  have heq : (∏ i ∈ t, f i) = (∏ i ∈ s, f i)*(∏ i ∈ t\s, f i) := by
    rw [←Finset.prod_union Finset.disjoint_sdiff,Finset.union_sdiff_of_subset hst]
  rw [heq]
  nlinarith

theorem uniform_interval_product_bound (ω Δ ℒ : ℕ → ℝ) (c A ε : ℝ)
    (hc : 0<c) (hA : 0<A) (hε : 0<ε)
    (hω : ∀ j, 0≤ω j) (hΔ : ∀ j, 0≤Δ j) (hℒ : ∀ j, 0≤ℒ j)
    (hmono : Monotone ℒ) (hsum : Summable Δ)
    (hbudget : ∀ n, ∑ j ∈ Finset.range n, ω j ≤ A*ℒ n) :
    ∃ C : ℝ, 0<C ∧ ∀ i n : ℕ,
      (∏ j ∈ Finset.Ico i n, (1+c*ω j*Δ j*ℒ j)) ≤ C*Real.exp (ε*ℒ n) := by
  obtain ⟨N,hN⟩ := summable_small_tail_product ω Δ ℒ c A ε hc hA hε hω hΔ hℒ hmono hsum hbudget
  let f := fun j => 1+c*ω j*Δ j*ℒ j
  have hf : ∀ j,1≤f j := fun j => le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (mul_nonneg hc.le (hω j)) (hΔ j)) (hℒ j))
  let C := ∏ j ∈ Finset.range N, f j
  have hC : 1≤C := product_one_le _ _ (fun j _ => hf j)
  refine ⟨C,lt_of_lt_of_le zero_lt_one hC,fun i n => ?_⟩
  have hinterval : (∏ j ∈ Finset.Ico i n,f j) ≤ ∏ j ∈ Finset.range n,f j :=
    product_subset_bound _ _ f (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
      (fun j _ => hf j)
  apply hinterval.trans
  by_cases hNn : N≤n
  · rw [←Finset.prod_range_mul_prod_Ico f hNn]
    exact mul_le_mul_of_nonneg_left (hN N n le_rfl) (zero_le_one.trans hC)
  · have hsmall := product_subset_bound (Finset.range n) (Finset.range N) f
      (Finset.range_mono (le_of_not_ge hNn)) (fun j _ => hf j)
    have hexp : 1≤Real.exp (ε*ℒ n) := Real.one_le_exp (mul_nonneg hε.le (hℒ n))
    exact hsmall.trans (by nlinarith)

theorem geometric_recursion_product_bound (E a F : ℕ → ℝ) (ρ B : ℝ)
    (hρ0 : 0≤ρ) (hρ1 : ρ<1) (hE0 : 0≤E 0) (hB : 0≤B)
    (ha : ∀ j,0≤a j)
    (hrec : ∀ j,E (j+1)≤ρ*(1+a j)*E j+F j) (n : ℕ)
    (hF : ∀ j<n,F j≤B) :
    E n≤(E 0+B/(1-ρ))*(∏ j ∈ Finset.range n,(1+a j)) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.prod_empty,mul_one]
    exact le_add_of_nonneg_right (div_nonneg hB (by linarith))
  | succ n ih =>
    have hn := ih (fun j hj => hF j (Nat.lt.step hj))
    have hp : 1≤∏ j ∈ Finset.range (n+1),(1+a j) :=
      product_one_le _ _ (fun j _ => le_add_of_nonneg_right (ha j))
    have hV : 0≤E 0+B/(1-ρ) := add_nonneg hE0 (div_nonneg hB (by linarith))
    have hmul := mul_le_mul_of_nonneg_left hn (mul_nonneg hρ0 (by linarith [ha n] : 0≤1+a n))
    have hVB : B≤(1-ρ)*(E 0+B/(1-ρ)) := by
      have hid : (1-ρ)*(B/(1-ρ))=B := by
        field_simp [show (1-ρ)≠0 by linarith]
      nlinarith [mul_nonneg (show 0≤1-ρ by linarith) hE0]
    have hVBp := mul_le_mul_of_nonneg_left hp
      (mul_nonneg (show 0≤1-ρ by linarith) hV)
    have hf := hF n (Nat.lt_succ_self n)
    have hr := hrec n
    rw [Finset.prod_range_succ] at hp hVBp ⊢
    nlinarith

theorem state_bound_from_summable_feedback (E ω Δ ℒ F : ℕ → ℝ) (ρ c A ε : ℝ)
    (hρ0 : 0<ρ) (hρ1 : ρ<1) (hc : 0<c) (hA : 0<A) (hε : 0<ε)
    (hE0 : 0≤E 0) (hω : ∀ j,0≤ω j) (hΔ : ∀ j,0≤Δ j) (hℒ : ∀ j,0≤ℒ j)
    (hmono : Monotone ℒ) (hsum : Summable Δ)
    (hbudget : ∀ n,∑ j ∈ Finset.range n,ω j≤A*ℒ n)
    (hrec : ∀ j,E (j+1)≤(ρ+c*ω j*Δ j*ℒ j)*E j+F j) :
    ∃ C : ℝ,0<C ∧ ∀ (n : ℕ) (B : ℝ),0≤B → (∀ j<n,F j≤B) →
      E n≤C*Real.exp (ε*ℒ n)*(E 0+B/(1-ρ)) := by
  obtain ⟨C,hC,hprod⟩ := uniform_interval_product_bound ω Δ ℒ (c/ρ) A ε
    (div_pos hc hρ0) hA hε hω hΔ hℒ hmono hsum hbudget
  refine ⟨C,hC,fun n B hB hF => ?_⟩
  have hrec' : ∀ j,E (j+1)≤ρ*(1+(c/ρ)*ω j*Δ j*ℒ j)*E j+F j := by
    intro j
    convert hrec j using 1 <;> field_simp <;> ring
  have he := geometric_recursion_product_bound E (fun j => (c/ρ)*ω j*Δ j*ℒ j) F ρ B
    hρ0.le hρ1 hE0 hB
    (fun j => mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hc.le hρ0.le) (hω j)) (hΔ j)) (hℒ j))
    hrec' n hF
  have hp := hprod 0 n
  rw [Nat.Ico_zero_eq_range] at hp
  have hV : 0≤E 0+B/(1-ρ) := add_nonneg hE0 (div_nonneg hB (by linarith))
  exact he.trans (by nlinarith [mul_le_mul_of_nonneg_right hp hV])

theorem power_bootstrap (X T W C D γ ε : ℝ)
    (hX : 0≤X) (hT : 1≤T) (hW : 1≤W) (hC : 0≤C) (hD : 1≤D)
    (hγ : 0≤γ) (hε : 0≤ε) (hε1 : ε<1)
    (hbound : X≤C*W^ε*T^γ) (henergy : W≤D*T*(1+X)) :
    X≤((1+C)*D^ε)^((1-ε)⁻¹)*T^((γ+ε)/(1-ε)) := by
  let Y : ℝ := 1+X
  have hY : 1≤Y := by dsimp [Y];linarith
  have hYpos : 0<Y := lt_of_lt_of_le zero_lt_one hY
  have hTpos : 0<T := lt_of_lt_of_le zero_lt_one hT
  have hDpos : 0<D := lt_of_lt_of_le zero_lt_one hD
  have hbase : 1≤W^ε*T^γ := by
    nlinarith [Real.one_le_rpow hW hε,Real.one_le_rpow hT hγ]
  have hYbound : Y≤(1+C)*W^ε*T^γ := by dsimp [Y];nlinarith
  have hWpow := Real.rpow_le_rpow (zero_le_one.trans hW) henergy hε
  change W^ε≤(D*T*Y)^ε at hWpow
  rw [Real.mul_rpow (mul_nonneg hDpos.le hTpos.le) hYpos.le,
    Real.mul_rpow hDpos.le hTpos.le] at hWpow
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hWpow (show 0≤1+C by linarith))
    (Real.rpow_nonneg hTpos.le γ)
  have hcombined : Y≤((1+C)*D^ε)*T^(γ+ε)*Y^ε := by
    rw [Real.rpow_add hTpos]
    nlinarith [hYbound.trans hm]
  have hpower : Y^(1-ε)≤((1+C)*D^ε)*T^(γ+ε) := by
    rw [Real.rpow_sub hYpos,Real.rpow_one]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hYpos ε)).2
    exact hcombined
  have hK : 0≤(1+C)*D^ε := mul_nonneg (by linarith) (Real.rpow_nonneg hDpos.le _)
  have hh := (Real.le_rpow_inv_iff_of_pos hYpos.le
    (mul_nonneg hK (Real.rpow_nonneg hTpos.le _)) (show 0<1-ε by linarith)).2 hpower
  rw [Real.mul_rpow hK (Real.rpow_nonneg hTpos.le _),←Real.rpow_mul hTpos.le,
    ←div_eq_mul_inv] at hh
  exact (show X≤Y by dsimp [Y];linarith).trans hh

theorem regressor_bound_from_state {d : ℕ} (φ : ℕ → Vec d) (E ω Δ W : ℕ → ℝ)
    (ρ c A K γ : ℝ) (hρ0 : 0<ρ) (hρ1 : ρ<1) (hc : 0<c) (hA : 0<A) (hK : 0<K)
    (hγ : 0≤γ) (hE0 : 0≤E 0) (hω : ∀ n,0≤ω n) (hΔ : ∀ n,0≤Δ n)
    (hW : ∀ n,Real.exp 1≤W n) (hWmono : Monotone W) (hsum : Summable Δ)
    (hbudget : ∀ n,∑ j ∈ Finset.range n,ω j≤A*Real.log (W n))
    (hrec : ∀ n,E (n+1)≤(ρ+c*ω n*Δ n*Real.log (W n))*E n+
      K*(1+(n:ℝ))^γ*Real.log (W n))
    (hreg : ∀ n,coordinateSquare (φ n)≤K*Real.log (W n)*E n+K*(1+(n:ℝ))^γ)
    (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ n,coordinateSquare (φ n)≤C*(W n)^ε*(1+(n:ℝ))^γ := by
  let ℒ := fun n => Real.log (W n)
  have hWpos : ∀ n,0<W n := fun n => (Real.exp_pos 1).trans_le (hW n)
  have hWone : ∀ n,1≤W n := fun n => (Real.one_le_exp (by norm_num)).trans (hW n)
  have hℒone : ∀ n,1≤ℒ n := fun n => by
    simpa only [ℒ,Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (hW n)
  have hℒ : ∀ n,0≤ℒ n := fun n => zero_le_one.trans (hℒone n)
  have hmono : Monotone ℒ := fun i j hij => Real.log_le_log (hWpos i) (hWmono hij)
  obtain ⟨P,hP,hstate⟩ := state_bound_from_summable_feedback E ω Δ ℒ
    (fun n => K*(1+(n:ℝ))^γ*ℒ n) ρ c A (ε/2) hρ0 hρ1 hc hA (by positivity)
    hE0 hω hΔ hℒ hmono hsum hbudget hrec
  let Q := E 0+K/(1-ρ)
  have hQ : 0<Q := add_pos_of_nonneg_of_pos hE0 (div_pos hK (by linarith))
  let D := P*Q
  have hD : 0<D := mul_pos hP hQ
  let a := ε/4
  have ha : 0<a := by dsimp [a];positivity
  let C := K*D/a^2+K
  have hC : 0<C := add_pos (div_pos (mul_pos hK hD) (sq_pos_of_pos ha)) hK
  refine ⟨C,hC,fun n => ?_⟩
  let T := (1+(n:ℝ))^γ
  have hT : 1≤T := Real.one_le_rpow (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith) hγ
  have hT0 : 0≤T := zero_le_one.trans hT
  have hB : 0≤K*T*ℒ n := mul_nonneg (mul_nonneg hK.le hT0) (hℒ n)
  have hforce : ∀ j<n,K*(1+(j:ℝ))^γ*ℒ j≤K*T*ℒ n := by
    intro j hj
    have ht : (1+(j:ℝ))^γ≤T := Real.rpow_le_rpow (by positivity)
      (by
        have hh : (j:ℝ)≤(n:ℝ) := by exact_mod_cast hj.le
        linarith) hγ
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht hK.le) (hmono hj.le)
      (hℒ j) (mul_nonneg hK.le hT0)
  have hs := hstate n (K*T*ℒ n) hB hforce
  have hexp : Real.exp ((ε/2)*ℒ n)=(W n)^(ε/2) := by
    rw [Real.rpow_def_of_pos (hWpos n)];congr 1;dsimp [ℒ];ring
  rw [hexp] at hs
  have hQbound : E 0+(K*T*ℒ n)/(1-ρ)≤Q*T*ℒ n := by
    have ht : 1≤T*ℒ n := by nlinarith [hℒone n]
    dsimp [Q]
    have he := mul_le_mul_of_nonneg_left ht hE0
    have heq : (K*T*ℒ n)/(1-ρ)=(K/(1-ρ))*T*ℒ n := by ring
    rw [heq]
    nlinarith
  have hE : E n≤D*(W n)^(ε/2)*T*ℒ n := by
    have hh := mul_le_mul_of_nonneg_left hQbound
      (mul_nonneg hP.le (Real.rpow_nonneg (hWpos n).le (ε/2)))
    dsimp [D]
    nlinarith [hs.trans hh]
  have hlog := Real.log_le_rpow_div (hWpos n).le ha
  have hlog' : ℒ n*a≤(W n)^a := (le_div_iff₀ ha).1 hlog
  have hlogsq := pow_le_pow_left₀ (mul_nonneg (hℒ n) ha.le) hlog' 2
  have hpow : ((W n)^a)^2=(W n)^(ε/2) := by
    rw [←Real.rpow_mul_natCast (hWpos n).le]
    congr 1
    dsimp [a];ring
  rw [mul_pow,hpow] at hlogsq
  have hlogbound : (ℒ n)^2≤(W n)^(ε/2)/a^2 := (le_div_iff₀ (sq_pos_of_pos ha)).2 hlogsq
  have hlogmul := mul_le_mul_of_nonneg_left hlogbound
    (mul_nonneg (mul_nonneg (mul_nonneg hK.le hD.le)
      (Real.rpow_nonneg (hWpos n).le (ε/2))) hT0)
  have hregE := (hreg n).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hE (mul_nonneg hK.le (hℒ n))) (K*T))
  have hw : (W n)^(ε/2)*(W n)^(ε/2)=(W n)^ε := by
    rw [←Real.rpow_add (hWpos n)];congr 1;ring
  have hWpow : 1≤(W n)^ε := Real.one_le_rpow (hWone n) hε.le
  have hforce' : K*T≤K*(W n)^ε*T := by
    simpa only [mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using
      mul_le_mul_of_nonneg_right hWpow (mul_nonneg hK.le hT0)
  have heq : K*D*(W n)^(ε/2)*T*((W n)^(ε/2)/a^2)=
      (K*D/a^2)*(W n)^ε*T := by rw [show K*D*(W n)^(ε/2)*T*((W n)^(ε/2)/a^2)=
        (K*D/a^2)*((W n)^(ε/2)*(W n)^(ε/2))*T by ring,hw]
  rw [heq] at hlogmul
  change coordinateSquare (φ n)≤C*(W n)^ε*T
  dsimp [C]
  nlinarith

noncomputable def growthEnvelope {d : ℕ} (φ : ℕ → Vec d) (n : ℕ) : ℝ :=
  Real.exp 1+(n:ℝ)+regressorEnergy φ (n+1)

theorem growth_envelope_monotone {d : ℕ} (φ : ℕ → Vec d) : Monotone (growthEnvelope φ) := by
  intro i j hij
  have hn : (i:ℝ)≤(j:ℝ) := by exact_mod_cast hij
  have hr := regressor_energy_monotone φ (Nat.succ_le_succ hij)
  dsimp [growthEnvelope]
  linarith

theorem growth_envelope_upper {d : ℕ} (φ : ℕ → Vec d) (n : ℕ) :
    growthEnvelope φ n≤(Real.exp 1+2)*(1+(n:ℝ))*(1+prefixSquareMax φ (n+1)) := by
  have hX := prefix_max_nonnegative φ (n+1)
  have hn : (0:ℝ)≤(n:ℝ) := Nat.cast_nonneg n
  have hs : (∑ j ∈ Finset.range (n+1),coordinateSquare (φ j))≤
      ((n:ℝ)+1)*prefixSquareMax φ (n+1) := by
    calc
      _≤∑ j ∈ Finset.range (n+1),prefixSquareMax φ (n+1) :=
        Finset.sum_le_sum fun j hj => coordinate_le_prefix_max φ (n+1) j (Finset.mem_range.mp hj)
      _=_ := by simp
  dsimp [growthEnvelope,regressorEnergy]
  nlinarith [Real.exp_pos 1,mul_nonneg hn hX]

theorem sublinear_growth_from_state {d : ℕ} (φ : ℕ → Vec d) (E ω Δ : ℕ → ℝ)
    (ρ c A K γ : ℝ) (hρ0 : 0<ρ) (hρ1 : ρ<1) (hc : 0<c) (hA : 0<A) (hK : 0<K)
    (hγ : 0≤γ) (hγ1 : γ<1) (hE0 : 0≤E 0) (hω : ∀ n,0≤ω n) (hΔ : ∀ n,0≤Δ n)
    (hsum : Summable Δ)
    (hbudget : ∀ n,∑ j ∈ Finset.range n,ω j≤A*Real.log (growthEnvelope φ n))
    (hrec : ∀ n,E (n+1)≤(ρ+c*ω n*Δ n*Real.log (growthEnvelope φ n))*E n+
      K*(1+(n:ℝ))^γ*Real.log (growthEnvelope φ n))
    (hreg : ∀ n,coordinateSquare (φ n)≤K*Real.log (growthEnvelope φ n)*E n+K*(1+(n:ℝ))^γ) :
    ∃ a : ℝ,0≤a ∧ a<1 ∧ prefixSquareMax φ =O[atTop] (fun n : ℕ => (n:ℝ)^a) := by
  let W := growthEnvelope φ
  have hW : ∀ n,Real.exp 1≤W n := by
    intro n
    have hr : 0≤regressorEnergy φ (n+1) := add_nonneg zero_le_one
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    dsimp [W,growthEnvelope]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hWpos : ∀ n,0<W n := fun n => (Real.exp_pos 1).trans_le (hW n)
  have hWone : ∀ n,1≤W n := fun n => (Real.one_le_exp (by norm_num)).trans (hW n)
  let ε := (1-γ)/4
  have hε : 0<ε := by dsimp [ε];linarith
  have hε1 : ε<1 := by dsimp [ε];linarith
  obtain ⟨C,hC,hpoint⟩ := regressor_bound_from_state φ E ω Δ W ρ c A K γ
    hρ0 hρ1 hc hA hK hγ hE0 hω hΔ hW (growth_envelope_monotone φ) hsum hbudget hrec hreg ε hε
  have hprefix (n : ℕ) : prefixSquareMax φ (n+1)≤C*(W n)^ε*(1+(n:ℝ))^γ := by
    apply (prefix_max_le_iff φ (n+1) _).2
    refine ⟨mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (hWpos n).le ε))
      (Real.rpow_nonneg (by positivity) γ),fun j hj => ?_⟩
    have hjn : j≤n := Nat.le_of_lt_succ hj
    have hw := Real.rpow_le_rpow (hWpos j).le (growth_envelope_monotone φ hjn) hε.le
    have ht := Real.rpow_le_rpow (show (0:ℝ)≤1+(j:ℝ) by positivity)
      (show (1+(j:ℝ))≤1+(n:ℝ) by
        have hh : (j:ℝ)≤(n:ℝ) := by exact_mod_cast hjn
        linarith) hγ
    exact (hpoint j).trans (mul_le_mul (mul_le_mul_of_nonneg_left hw hC.le) ht
      (Real.rpow_nonneg (by positivity) γ) (mul_nonneg hC.le (Real.rpow_nonneg (hWpos n).le ε)))
  let a := (γ+ε)/(1-ε)
  have ha : 0≤a := div_nonneg (by linarith) (by linarith)
  have ha1 : a<1 := by
    apply (div_lt_one (by linarith : 0<1-ε)).2
    dsimp [ε]
    linarith
  let D := ((1+C)*(Real.exp 1+2)^ε)^((1-ε)⁻¹)
  have hD : 0≤D := Real.rpow_nonneg (by positivity) _
  have hpow (n : ℕ) : prefixSquareMax φ (n+1)≤D*(1+(n:ℝ))^a := by
    exact power_bootstrap _ _ _ C (Real.exp 1+2) γ ε
      (prefix_max_nonnegative φ (n+1)) (by have hh := Nat.cast_nonneg (α := ℝ) n;linarith)
      (hWone n) hC.le (by linarith [Real.exp_pos 1]) hγ hε.le hε1 (hprefix n)
      (growth_envelope_upper φ n)
  refine ⟨a,ha,ha1,IsBigO.of_bound (D*2^a) ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hnpos : (0:ℝ)<(n:ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hshift : (1+(n:ℝ))^a≤(2*(n:ℝ))^a :=
    Real.rpow_le_rpow (by positivity) (by linarith) ha
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hnpos.le] at hshift
  have hstep : prefixSquareMax φ n≤prefixSquareMax φ (n+1) := le_max_left _ _
  rw [Real.norm_of_nonneg (prefix_max_nonnegative φ n),
    Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le a)]
  exact (hstep.trans (hpow n)).trans (by nlinarith [mul_le_mul_of_nonneg_left hshift hD])

end Paper002.Moment.GrowthProduct
