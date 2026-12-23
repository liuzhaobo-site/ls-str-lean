import TAC.BlockJoin8
import Paper.IdealScoreMoment
namespace TAC.Blocks
open Real GramCov.AuxiliaryScore MeasureTheory ProbabilityTheory Filter Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory
set_option maxHeartbeats 1000000
variable {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

-- main.tex 404–410. Retain the known part of the test score.
theorem known_square (G : MeasurableSpace Ω) (hG : G ≤ m)
    (x y : Ω → ℝ) (hx : Measurable[G] x) (hi : MemLp x 2 μ) (hj : MemLp y 2 μ)
    (hz : μ[y | G] =ᵐ[μ] fun _ => 0) :
    μ[fun ω => (x ω+y ω)^2 | G] =ᵐ[μ] fun ω => x ω^2 + μ[fun a => y a^2 | G] ω := by
  have hp := hi.integrable_mul hj
  have he := condExp_mul_of_stronglyMeasurable_left hx.stronglyMeasurable hp
    (hj.integrable (by norm_num))
  have hh : μ[x*y|G] =ᵐ[μ] fun _ => 0 := by
    filter_upwards [hz,he] with ω h0 h1
    simpa only [Pi.mul_apply,h0,mul_zero] using h1
  rw [show (fun ω => (x ω+y ω)^2) = ((fun ω => x ω^2)+x*y)+(x*y+(fun ω => y ω^2)) by
    ext ω; simp only [Pi.add_apply,Pi.mul_apply]; ring]
  filter_upwards [condExp_add (hi.integrable_sq.add hp) (hp.add hj.integrable_sq) G,
    condExp_add hi.integrable_sq hp G,condExp_add hp hj.integrable_sq G,hh] with ω h1 h2 h3 h4
  rw [h1,Pi.add_apply,h2,h3,Pi.add_apply,Pi.add_apply,h4,
    condExp_of_stronglyMeasurable hG (hx.pow_const 2).stronglyMeasurable hi.integrable_sq,
    add_zero,zero_add]

-- main.tex 400–414. Restart at n, w i denotes w_(n+i+1). The first known
-- coefficient r 0 includes w_n, X includes the prior and all earlier products.
theorem test_square (F : Filtration ℕ m) (w r : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hw : ∀ i, Measurable[F (i+1)] (w i)) (hw2 : ∀ i, MemLp (w i) 2 μ)
    (hr : ∀ i, Measurable[F 0] (r i)) (hr2 : ∀ i, MemLp (r i) 2 μ)
    (hx : Measurable[F 0] X) (hx2 : MemLp X 2 μ)
    (hm : ∀ i, μ[w i|F i] =ᵐ[μ] fun _ => 0)
    (v : ℝ) (hv : ∀ i, μ[fun ω => w i ω*w i ω | F i] =ᵐ[μ] fun _ => v)
    (N : ℕ) :
    μ[fun ω => (X ω + ∑ i ∈ Finset.range N,
      (r i ω + if i = 0 then 0 else w (i-1) ω)*w i ω)^2 | F 0] =ᵐ[μ]
      fun ω => X ω^2 + v * ∑ i ∈ Finset.range N, (r i ω^2 + if i = 0 then 0 else v) := by
  let a := fun i ω => r i ω + if i = 0 then 0 else w (i-1) ω
  have ha (i) : Measurable[F i] (a i) := by
    cases i with
    | zero => simpa [a] using hr 0
    | succ j => simpa [a] using ((hr (j+1)).mono (F.mono (Nat.zero_le (j+1))) le_rfl).add (hw j)
  have ha2 (i) : MemLp (a i) 2 μ := by
    cases i with
    | zero => simpa [a] using hr2 0
    | succ j => simpa [a,Pi.add_def] using (hr2 (j+1)).add (hw2 j)
  let d := fun i ω => a i ω*w i ω
  have hd2 (i) : MemLp (d i) 2 μ := predictable_noise_product_L2 _ μ (F.le i) _ _ (ha i)
    ((hw i).mono (F.le _) le_rfl) (ha2 i) (hw2 i) v (by simpa [pow_two] using hv i)
  have tower (i) (f : Ω → ℝ) (c : ℝ) (h : μ[f|F i] =ᵐ[μ] fun _ => c) :
      μ[f|F 0] =ᵐ[μ] fun _ => c :=
    (condExp_condExp_of_le (F.mono (Nat.zero_le i)) (F.le i)).symm.trans
      ((condExp_congr_ae h).trans (EventuallyEq.of_eq (condExp_const (F.le 0) c)))
  have hz (i) : μ[d i | F 0] =ᵐ[μ] fun _ => 0 := by
    apply tower i
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (ha i).stronglyMeasurable
      ((hd2 i).integrable (by norm_num)) ((hw2 i).integrable (by norm_num)),hm i] with ω hh h
    simpa only [Pi.mul_apply,h,mul_zero] using hh
  have hs (i) : μ[fun ω => a i ω^2 | F 0] =ᵐ[μ]
      fun ω => r i ω^2 + if i = 0 then 0 else v := by
    cases i with
    | zero =>
      simp only [a,if_true,add_zero]
      exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (F.le 0)
        ((hr 0).pow_const 2).stronglyMeasurable (hr2 0).integrable_sq)
    | succ j =>
      simp only [a,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
      filter_upwards [known_square μ _ (F.le 0) _ _ (hr (j+1)) (hr2 (j+1)) (hw2 j)
        (tower j _ 0 (hm j)), tower j _ v (hv j)] with ω hu hu'
      simpa only [pow_two,hu'] using hu
  let S := fun ω => ∑ i ∈ Finset.range N, d i ω
  have hs2 : MemLp S 2 μ := memLp_finset_sum _ (fun i _ => hd2 i)
  have h0 : μ[S | F 0] =ᵐ[μ] fun _ => 0 := by
    rw [show S = ∑ i ∈ Finset.range N, d i by ext; simp [S]]
    filter_upwards [condExp_finset_sum (s:=Finset.range N) (f:=d)
      (fun i _ => (hd2 i).integrable (by norm_num)) (F 0),ae_all_iff.mpr hz] with ω he hh
    rw [he,Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => hh i
  have hsq := predictable_square_isometry μ F a w (fun i => (ha i).stronglyMeasurable) ha2
    (fun i => (hw i).stronglyMeasurable) hw2 hm v hv N
  let f := fun i ω => a i ω^2
  change μ[fun ω => S ω^2|F 0] =ᵐ[μ] fun ω => v*μ[fun ω => ∑ i ∈ Finset.range N, f i ω|F 0] ω at hsq
  rw [show (fun ω => ∑ i ∈ Finset.range N, f i ω) = ∑ i ∈ Finset.range N, f i by ext; simp] at hsq
  refine (known_square μ _ (F.le 0) X S hx hx2 hs2 h0).trans ?_
  filter_upwards [hsq,condExp_finset_sum (s:=Finset.range N) (f:=f)
    (fun i _ => (ha2 i).integrable_sq) (F 0),ae_all_iff.mpr hs] with ω he he' hh
  rw [he,he',Finset.sum_apply]
  exact congrArg (fun x => X ω^2 + v*x) (Finset.sum_congr rfl fun i _ => hh i)

-- main.tex 404–410. Bound the high moment of the very same scalar score.
theorem test_power (F : Filtration ℕ m) (w r : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hw : ∀ i, Measurable[F (i+1)] (w i))
    (hr : ∀ i, Measurable[F 0] (r i)) (hx : Measurable[F 0] X)
    (hm : ∀ i, μ[w i|F i] =ᵐ[μ] fun _ => 0)
    (p v K : ℝ) (hp : 2<p) (hv : 0≤v) (hK : 0≤K)
    (hsecond : ∀ j, positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal (w j ω^2)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal v)
    (hhigh : ∀ j, positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal (|w j ω|^p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal K) (N : ℕ) :
    positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal
      (|X ω + ∑ i ∈ Finset.range N, (r i ω + if i = 0 then 0 else w (i-1) ω)*w i ω|^p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (2^p*(|X ω|^p + 2^p*(
        maximalConstant p v K*(∑ j ∈ Finset.range N,r j ω^2)^(p/2) +
        (2 * taylorConstant p * ((1+2*taylorConstant p) ^ (p-2)+1)) *
        (K*K) * ((N : ℝ)+1) ^ (p/2)))) := by
  let A := fun ω => ∑ i ∈ Finset.range N, r i ω*w i ω
  let B := fun ω => ∑ i ∈ Finset.range N, (if i=0 then 0 else w (i-1) ω)*w i ω
  have hA : Measurable A := Finset.measurable_sum _ fun i _ =>
    ((hr i).mono (F.le _) le_rfl).mul ((hw i).mono (F.le _) le_rfl)
  have hB : Measurable B := by
    apply Finset.measurable_sum
    intro i _
    apply Measurable.mul _ ((hw i).mono (F.le _) le_rfl)
    by_cases hi : i = 0
    · simp [hi]
    · simpa [hi] using ((hw (i-1)).mono (F.le _) le_rfl)
  have hR := reference_score_power_moment μ F r hr w hw hm p v K hp hv hK hsecond hhigh N
  have hD := adjacent_power μ F w hw hm p K hp hK hhigh N
  have ht := taylor_constant_pos p hp
  have hu := maximal_constant_pos hp hv hK
  have hs := conditional_add_power_bound _ μ (F.le 0) A B _ _ hA hB p (by linarith)
    (fun _ => mul_nonneg hu.le (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _))
    (fun _ => by positivity) hR hD
  have hX : positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|X ω|^p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (|X ω|^p) := by
    have h := ((continuous_abs.measurable.comp hx).pow_const p).ennreal_ofReal
    exact positive_moment_le_of_integrals _ μ (F.le 0) _ _ (h.mono (F.le _) le_rfl) h
      (fun _ _ => le_rfl)
  have he (ω : Ω) : (∑ i ∈ Finset.range N, (r i ω + if i = 0 then 0 else w (i-1) ω)*w i ω)
      = A ω+B ω := by simp only [A,B,add_mul,Finset.sum_add_distrib]
  simp_rw [he]
  apply conditional_add_power_bound _ μ (F.le 0) X (fun ω => A ω+B ω) _ _
    (hx.mono (F.le _) le_rfl) (hA.add hB) p (by linarith) (fun _ => by positivity) _ hX hs
  intro ω
  have : 0 ≤ ∑ j ∈ Finset.range N,r j ω^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  positivity

-- main.tex 409–414. One constant independent of the past, t and the block.
theorem test_compare (p v C D : ℝ) (hp : 2 < p) (hv : 0 < v) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (N : ℕ) (hn : 2 ≤ N) (r : ℕ → ℝ) (x : ℝ) :
    let V := x^2 + v * ∑ i ∈ Finset.range N, (r i^2 + if i = 0 then 0 else v)
    v^2*((N:ℝ)-1) ≤ V ∧
    2^p*(|x|^p + 2^p*(C*(∑ i ∈ Finset.range N,r i^2)^(p/2) + D*((N:ℝ)+1)^(p/2))) ≤
      2^p*(1 + 2^p*(C*(1/v)^(p/2)+D*(3/v^2)^(p/2))) * V^(p/2) := by
  intro V
  let A := ∑ i ∈ Finset.range N,r i^2
  have ha : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN : 2 ≤ (N:ℝ) := by exact_mod_cast hn
  have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have he : V = x^2 + v*A + v^2*((N:ℝ)-1) := by
    unfold V
    rw [Finset.sum_add_distrib]
    have hi : (∑ i ∈ Finset.range N, (if i = 0 then 0 else v)) = (N:ℝ)*v-v := by
      simp_rw [show ∀ i : ℕ, (if i = 0 then 0 else v) = v - (if i=0 then v else 0) by
        intro i; split <;> simp]
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_ite_eq',if_pos h0]
    rw [hi]
    unfold A
    ring
  have h1 : v^2*((N:ℝ)-1) ≤ V := by rw [he]; exact le_add_of_nonneg_left (by positivity)
  have h2 : 0 ≤ v^2*((N:ℝ)-1) := mul_nonneg (sq_nonneg _) (by linarith)
  have h3 : x^2 ≤ V := by
    rw [he]; exact (le_add_of_nonneg_right (mul_nonneg hv.le ha)).trans
      (le_add_of_nonneg_right h2)
  have h4 : A ≤ (1/v)*V := by
    rw [one_div,le_inv_mul_iff₀ hv,he]
    exact (le_add_of_nonneg_left (sq_nonneg x)).trans (le_add_of_nonneg_right h2)
  have h5 : (N:ℝ)+1 ≤ (3/v^2)*V := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith only [h1,mul_le_mul_of_nonneg_left hN (sq_nonneg v)]
  have ht : 0 ≤ p/2 := by linarith
  have h6 := Real.rpow_le_rpow ha h4 ht
  have h7 := Real.rpow_le_rpow (by positivity) h5 ht
  rw [Real.mul_rpow (by positivity) (h2.trans h1)] at h6 h7
  refine ⟨h1,?_⟩
  calc
    _ ≤ 2^p*(V^(p/2) + 2^p*(C*((1/v)^(p/2)*V^(p/2)) + D*((3/v^2)^(p/2)*V^(p/2)))) := by
      rw [← square_half_power x p]
      exact mul_le_mul_of_nonneg_left (add_le_add (Real.rpow_le_rpow (sq_nonneg _) h3 ht)
        (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h6 hc)
          (mul_le_mul_of_nonneg_left h7 hd)) (by positivity))) (by positivity)
    _ = _ := by ring
end TAC.Blocks
