import LegacyPaper002.LeverageAll
import LegacyPaper002.FirComparison

open Paper002 Real Matrix Filter Paper002.Moment Paper002.Moment.LeverageAll
open scoped Topology
namespace TAC.Fir

variable {q : ℕ}

/-- Lemma 7, lines 588–602. Compare post-update leverage with pre-update
leverage of the entire increment, allowing reuse of the older trace estimate. -/
theorem leverage_compare (A H : Mat q) (v : Vec q) (k : ℝ) (hk : 0 < k)
    (hA : A.PosDef) (hH : H.PosSemidef) :
    k * trace ((A + (vecMulVec v v + k • H))⁻¹ * H) ≤
      trace (A⁻¹ * (vecMulVec v v + k • H)) := by
  let D := vecMulVec v v + k • H
  have hD : D.PosSemidef := (outer_positive v).add (hH.smul hk.le)
  have h := trace_psd_quadratic_mono H (A+D)⁻¹ A⁻¹ hH
    (inverse_quadratic_antitone A (A+D) hA (hA.add_posSemidef hD) (fun x => by
      rw [add_mulVec,dotProduct_add]
      exact le_add_of_nonneg_right (by simpa only [star_trivial] using hD.2 x)))
  rw [trace_mul_comm H, trace_mul_comm H] at h
  rw [Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left h hk.le).trans
    (le_add_of_nonneg_left (leverage_nonnegative _ _ hA (outer_positive v)))

/-- Lemma 7, lines 607–613. The prefix estimate holds also for a zero increment. -/
theorem budget (r k L E c C : ℝ) (hr : 1 < r) (hk : 0 < k) (hL : 0 < L)
    (hsmall : C*E^(r-1) ≤ k^r*(1-c))
    (A : Mat q) (hA : A.PosDef)
    (H : ℕ → Mat q) (v : ℕ → Vec q) (hH : ∀ j, (H j).PosSemidef)
    (D : ℕ → Mat q) (hD : ∀ j, D j = vecMulVec (v j) (v j) + k • H j)
    (hbound : Summable (fun j => trace ((informationPrefix A D j)⁻¹ * D j)^r) ∧
      (∑' j, trace ((informationPrefix A D j)⁻¹ * D j)^r) ≤ C*(E*L/L)^(r-1)) :
    let f := fun j => trace ((informationPrefix A D (j+1))⁻¹ * H j)^r
    Summable f ∧ c + ∑' j, f j ≤ 1 := by
  intro f
  have hd (j) : (D j).PosSemidef := by
    rw [hD]; exact (outer_positive _).add ((hH j).smul hk.le)
  have hp := information_prefix_positive A hA D hd
  have hpos (j) : 0 ≤ f j :=
    Real.rpow_nonneg (leverage_nonnegative _ _ (hp _) (hH j)) _
  have hkr := Real.rpow_pos_of_pos hk r
  have hcomp (j) : f j ≤ (k^r)⁻¹ * trace ((informationPrefix A D j)⁻¹ * D j)^r := by
    rw [le_inv_mul_iff₀ hkr]
    have he : informationPrefix A D (j+1) = informationPrefix A D j + D j := by
      simp [informationPrefix, Finset.sum_range_succ, add_assoc]
    unfold f
    rw [← Real.mul_rpow hk.le (leverage_nonnegative _ _ (hp _) (hH j)), he]
    apply Real.rpow_le_rpow (mul_nonneg hk.le
      (leverage_nonnegative _ _ ((hp j).add_posSemidef (hd j)) (hH j))) _ (by linarith)
    rw [hD j]
    exact leverage_compare _ _ _ k hk (hp j) (hH j)
  have hg := hbound.1.mul_left (k^r)⁻¹
  have hf := Summable.of_nonneg_of_le hpos hcomp hg
  refine ⟨hf, ?_⟩
  rw [add_comm, ← le_sub_iff_add_le]
  apply (hf.tsum_le_tsum hcomp hg).trans
  rw [tsum_mul_left, inv_mul_le_iff₀ hkr]
  exact hbound.2.trans (by rw [mul_div_cancel_right₀ E hL.ne']; exact hsmall)

/-- Lines 605–616. Explicit smallness conditions, independent of the
initial information level. The regressor bound uses squared Euclidean norm. -/
theorem deterministic (r k L ρ B K c : ℝ) (hr : 1 < r) (hk : 0 < k)
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hc : 0 < c) (hK : 0 < K)
    (hinit : q+B ≤ K) (hstep : ρ*K+B+q*(K*c)^r/c ≤ K)
    (hE : (B+k*K)*c ≤ 1)
    (A : Mat q) (hA : A.PosDef) (hlow : ∀ x, L * coordinateSquare x ≤ x ⬝ᵥ (A *ᵥ x))
    (H : ℕ → Mat q) (v : ℕ → Vec q)
    (hv : ∀ j, coordinateSquare (v j) ≤ B*c*L)
    (hzero : H 0 = (c*L) • (1 : Mat q) + vecMulVec (v 0) (v 0))
    (D : ℕ → Mat q) (hD : ∀ j, D j = vecMulVec (v j) (v j) + k • H j)
    (f : ℕ → ℝ) (hf : ∀ j, f j = trace ((informationPrefix A D (j+1))⁻¹ * H j)^r)
    (hnext : ∀ j, H (j+1) = ρ • H j + vecMulVec (v (j+1)) (v (j+1)) +
      (L*f j) • (1 : Mat q))
    (hsmall : (2/(r-1)*q)*((B+k*K)*c)^(r-1) ≤ k^r*(1-c)) (hr2 : r < 2) :
    (∀ j, (H j).PosSemidef ∧ trace (H j) ≤ K*c*L) ∧
    Summable f ∧ c + ∑' j, f j ≤ 1 ∧
    ∀ t (x : Vec q), (1-ρ)*(∑ j ∈ Finset.range t, x ⬝ᵥ (H j *ᵥ x)) ≤
      x ⬝ᵥ (informationPrefix A D t *ᵥ x) := by
  have hp (n) : ∀ j ≤ n, (H j).PosSemidef := by
    induction n with
    | zero =>
      intro j hj
      rw [Nat.eq_zero_of_le_zero hj, hzero]
      exact (PosSemidef.one.smul (mul_pos hc hL).le).add (outer_positive _)
    | succ n ih =>
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl|hj
      · have hinc : (∑ i ∈ Finset.range (n+1), D i).PosSemidef := by
          simpa only [one_smul] using weighted_matrix_positive (Finset.range (n+1))
            (fun _ => (1:ℝ)) D (fun _ _ => zero_le_one) (fun i hi => by
              rw [hD]
              exact (outer_positive _).add ((ih i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).smul hk.le))
        have hfn : 0 ≤ f n := by
          rw [hf]; exact Real.rpow_nonneg (leverage_nonnegative _ _
            (hA.add_posSemidef hinc) (ih n le_rfl)) _
        rw [hnext]
        exact (((ih n le_rfl).smul hρ).add (outer_positive _)).add
          (PosSemidef.one.smul (mul_nonneg hL.le hfn))
      · exact ih j (Nat.le_of_lt_succ hj)
  have hh (j) := hp j j le_rfl
  have hd (j) : (D j).PosSemidef := by
    rw [hD]; exact (outer_positive _).add ((hh j).smul hk.le)
  have ha := information_prefix_positive A hA D hd
  have hfn (j) : 0 ≤ f j := by
    rw [hf]; exact Real.rpow_nonneg (leverage_nonnegative _ _ (ha _) (hh _)) _
  have htr (j) : trace (H j) ≤ K*c*L := by
    induction j with
    | zero =>
      rw [hzero,trace_add,trace_smul,smul_eq_mul,trace_one,Fintype.card_fin,outer_trace]
      nlinarith only [hv 0, mul_le_mul_of_nonneg_right hinit (mul_pos hc hL).le]
    | succ j ih =>
      have ht := trace_inverse_bound _ _ (ha (j+1)) (hh j) L hL (fun x => by
        rw [information_prefix_quadratic]
        exact (hlow x).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => by
          simpa only [star_trivial] using (hd i).2 x))))
      have hb : f j ≤ (K*c)^r := by
        rw [hf]
        exact Real.rpow_le_rpow (leverage_nonnegative _ _ (ha _) (hh _))
          (ht.trans ((div_le_iff₀ hL).mpr ih)) (by linarith)
      rw [hnext,trace_add,trace_add,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
        trace_one,Fintype.card_fin,outer_trace]
      have haux := mul_le_mul_of_nonneg_right hstep hc.le
      rw [add_mul, div_mul_cancel₀ _ hc.ne'] at haux
      nlinarith only [hv (j+1),mul_le_mul_of_nonneg_left ih hρ,
        mul_le_mul_of_nonneg_right haux hL.le,
        mul_le_mul_of_nonneg_right hb (mul_nonneg hL.le (Nat.cast_nonneg q : (0:ℝ) ≤ q))]
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left
    ((Finset.sum_nonneg fun i _ => sq_nonneg (v 0 i)).trans (hv 0)) hL) hc
  have hsum := fractional_leverage_bound A hA D hd L ((B+k*K)*c*L) r
    (by positivity) (by simpa using mul_le_mul_of_nonneg_right hE hL.le) hr hr2 hlow
    (fun j => by
      rw [hD,trace_add,trace_smul,smul_eq_mul,outer_trace]
      nlinarith only [hv j, mul_le_mul_of_nonneg_left (htr j) hk.le])
  have hreal : Summable (fun j => trace ((informationPrefix A D j)⁻¹ * D j)^r) ∧
      (∑' j, trace ((informationPrefix A D j)⁻¹ * D j)^r) ≤
        2/(r-1)*q*((B+k*K)*c*L/L)^(r-1) := by
    have hn (j) := Real.rpow_nonneg (leverage_nonnegative _ _ (ha j) (hd j)) r
    have hsu : Summable (fun j => trace ((informationPrefix A D j)⁻¹ * D j)^r) := by
      simpa only [ENNReal.toReal_ofReal (hn _)] using ENNReal.summable_toReal
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum)
    rw [← ENNReal.ofReal_tsum_of_nonneg hn hsu] at hsum
    exact ⟨hsu, (ENNReal.ofReal_le_ofReal_iff (by have : 0 < r-1 := (by linarith); positivity)).mp hsum⟩
  have hb := budget r k L _ c _ hr hk hL hsmall A hA H v hh D hD hreal
  change Summable _ ∧ _ at hb
  have heq : f = fun j => trace ((informationPrefix A D (j+1))⁻¹ * H j)^r := funext hf
  rw [← heq] at hb
  refine ⟨fun j => ⟨hh j, htr j⟩, hb.1, hb.2, ?_⟩
  intro t x
  let u := fun j => x ⬝ᵥ (H j *ᵥ x)
  let w := fun j => x ⬝ᵥ (vecMulVec (v j) (v j) *ᵥ x)
  have hu (j) : 0 ≤ u j := by simpa [u] using (hh j).2 x
  have hx : 0 ≤ coordinateSquare x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hrec (j) : u (j+1) = ρ*u j + w (j+1) + L*f j*coordinateSquare x := by
    simp only [u,w,hnext,add_mulVec,dotProduct_add,scalar_identity_quadratic]
    rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  have hident : (1-ρ)*(∑ j ∈ Finset.range t, u j) + (u t-w t) =
      (∑ j ∈ Finset.range t, w j) + L*(c + ∑ j ∈ Finset.range t, f j)*coordinateSquare x := by
    induction t with
    | zero =>
      simp only [u,w,hzero,add_mulVec,dotProduct_add,scalar_identity_quadratic,Finset.range_zero,
        Finset.sum_empty]
      ring
    | succ t ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, hrec]
      linarith
  have hut : 0 ≤ u t-w t := by
    cases t with
    | zero =>
      simp only [u,w,hzero,add_mulVec,dotProduct_add,scalar_identity_quadratic,add_sub_cancel_right]
      positivity
    | succ t =>
      rw [hrec]; linarith only [mul_nonneg hρ (hu t), mul_nonneg (mul_nonneg hL.le (hfn t)) hx]
  have hbudget := (add_le_add_left (hb.1.sum_le_tsum (Finset.range t) (fun j _ => hfn j)) c).trans hb.2
  rw [information_prefix_quadratic]
  have hw : (∑ j ∈ Finset.range t, w j) ≤ ∑ j ∈ Finset.range t, x ⬝ᵥ (D j *ᵥ x) := by
    apply Finset.sum_le_sum
    intro j _
    rw [hD,add_mulVec,dotProduct_add,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg hk.le (hu j))
  change (1-ρ)*(∑ j ∈ Finset.range t, u j) ≤ _
  linarith only [hident,hut,hw,hlow x,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbudget hL.le) hx]

/-- The three scalar smallness requirements are simultaneously feasible
for all sufficiently small c > 0 with K independent of c, k and L. -/
theorem thresholds (d B ρ : ℝ) (hB : 0 ≤ B) (hρ : ρ < 1) :
    ∃ K : ℝ, 0 < K ∧ d+B ≤ K ∧ ∀ r k : ℝ, 1 < r → 0 < k →
      ∀ᶠ c : ℝ in 𝓝[>] 0, ρ*K+B+d*(K*c)^r/c ≤ K ∧ (B+k*K)*c ≤ 1 ∧
        (2/(r-1)*d)*((B+k*K)*c)^(r-1) ≤ k^r*(1-c) := by
  let K := max (d+B) ((B+1)/(1-ρ))
  have hK : 0 < K := lt_of_lt_of_le (div_pos (by linarith) (by linarith)) (le_max_right _ _)
  have hgap : ρ*K+B < K := by
    have hk : (B+1)/(1-ρ) ≤ K := le_max_right _ _
    nlinarith [(div_le_iff₀ (by linarith : 0 < 1-ρ)).mp hk]
  refine ⟨K,hK,le_max_left _ _,?_⟩
  intro r k hr hk
  have he : 0 < r-1 := by linarith
  have ht : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpow : Tendsto (fun c : ℝ => c^(r-1)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow he.ne'] using ht.rpow_const (.inr he.le)
  have h1 := ((hpow.const_mul (d*K^r)).const_add (ρ*K+B)).eventually
    (gt_mem_nhds (by simpa using hgap : ρ*K+B+d*K^r*0 < K))
  have h2 := (ht.const_mul (B+k*K)).eventually (gt_mem_nhds (by simp : (B+k*K)*0 < 1))
  have h3 := (hpow.const_mul (2/(r-1)*d*(B+k*K)^(r-1))).eventually_lt
    ((ht.const_sub 1).const_mul (k^r)) (by simpa using Real.rpow_pos_of_pos hk r)
  filter_upwards [h1,h2,h3,self_mem_nhdsWithin] with c h₁ h₂ h₃ hc
  have hp : 0 < c := hc
  have heq : d*(K*c)^r/c = d*K^r*c^(r-1) := by
    rw [Real.mul_rpow hK.le hp.le,Real.rpow_sub hp,Real.rpow_one]; ring
  rw [heq,Real.mul_rpow (by positivity : 0 ≤ B+k*K) hp.le, ← mul_assoc (2/(r-1)*d)]
  exact ⟨le_of_lt h₁,le_of_lt h₂,le_of_lt h₃⟩

/-- Lemma 7 for any sequence of ideal regressors with the uniform
bound in line 605. D j is ΔA_{j+1} and informationPrefix A D j is A_j.
The first conclusion is the operator norm bound in quadratic form. -/
theorem lemma_seven (q : ℕ) (ρ B : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ s : ℝ, 0 < δ → 2 < s →
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ L : ℝ, 0 < L →
    ∀ A : Mat q, A.PosDef → (∀ x, L * coordinateSquare x ≤ x ⬝ᵥ (A *ᵥ x)) →
    ∀ (H D : ℕ → Mat q) (v : ℕ → Vec q) (lam : ℕ → ℝ),
    (∀ j, coordinateSquare (v j) ≤ B*c*L) →
    H 0 = (c*L) • (1 : Mat q) + vecMulVec (v 0) (v 0) →
    (∀ j, D j = vecMulVec (v j) (v j) + (3*Real.sqrt δ) • H j) →
    (∀ j, 0 ≤ lam j) →
    (∀ j, lam j^(1+s/2) = trace ((informationPrefix A D (j+1))⁻¹ * H j)) →
    (∀ j, H (j+1) = ρ • H j + vecMulVec (v (j+1)) (v (j+1)) +
      (L*lam j^s) • (1 : Mat q)) →
    (∀ j, (H j).PosSemidef ∧ ∀ x, x ⬝ᵥ (H j *ᵥ x) ≤ K*c*L*coordinateSquare x) ∧
    Summable (fun j => lam j^s) ∧ c + (∑' j, lam j^s) ≤ 1 ∧
    ∀ t (x : Vec q), (1-ρ)*(∑ j ∈ Finset.range t, x ⬝ᵥ (H j *ᵥ x)) ≤
      x ⬝ᵥ (informationPrefix A D t *ᵥ x) := by
  obtain ⟨K,hK,hinit,hc⟩ := thresholds q B ρ hB hρ1
  refine ⟨K,hK,?_⟩
  intro δ s hδ hs
  let r := s/(1+s/2)
  have ht : 0 < 1+s/2 := by linarith
  have hr : 1 < r := (lt_div_iff₀ ht).mpr (by linarith)
  have hr2 : r < 2 := (div_lt_iff₀ ht).mpr (by linarith)
  have hk : 0 < 3*Real.sqrt δ := by positivity
  filter_upwards [hc r _ hr hk,self_mem_nhdsWithin] with c hsmall hpos
  intro L hL A hA hlow H D v lam hv hzero hD hlam hpow hnext
  have hf (j) : lam j^s = trace ((informationPrefix A D (j+1))⁻¹ * H j)^r := by
    rw [← hpow, ← Real.rpow_mul (hlam j), show (1+s/2)*r=s from mul_div_cancel₀ s ht.ne']
  obtain ⟨hh,hsum,hbudget,hdom⟩ := deterministic r _ L ρ B K c hr hk hL hρ hpos hK
    hinit hsmall.1 hsmall.2.1 A hA hlow H v hv hzero D hD (fun j => lam j^s) hf hnext
    hsmall.2.2 hr2
  refine ⟨fun j => ⟨(hh j).1,fun x => ?_⟩,hsum,hbudget,hdom⟩
  exact (psd_quadratic_trace_bound _ (hh j).1 x).trans
    (mul_le_mul_of_nonneg_right (hh j).2 (Finset.sum_nonneg fun i _ => sq_nonneg (x i)))

/-- Line 605 for true FIR feedback. The padded initial vector stores the
q previous inputs followed by a zero. Index n+1 denotes the regressor at n. -/
theorem ideal_history (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (Y : ℝ) (hY : 0 ≤ Y) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : ℕ → ℝ) (u : Vec q) (x : ℕ → Vec (q+1)) (c L : ℝ),
    (∀ n, |R n| ≤ Y) → 1 + coordinateSquare u ≤ c*L →
    x 0 = Fin.snoc u 0 → (∀ n, x (n+1) = inputNext b (R n) (x n)) →
    ∀ n, coordinateSquare (x (n+1)) ≤ B*c*L := by
  obtain ⟨C,κ,hC,hκ,hκ1,hlo,hhi,hcon⟩ := companion_strict_norm b hB
  let D := |(b 0)⁻¹| *companionNorm b hB (Pi.single 0 1)
  have hD : 0 ≤ D := mul_nonneg (abs_nonneg _) (apply_nonneg _ _)
  have hden : 0 < 1-κ := sub_pos.mpr hκ1
  have hC0 : 0 < C := by linarith
  let P := C*q + D*Y/(1-κ)
  have hp : 0 ≤ P := by unfold P; positivity
  refine ⟨P^2, sq_nonneg _, ?_⟩
  intro R u x c L hR hu hzero hrec n
  have hu0 : 0 ≤ coordinateSquare u := Finset.sum_nonneg (fun i _ => sq_nonneg (u i))
  have hh : 1 ≤ c*L := by linarith
  let M := Real.sqrt (c*L)
  have hm : 1 ≤ M := by simpa [M] using Real.sqrt_le_sqrt hh
  have hM : 0 ≤ M := by linarith
  have hcoord (i : Fin q) : |u i| ≤ M := by
    have hi : (u i)^2 ≤ coordinateSquare u :=
      Finset.single_le_sum (f := fun j => (u j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [M,Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (show (u i)^2 ≤ c*L by linarith)
  have hinit : coordinateAbs (x 0) ≤ q*M := by
    rw [hzero]
    simp only [coordinateAbs,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,abs_zero,add_zero]
    exact (Finset.sum_le_sum (fun i _ => hcoord i)).trans_eq (by simp)
  have he : κ*(D*Y/(1-κ))+D*Y=D*Y/(1-κ) := by field_simp; ring
  have hb (j) : companionNorm b hB (x j) ≤ C*(q*M) + D*Y/(1-κ) := by
    induction j with
    | zero =>
      exact ((hhi _).trans (mul_le_mul_of_nonneg_left hinit hC0.le)).trans
        (le_add_of_nonneg_right (by positivity))
    | succ j ih =>
      rw [hrec]
      apply (input_next_norm_bound b hB b (x j) (R j) _ κ le_rfl hcon).trans
      apply (add_le_add (mul_le_mul_of_nonneg_left ih hκ.le)
        (mul_le_mul_of_nonneg_left (hR j) hD)).trans
      nlinarith only [he, mul_le_mul_of_nonneg_right hκ1.le
        (show 0 ≤ C*(q*M) by positivity)]
  have hn : ‖WithLp.toLp 2 (x (n+1))‖ ≤ P*M := by
    apply ((hlo _).trans (hb _)).trans
    unfold P
    nlinarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ D*Y/(1-κ))]
  rw [coordinate_square_euclidean]
  apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq
  rw [mul_pow,show M^2=c*L from Real.sq_sqrt (by linarith)]
  ring

/-- Lemma 7 on the original FIR model with arbitrary finite history and
a bounded reference. Lean uses q+1 for the paper's order q. -/
theorem fir_det (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (Y ρ : ℝ) (hY : 0 ≤ Y) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ s : ℝ, 0 < δ → 2 < s →
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ L : ℝ, 0 < L →
    ∀ A : Mat (q+1), A.PosDef → (∀ x, L * coordinateSquare x ≤ x ⬝ᵥ (A *ᵥ x)) →
    ∀ (H D : ℕ → Mat (q+1)) (x : ℕ → Vec (q+1)) (lam R : ℕ → ℝ) (u : Vec q),
    (∀ n, |R n| ≤ Y) → 1 + coordinateSquare u ≤ c*L →
    x 0 = Fin.snoc u 0 → (∀ n, x (n+1) = inputNext b (R n) (x n)) →
    H 0 = (c*L) • (1 : Mat (q+1)) + vecMulVec (x 1) (x 1) →
    (∀ j, D j = vecMulVec (x (j+1)) (x (j+1)) + (3*Real.sqrt δ) • H j) →
    (∀ j, 0 ≤ lam j) →
    (∀ j, lam j^(1+s/2) = trace ((informationPrefix A D (j+1))⁻¹ * H j)) →
    (∀ j, H (j+1) = ρ • H j + vecMulVec (x (j+2)) (x (j+2)) +
      (L*lam j^s) • (1 : Mat (q+1))) →
    (∀ j, (H j).PosSemidef ∧ ∀ v, v ⬝ᵥ (H j *ᵥ v) ≤ K*c*L*coordinateSquare v) ∧
    Summable (fun j => lam j^s) ∧ c + (∑' j, lam j^s) ≤ 1 ∧
    ∀ t (v : Vec (q+1)), (1-ρ)*(∑ j ∈ Finset.range t, v ⬝ᵥ (H j *ᵥ v)) ≤
      v ⬝ᵥ (informationPrefix A D t *ᵥ v) := by
  obtain ⟨B,hBp,hv⟩ := ideal_history b hB Y hY
  obtain ⟨K,hK,ht⟩ := lemma_seven (q+1) ρ B hρ hρ1 hBp
  refine ⟨K,hK,?_⟩
  intro δ s hδ hs
  filter_upwards [ht δ s hδ hs] with c hc
  intro L hL A hA hlow H D x lam R u hR hu hx hrec
  exact hc L hL A hA hlow H D (fun j => x (j+1)) lam (hv R u x c L hR hu hx hrec)


/-- Existence for lines 585–590, including the nonnegative power root. -/
theorem recurrence (A : Mat q) (hA : A.PosDef) (v : ℕ → Vec q)
    (ρ δ c L s : ℝ) (hρ : 0 ≤ ρ) (hc : 0 < c) (hL : 0 < L) (hs : 2 < s) :
    ∃ (H D : ℕ → Mat q) (lam : ℕ → ℝ),
      H 0 = (c*L) • (1 : Mat q) + vecMulVec (v 0) (v 0) ∧
      (∀ j, D j = vecMulVec (v j) (v j) + (3*Real.sqrt δ) • H j) ∧
      (∀ j, 0 ≤ lam j) ∧
      (∀ j, lam j^(1+s/2) = trace ((informationPrefix A D (j+1))⁻¹ * H j)) ∧
      (∀ j, H (j+1) = ρ • H j + vecMulVec (v (j+1)) (v (j+1)) +
        (L*lam j^s) • (1 : Mat q)) := by
  let d := fun j (h : Mat q) => vecMulVec (v j) (v j) + (3*Real.sqrt δ) • h
  let root := fun (a h : Mat q) => (max 0 (trace (a⁻¹*h)))^((1+s/2)⁻¹)
  let z : ℕ → Mat q × Mat q := Nat.rec (motive := fun _ => Mat q × Mat q)
    (A, (c*L) • (1 : Mat q) + vecMulVec (v 0) (v 0)) (fun j p =>
      let a := p.1 + d j p.2
      (a, ρ • p.2 + vecMulVec (v (j+1)) (v (j+1)) + (L*(root a p.2)^s) • (1 : Mat q)))
  let H := fun j => (z j).2
  let D := fun j => d j (H j)
  let lam := fun j => root (z (j+1)).1 (H j)
  have ha (j) : (z j).1 = informationPrefix A D j := by
    induction j with
    | zero => change A = _; simp [informationPrefix]
    | succ j ih =>
      change (z j).1 + D j = _
      rw [ih]; simp [informationPrefix, Finset.sum_range_succ, add_assoc]
  have hn (j) : 0 ≤ lam j := Real.rpow_nonneg (le_max_left _ _) _
  have hnext (j) : H (j+1) = ρ • H j + vecMulVec (v (j+1)) (v (j+1)) +
        (L*lam j^s) • (1 : Mat q) := rfl
  have hh (j) : (H j).PosSemidef := by
    induction j with
    | zero => exact (PosSemidef.one.smul (mul_pos hc hL).le).add (outer_positive (v 0))
    | succ j ih =>
      rw [hnext]
      exact ((ih.smul hρ).add (outer_positive _)).add
        (PosSemidef.one.smul (mul_nonneg hL.le (Real.rpow_nonneg (hn _) _)))
  have hd (j) : (D j).PosSemidef :=
    (outer_positive _).add ((hh j).smul (by positivity : 0 ≤ 3*Real.sqrt δ))
  refine ⟨H,D,lam,rfl,fun _ => rfl,hn,?_,hnext⟩
  intro j
  have ht := leverage_nonnegative _ _ (information_prefix_positive A hA D hd (j+1)) (hh j)
  unfold lam root
  rw [ha (j+1), max_eq_right ht, ← Real.rpow_mul ht, inv_mul_cancel₀ (by linarith : 1+s/2 ≠ 0),
    Real.rpow_one]

end TAC.Fir
