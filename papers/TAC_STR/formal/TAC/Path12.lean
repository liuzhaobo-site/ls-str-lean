import TAC.LeverageFinal
import LegacyPaper002.BurstError
namespace TAC
open Paper002 Paper002.Moment Paper002.Moment.BurstWindow Matrix Filter MeasureTheory Polynomial
open scoped ProbabilityTheory Topology ENNReal
set_option maxHeartbeats 2000000

-- main.tex 170–173. The time in the manuscript is m+N, d=m+1.
def NoiseLaw (m : ℕ) (w : ℕ → ℝ) (V : ℝ) := ∀ ε : ℝ, 0 < ε →
  ∀ᶠ N : ℕ in atTop, ∀ x : Vec (m+1), coordinateSquare x = 1 →
    |(↑(m+N) : ℝ)⁻¹ * (∑ j ∈ Finset.range N,
      ((fun i : Fin (m+1) => w (j + (m-i.val))) ⬝ᵥ x)^2) - V| ≤ ε

theorem noise_law {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hw : ∀ n,Measurable[F (n+1)] (w n)) (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (hmean : ∀ n, μ[w n|F n] =ᵐ[μ] fun _ => 0)
    (m : ℕ) : ∀ᵐ ω ∂μ, NoiseLaw m (fun i => w i ω) (σ^2) := by
  have hi : Function.Injective (fun i : Fin (m+1) => m-i.val) := by
    intro a b hab
    simp only at hab
    omega
  filter_upwards [uniform_noise μ F w hw σ ν hσ hν hvar hhigh hmean _ _ hi] with ω h
  intro ε hε
  filter_upwards [h (ε/2) (by positivity),eventually_gt_atTop (0 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((m:ℝ)*σ^2/(ε/2)))] with N hn hN ht
  intro x hx
  let S := ∑ j ∈ Finset.range N,
    ((fun i : Fin (m+1) => w (j + (m-i.val)) ω) ⬝ᵥ x)^2
  have hu : |(N:ℝ)⁻¹ * S - σ^2| ≤ ε/2 := by
    unfold S
    rw [← Fin.sum_univ_eq_sum_range]
    exact hn x hx
  rw [inv_mul_eq_div,abs_le] at hu
  have hp : (0:ℝ) < N := by positivity
  have ha := (le_div_iff₀ hp).mp (le_sub_iff_add_le.mp hu.1)
  have hb := (div_le_iff₀ hp).mp (sub_le_iff_le_add.mp hu.2)
  have hc := (div_le_iff₀ (by positivity : 0 < ε/2)).mp ht
  change |(↑(m+N) : ℝ)⁻¹ * S - σ^2| ≤ ε
  rw [Nat.cast_add,inv_mul_eq_div,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,
    le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hε.le,
    mul_nonneg hp.le hε.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hσ.le]

-- main.tex 228–238. Normalize each nonzero coefficient vector.
theorem NoiseLaw.lower {m : ℕ} {w : ℕ → ℝ} {V : ℝ}
    (h : NoiseLaw m w V) (hv : 0 < V) :
    ∀ᶠ N : ℕ in atTop, ∀ z : Vec (m+1), V/2 * coordinateSquare z * N ≤
      ∑ j ∈ Finset.range N, ((fun i : Fin (m+1) => w (j + (m-i.val))) ⬝ᵥ z)^2 := by
  filter_upwards [h (V/2) (by positivity),eventually_gt_atTop (0 : ℕ)] with N hn hN
  intro z
  have hz : 0 ≤ coordinateSquare z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hz.eq_or_lt with he|he
  · rw [← he,mul_zero,zero_mul]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : coordinateSquare ((Real.sqrt (coordinateSquare z))⁻¹ • z) = 1 := by
    rw [coordinate_square_smul,inv_pow,Real.sq_sqrt hz,inv_mul_cancel₀ he.ne']
  have ht := (abs_le.mp (hn _ hs)).1
  simp only [dotProduct_smul,smul_eq_mul,mul_pow,inv_pow,Real.sq_sqrt hz,
    ← Finset.mul_sum] at ht
  rw [inv_mul_eq_div,inv_mul_eq_div] at ht
  have hu := (le_div_iff₀ (by positivity : (0:ℝ) < ↑(m+N))).mp (le_sub_iff_add_le.mp ht)
  have hb := (le_div_iff₀ he).mp hu
  apply le_trans _ hb
  rw [Nat.cast_add]
  nlinarith [mul_nonneg (mul_nonneg hv.le hz) (Nat.cast_nonneg (α:=ℝ) m)]

-- main.tex 254. Use the zero-lag filter and retain the initial m observations.
theorem NoiseLaw.energy {m : ℕ} {w : ℕ → ℝ} {V : ℝ}
    (h : NoiseLaw m w V) (hv : 0 < V) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ t : ℕ in atTop, ∑ i ∈ Finset.range t, w i^2 ≤ W*t := by
  let K := ∑ i ∈ Finset.range m, w i^2
  have hk : 0 ≤ K := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨K+V+1,by positivity,?_⟩
  obtain ⟨b,hb⟩ := eventually_atTop.mp (h 1 zero_lt_one)
  filter_upwards [eventually_ge_atTop (m+b+1)] with t ht
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ t by omega)
  have hz : coordinateSquare (Pi.single (0 : Fin (m+1)) 1) = 1 := by
    simp [coordinateSquare,Pi.single_apply,ite_pow]
  have hu := (abs_le.mp (hb N (by omega) _ hz)).2
  simp only [dotProduct_single,mul_one,Fin.val_zero,Nat.sub_zero,inv_mul_eq_div] at hu
  have hl : (1 : ℝ) ≤ ↑(m+N) := by exact_mod_cast (by omega : 1 ≤ m+N)
  have hb' := (div_le_iff₀ (zero_lt_one.trans_le hl)).mp (sub_le_iff_le_add.mp hu)
  rw [Finset.sum_range_add]
  simp_rw [Nat.add_comm m] at *
  dsimp only [K] at *
  nlinarith only [hb',mul_le_mul_of_nonneg_left hl hk]

-- main.tex 228–238. Apply the convolution identity to the pathwise bound.
theorem path_direction (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (r w : ℕ → ℝ) (V : ℝ) (hv : 0 < V) (h : NoiseLaw (p+q) w V) :
    DirectionBound p q θ (closedTrajectory p q θ s r w) (V/2) := by
  filter_upwards [h.lower hv] with N hn
  intro a v
  let m := p+q
  let Z := crossPoly p q a v
  let P := symbolMap p q θ a
  let Q := symbolMap p q θ v
  let f := fun x i => closedTrajectory p q θ s r w i ⬝ᵥ x
  have hz : Z.natDegree ≤ m := by
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add (lag_degrees p q a).1 (lag_degrees p q v).2))
      (natDegree_mul_le.trans ((Nat.add_le_add (lag_degrees p q a).2 (lag_degrees p q v).1).trans
        (Nat.add_comm q p).le)))
  refine direction_bound m N Fin.val (fun i => by omega) (f v) (f a)
    (fun j => (fun i : Fin (m+1) => w (j+(m-i.val))) ⬝ᵥ (fun i => Z.coeff i.val))
    (fun i : Fin (m+1) => P.coeff i.val) (fun i => Q.coeff i.val) _ (hn _) ?_
  intro j _
  have he := trajectory_direction p q θ a v s r w (m+j) (Nat.le_add_right m j)
  dsimp only
  rw [reverse_window m j Z hz w,← padded_filter m j P (symbol_degree p q θ a),
    ← padded_filter m j Q (symbol_degree p q θ v)]
  exact he.symm

-- Lemma 3, main.tex 223–258. Eventual exclusion for arbitrary constants
-- rules out every divergent subsequence, with no probability assumptions.
theorem lemma_three (p q : ℕ) (θ : Vec (p+(q+1)))
    (hPlantMin : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q θ)).map Complex.ofRealHom).eval z ≠ 0)
    (s : ClosedState p q) (hI : s.1.2.PosDef)
    (r w : ℕ → ℝ) (V : ℝ) (hv : 0 < V) (h : NoiseLaw (p+q) w V) :
    let φ := closedTrajectory p q θ s r w
    let g := gain s.1.2 φ
    let L := fun i => smallestEigenvalue (by omega) (information s.1.2 φ i)
      (information_positive_all _ φ hI i).isHermitian
    let H := fun n => (Finset.range (n+1)).sup' (by simp) (fun i => if i < n then g i else 0)
    ∀ A B C : ℝ, 0 < A → 0 < B → 0 < C →
      ∀ᶠ n : ℕ in atTop, regressorEnergy φ (2*n) ≤ A*n → L (2*n) ≤ B*Real.log n → C*H n < Real.log n := by
  have hB : impulseInputPolynomial p q θ ≠ 0 := by
    intro hz
    rw [input_polynomial_ofFn] at hz
    have h0 := hPlantMin 0 (by simp)
    unfold GramCov.GrowthState.trueInputCoefficients at h0
    rw [hz] at h0
    simp at h0
  obtain ⟨W,hW,hE⟩ := h.energy hv
  exact exclude_times p q θ s hI r w W hW hE (V/2) (by positivity) hB
    (path_direction p q θ s r w V hv h)


-- main.tex 216–222. Arbitrary plant signals including prescribed histories.
-- This version does not require the controller to use CE.
open GramCov.SourceWeak
theorem general_direction (p q : ℕ) (θ : Vec (p+(q+1))) (a v : Vec (p+(q+1)))
    (Y U : Signal) (w : ℕ → ℝ)
    (hplant : ∀ n : ℕ, polynomialFilter (1-impulseOutputPolynomial p q θ) Y n =
      polynomialFilter (impulseInputPolynomial p q θ) U n + extendZero w n)
    (n : ℕ) (hn : p+q ≤ n) :
    let f := fun x => extendZero (fun i => physicalSignalRegressor p q Y U i ⬝ᵥ x)
    polynomialFilter (symbolMap p q θ a) (f v) n - polynomialFilter (symbolMap p q θ v) (f a) n =
      polynomialFilter (crossPoly p q a v) (extendZero w) n := by
  intro f
  let D := fun x => -impulseOutputPolynomial p q x
  let J := impulseInputPolynomial p q
  have hf (x) (j : ℕ) : f x j = (polynomialFilter (J x) U - polynomialFilter (D x) Y) j := by
    simp [f,extendZero,plant_regressor_filter_pairing,D,J,sub_eq_add_neg,add_comm]
  have ht (x) := (symbol_degree p q θ x).trans hn
  rw [filter_agree _ _ _ (hf v) n (ht a), filter_agree _ _ _ (hf a) n (ht v)]
  apply history_direction _ _ (D a) (J a) (D v) (J v) Y U (extendZero w) hplant n
  have hd (x y) : (D x*J y).natDegree ≤ n :=
    natDegree_mul_le.trans ((Nat.add_le_add (lag_degrees p q x).1 (lag_degrees p q y).2).trans hn)
  exact (natDegree_sub_le _ _).trans (max_le (hd a v) (by rw [mul_comm]; exact hd v a))

-- main.tex 228–238. Apply the convolution identity to the pathwise bound.
theorem general_path_direction (p q : ℕ) (θ : Vec (p+(q+1)))
    (Y U : Signal) (w : ℕ → ℝ)
    (hplant : ∀ n : ℕ, polynomialFilter (1-impulseOutputPolynomial p q θ) Y n =
      polynomialFilter (impulseInputPolynomial p q θ) U n + extendZero w n) (V : ℝ) (hv : 0 < V) (h : NoiseLaw (p+q) w V) :
    DirectionBound p q θ (physicalSignalRegressor p q Y U) (V/2) := by
  filter_upwards [h.lower hv] with N hn
  intro a v
  let m := p+q
  let Z := crossPoly p q a v
  let P := symbolMap p q θ a
  let Q := symbolMap p q θ v
  let f := fun x i => physicalSignalRegressor p q Y U i ⬝ᵥ x
  have hz : Z.natDegree ≤ m := by
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add (lag_degrees p q a).1 (lag_degrees p q v).2))
      (natDegree_mul_le.trans ((Nat.add_le_add (lag_degrees p q a).2 (lag_degrees p q v).1).trans
        (Nat.add_comm q p).le)))
  refine direction_bound m N Fin.val (fun i => by omega) (f v) (f a)
    (fun j => (fun i : Fin (m+1) => w (j+(m-i.val))) ⬝ᵥ (fun i => Z.coeff i.val))
    (fun i : Fin (m+1) => P.coeff i.val) (fun i => Q.coeff i.val) _ (hn _) ?_
  intro j _
  have he := general_direction p q θ a v Y U w hplant (m+j) (Nat.le_add_right m j)
  dsimp only
  rw [reverse_window m j Z hz w,← padded_filter m j P (symbol_degree p q θ a),
    ← padded_filter m j Q (symbol_degree p q θ v)]
  exact he.symm

-- main.tex 245–258. Reuse the pathwise exclusion proof with general_direction.
theorem general_selected (p q : ℕ) (θ : Vec (p+(q+1))) (I : Mat (p+(q+1))) (hI : I.PosDef)
    (Y U : Signal) (w : ℕ → ℝ)
    (hplant : ∀ n : ℕ, polynomialFilter (1-impulseOutputPolynomial p q θ) Y n =
      polynomialFilter (impulseInputPolynomial p q θ) U n + extendZero w n) (W : ℝ) (hw0 : 0 ≤ W)
    (hw : ∀ᶠ t : ℕ in atTop, ∑ i ∈ Finset.range t, w i^2 ≤ W*t)
    (c : ℝ) (hc : 0 < c) (hB : impulseInputPolynomial p q θ ≠ 0)
    (v : ℕ → EuclideanSpace ℝ (Fin (p+(q+1)))) (u : EuclideanSpace ℝ (Fin (p+(q+1))))
    (hv : Tendsto v atTop (𝓝 u)) (hu : ‖u‖ = 1) (hv1 : ∀ k, ‖v k‖ = 1)
    (T n : ℕ → ℕ) (ht : Tendsto T atTop atTop) (hn : Tendsto n atTop atTop)
    (A B K : ℝ) (ha : 0 < A) (hb : 0 < B) (hk : 0 ≤ K) :
    let φ := physicalSignalRegressor p q Y U
    let g := gain I φ
    DirectionBound p q θ φ c →
    Tendsto (fun k => g (n k)) atTop atTop →
    (∀ᶠ k in atTop, n k < T k ∧ regressorEnergy φ (2*T k) ≤ A*T k ∧
      directionalEnergy φ (WithLp.ofLp (v k)) (2*T k) ≤ B * Real.log (T k) ∧
      B * Real.log (T k) ≤ K*g (n k)) → False := by
  intro φ g hd hg he
  let L := fun k => B*Real.log (T k)
  let a := fun k => direction I φ (n k)
  let b := fun k => WithLp.ofLp (v k)
  let Z := fun k => crossPoly p q (a k) (b k)
  let N := fun k => 2*T k-n k
  have hl : ∀ᶠ k in atTop, 0 ≤ L k ∧ L k ≤ K*g (n k) := by
    filter_upwards [he] with k h
    exact ⟨mul_nonneg hb.le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ T k from Nat.succ_le_of_lt
      (lt_of_le_of_lt (Nat.zero_le _) h.1)))),h.2.2.2⟩
  have hE : ∀ᶠ k in atTop, directionalEnergy φ (b k) (n k+N k) ≤ L k := by
    filter_upwards [he] with k h
    rw [show n k+N k = 2*T k by unfold N; have := h.1; omega]
    exact h.2.2.1
  have hP := projected_window_decay p q θ _ hI φ n N hg L K hk hl b hE
  have hZ : Tendsto (fun k => powerSum (p+q) (Z k) * (n k:ℝ)) atTop (𝓝 0) := by
    refine projected_decay p q θ _ hI φ n hn hg L K hk hl b ?_ ?_ c hc _
      (fun k => by unfold powerSum coordinateSquare; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
    · intro k
      rw [coordinate_square_euclidean,show WithLp.toLp 2 (b k) = v k from rfl,hv1,one_pow]
    · filter_upwards [hE] with k h
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right _ (N k)))
        (fun _ _ _ => sq_nonneg _)) h
    · obtain ⟨l,hl'⟩ := eventually_atTop.mp hd
      filter_upwards [hn.eventually (eventually_ge_atTop (l+p+q))] with k h
      have h' := hl' (n k-(p+q)) (by omega) (a k) (b k)
      rw [Nat.add_sub_of_le (by omega : p+q ≤ n k)] at h'
      exact h'
  let x := fun k i => φ i ⬝ᵥ a k
  let y := fun k i => φ i ⬝ᵥ b k
  have hdeg (k) : (Z k).natDegree ≤ p+q := by
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add (lag_degrees p q (a k)).1 (lag_degrees p q (b k)).2))
      (natDegree_mul_le.trans ((Nat.add_le_add (lag_degrees p q (a k)).2 (lag_degrees p q (b k)).1).trans
        (Nat.add_comm q p).le)))
  obtain ⟨e,he0,he'⟩ := window_envelope (p+q) n N
    (fun k => symbolMap p q θ (a k)) (fun k => symbolMap p q θ (b k)) Z x y w W hw0 hn hw
    (fun k => ⟨symbol_degree p q θ _,symbol_degree p q θ _,hdeg k⟩)
    (fun k => general_direction p q θ (a k) (b k) Y U w hplant) hP hZ
  obtain ⟨i,hi,hi'⟩ := theta_nonzero p q θ φ c hc hd hB v u hv hu T ht A B ha hb
    (he.mono fun _ h => ⟨h.2.1,h.2.2.1⟩)
  have hedge := projection_edges _ hI φ n T hg A (he.mono fun _ h => h.2.1)
  let f := fun k i => ((symbolMap p q θ (b k)).coeff i : ℂ)
  let F := fun i => ((symbolMap p q θ (WithLp.ofLp u)).coeff i : ℂ)
  obtain ⟨l,hl'⟩ := eventually_atTop.mp (he.and (hg.eventually (eventually_gt_atTop 0)))
  let z := fun k => k+l
  have hz : Tendsto z atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_right k l) tendsto_id
  have ht' (k) := hl' (z k) (Nat.le_add_left l k)
  refine symbol_contradiction (p+q+1) (fun k j => (x (z k) j : ℂ)) (f ∘ z) F
    (fun j hj => Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((symbol_limit p q θ v u hv ⟨j,hj⟩).comp hz))
    ⟨i,hi,Complex.ofReal_ne_zero.mpr hi'⟩ (n ∘ z) (N ∘ z) ?_ ?_
    (fun k => Real.sqrt (g (n (z k)))⁻¹) (fun k => A*T (z k)+1) (e ∘ z) ?_ ?_ ?_ ?_ ?_
    (he0.comp hz) (hz.eventually he')
  · intro k
    simp only [Function.comp_apply,N]
    have := (ht' k).1.1
    omega
  · intro k
    simpa [x,a] using congrArg Complex.ofReal (direction_energy _ φ hI (n (z k)) (ht' k).2).1
  · filter_upwards [(hn.comp hz).eventually (eventually_ge_atTop (p+q))] with k h using Nat.succ_le_succ h
  · filter_upwards [hz.eventually hedge] with k h
    intro j hj
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact h.1 j hj
  · filter_upwards [hz.eventually hedge] with k h
    intro j hj
    rw [Complex.norm_real,Real.norm_eq_abs]
    apply h.2
    simp only [Function.comp_apply,N] at hj
    have := (ht' k).1.1
    omega
  · simpa using (tendsto_inv_atTop_zero.comp (hg.comp hz)).sqrt
  · intro t ht0 ht1
    apply tail_zero (N ∘ z) (T ∘ z) (ht.comp hz) _ A t ha.le ht0 ht1
    exact Eventually.of_forall fun k => by
      simp only [Function.comp_apply,N]
      have := (ht' k).1.1
      omega

-- Lemma 3, main.tex 223–258. Arbitrary plant paths, arbitrary positive
-- definite initial information matrix, information updated by LS.
theorem lemma_three_general (p q : ℕ) (θ : Vec (p+(q+1)))
    (hPlantMin : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q θ)).map Complex.ofRealHom).eval z ≠ 0)
    (I : Mat (p+(q+1))) (hI : I.PosDef)
    (Y U : Signal) (w : ℕ → ℝ)
    (hplant : ∀ n : ℕ, polynomialFilter (1-impulseOutputPolynomial p q θ) Y n =
      polynomialFilter (impulseInputPolynomial p q θ) U n + extendZero w n) (V : ℝ) (hv : 0 < V) (h : NoiseLaw (p+q) w V) :
    let φ := physicalSignalRegressor p q Y U
    let g := gain I φ
    let L := fun i => smallestEigenvalue (by omega) (information I φ i)
      (information_positive_all _ φ hI i).isHermitian
    let H := fun n => (Finset.range (n+1)).sup' (by simp) (fun i => if i < n then g i else 0)
    ∀ A B C : ℝ, 0 < A → 0 < B → 0 < C →
      ∀ᶠ n : ℕ in atTop, regressorEnergy φ (2*n) ≤ A*n → L (2*n) ≤ B*Real.log n → C*H n < Real.log n := by
  have hB : impulseInputPolynomial p q θ ≠ 0 := by
    intro hz
    rw [input_polynomial_ofFn] at hz
    have h0 := hPlantMin 0 (by simp)
    unfold GramCov.GrowthState.trueInputCoefficients at h0
    rw [hz] at h0
    simp at h0
  obtain ⟨W,hW,hE⟩ := h.energy hv
  have hd := general_path_direction p q θ Y U w hplant V hv h
  intro φ g L H A B C ha hb hc'
  rw [eventually_atTop]
  by_contra! h
  choose t ht he hl hh using h
  have ht' : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_id
  obtain ⟨v,u,j,hj,hv,hu,hv'⟩ := minimal_projection (by omega) _ hI φ (fun k => 2*t k)
  let T := t ∘ j
  have hT := ht'.comp hj.tendsto_atTop
  obtain ⟨n,hn,hg,hg'⟩ := maximizing_times g T hT C hc' (Eventually.of_forall fun k => hh (j k))
  refine general_selected p q θ I hI Y U w hplant W hW hE (V/2) (by positivity) hB (v ∘ j) u hv hu
    (fun k => (hv' (j k)).1) T n hT hn A B (B*C) ha hb (by positivity) hd hg ?_
  filter_upwards [hg'] with k hk
  exact ⟨hk.1,he (j k), (hv' (j k)).2.trans (hl (j k)), by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hk.2 hb.le⟩

end TAC
