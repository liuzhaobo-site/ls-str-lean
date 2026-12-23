import TAC.HistoryDirection
import TAC.Direction
namespace TAC
open Polynomial GramCov.SourceWeak Paper002 Matrix Filter MeasureTheory
open scoped ProbabilityTheory

-- main.tex 216–238. Include zero coefficients through the full model order.
theorem padded_filter (m j : ℕ) (P : ℝ[X]) (hp : P.natDegree ≤ m) (x : ℕ → ℝ) :
    polynomialFilter P (extendZero x) ((m+j:ℕ):ℤ) =
      ∑ i : Fin (m+1), P.coeff i.val * x (m+j-i.val) := by
  rw [polynomial_filter_coefficients,Fin.sum_univ_eq_sum_range (fun i => P.coeff i * x (m+j-i))]
  refine Eq.trans (Finset.sum_congr rfl ?_) (Finset.sum_subset
    (Finset.range_mono (Nat.succ_le_succ hp)) ?_)
  · intro i hi
    have := Finset.mem_range.mp hi
    rw [show ((m+j:ℕ):ℤ)-i = ((m+j-i:ℕ):ℤ) by omega]
    simp [extendZero,not_lt.mpr (Int.natCast_nonneg _)]
  · intro i _ hi
    rw [coeff_eq_zero_of_natDegree_lt (by simp at hi; omega),zero_mul]

theorem reverse_window (m j : ℕ) (P : ℝ[X]) (hp : P.natDegree ≤ m) (x : ℕ → ℝ) :
    (fun i : Fin (m+1) => x (j+(m-i.val))) ⬝ᵥ (fun i => P.coeff i.val) =
      polynomialFilter P (extendZero x) ((m+j:ℕ):ℤ) := by
  rw [padded_filter m j P hp,dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm,show j+(m-i.val) = m+j-i.val by omega]

-- main.tex 228–238. Uniform in both projected signals and all three filters.
theorem window_noise_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hw : ∀ n,Measurable[F (n+1)] (w n)) (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (hmean : ∀ n, μ[w n|F n] =ᵐ[μ] fun _ => 0)
    (m : ℕ) :
    let sq := fun P : ℝ[X] => coordinateSquare (fun i : Fin (m+1) => P.coeff i.val)
    ∀ᵐ ω ∂μ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (Z P Q : ℝ[X]) (x y : ℕ → ℝ), Z.natDegree ≤ m → P.natDegree ≤ m → Q.natDegree ≤ m →
      (∀ j : ℕ, m ≤ j → polynomialFilter P (extendZero x) j - polynomialFilter Q (extendZero y) j =
        polynomialFilter Z (extendZero (fun i => w i ω)) j) →
      c * sq Z * N ≤ 2 * (sq P * (↑(m+1:ℕ) * ∑ i ∈ Finset.range (m+N), x i^2) +
        sq Q * (↑(m+1:ℕ) * ∑ i ∈ Finset.range (m+N), y i^2)) := by
  intro sq
  have hi : Function.Injective (fun i : Fin (m+1) => m-i.val) := by
    intro a b hab
    simp only at hab
    omega
  filter_upwards [noise_direction_bound μ F w hw σ ν hσ hν hvar hhigh hmean (m+1)
    (Nat.succ_pos _) _ hi] with ω h
  obtain ⟨c,hc,hb⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [hb] with N hn
  intro Z P Q x y hz hp hq he
  refine hn (fun i => Z.coeff i.val) (fun i => P.coeff i.val) (fun i => Q.coeff i.val)
    x y m Fin.val (fun i => by omega) ?_
  intro j _
  rw [reverse_window m j Z hz (fun i => w i ω),← he _ (Nat.le_add_right m j),
    padded_filter m j P hp,padded_filter m j Q hq]

open Paper002.Moment.BurstWindow
-- main.tex 228–238. Specialization to the closed trajectory.
theorem plant_direction_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hw : ∀ n,Measurable[F (n+1)] (w n)) (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (hmean : ∀ n, μ[w n|F n] =ᵐ[μ] fun _ => 0)
    (p q : ℕ) (truth : Vec (p+(q+1))) (s : ClosedState p q) (r : ℕ → Ω → ℝ) :
    let m := p+q
    let sq := fun P : ℝ[X] => coordinateSquare (fun i : Fin (m+1) => P.coeff i.val)
    let A := 1-impulseOutputPolynomial p q truth
    let B := impulseInputPolynomial p q truth
    let D := fun x => -impulseOutputPolynomial p q x
    let J := impulseInputPolynomial p q
    let T := fun x => A*J x-B*D x
    let f := fun ω i x => closedTrajectory p q truth s (fun l => r l ω) (fun l => w l ω) i ⬝ᵥ x
    ∀ᵐ ω ∂μ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ a v,
      c * sq (D a*J v-J a*D v) * N ≤
        2 * (sq (T a) * (↑(m+1:ℕ) * ∑ i ∈ Finset.range (m+N), (f ω i v)^2) +
        sq (T v) * (↑(m+1:ℕ) * ∑ i ∈ Finset.range (m+N), (f ω i a)^2)) := by
  intro m sq A B D J T f
  have hd (x y) : (D x*J y).natDegree ≤ m :=
    natDegree_mul_le.trans (Nat.add_le_add (lag_degrees p q x).1 (lag_degrees p q y).2)
  have ht (x) : (T x).natDegree ≤ m := by
    have hA : A.natDegree ≤ p := by
      have h := (lag_degrees p q truth).1
      rw [natDegree_neg] at h
      exact (natDegree_sub_le _ _).trans (max_le (by simp) h)
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add hA (lag_degrees p q x).2))
      (by rw [mul_comm]; exact hd x truth))
  filter_upwards [window_noise_bound μ F w hw σ ν hσ hν hvar hhigh hmean m] with ω h
  obtain ⟨c,hc,hb⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [hb] with N hn
  intro a v
  exact hn (D a*J v-J a*D v) (T a) (T v) (fun i => f ω i v) (fun i => f ω i a)
    ((natDegree_sub_le _ _).trans (max_le (hd a v) (by rw [mul_comm]; exact hd v a)))
    (ht a) (ht v) (trajectory_direction p q truth a v s (fun l => r l ω) (fun l => w l ω))
end TAC
