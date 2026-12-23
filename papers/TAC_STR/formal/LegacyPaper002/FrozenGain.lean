import LegacyPaper002.FrozenVariation

set_option autoImplicit false
open Matrix Polynomial Set
namespace Paper002.Moment

noncomputable def frozenGainSet {q : ℕ} (b : Vec q) (δ : ℝ) (r : ℕ → ℝ) (j : ℕ)
    (K : EuclideanSpace ℝ (Fin q)) : Set ℝ :=
  {y | ∃ (θ : EuclideanSpace ℝ (Fin q)) (m : ℤ), ‖θ-WithLp.toLp 2 b‖ ≤ δ ∧
    (j:ℤ)-(q:ℤ)+1 ≤ m ∧ m ≤ j ∧ y=|fderiv ℝ (frozenScalarTime r m) θ K|}

noncomputable def frozenGain {q : ℕ} (b : Vec q) (δ : ℝ) (r : ℕ → ℝ) (j : ℕ)
    (K : EuclideanSpace ℝ (Fin q)) : ℝ := sSup (frozenGainSet b δ r j K)

theorem frozen_gain_bounded {q : ℕ} (b : Vec q) (δ : ℝ) (r : ℕ → ℝ) (j : ℕ)
    (K : EuclideanSpace ℝ (Fin q)) (Z : ℝ)
    (hZ : ∀ (θ : EuclideanSpace ℝ (Fin q)), ‖θ-WithLp.toLp 2 b‖ ≤ δ →
      ∀ m : ℤ, (j:ℤ)-(q:ℤ)+1 ≤ m → m ≤ j → (fderiv ℝ (frozenScalarTime r m) θ K)^2 ≤ Z) :
    BddAbove (frozenGainSet b δ r j K) := by
  refine ⟨Z+1,?_⟩
  rintro y ⟨θ,m,hθ,hmj,hjm,rfl⟩
  have hh := hZ θ hθ m hmj hjm
  have hs := sq_nonneg (|fderiv ℝ (frozenScalarTime r m) θ K|-1)
  nlinarith [sq_abs (fderiv ℝ (frozenScalarTime r m) θ K)]

theorem frozen_gain_variation {q : ℕ} (b : Vec q) (δ : ℝ) (r : ℕ → ℝ) (j : ℕ)
    (θ K : EuclideanSpace ℝ (Fin q)) (v : ℝ)
    (hθ : ‖θ-WithLp.toLp 2 b‖ ≤ δ) (hnew : ‖θ+v • K-WithLp.toLp 2 b‖ ≤ δ)
    (hnonzero : ∀ z : EuclideanSpace ℝ (Fin q), ‖z-WithLp.toLp 2 b‖ ≤ δ →
      (parameterPolynomial z).coeff 0 ≠ 0)
    (hbdd : BddAbove (frozenGainSet b δ r j K))
    (m : ℤ) (hmj : (j:ℤ)-(q:ℤ)+1 ≤ m) (hjm : m ≤ j) :
    |frozenScalarTime r m (θ+v • K)-frozenScalarTime r m θ| ≤ frozenGain b δ r j K*|v| := by
  have hseg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖θ+t • (v • K)-WithLp.toLp 2 b‖ ≤ δ := by
    have hh := (convex_closedBall (WithLp.toLp 2 b) δ).add_smul_sub_mem
      (show θ ∈ Metric.closedBall (WithLp.toLp 2 b) δ by simpa only [Metric.mem_closedBall,dist_eq_norm] using hθ)
      (show θ+v • K ∈ Metric.closedBall (WithLp.toLp 2 b) δ by simpa only [Metric.mem_closedBall,dist_eq_norm] using hnew) ht
    simpa only [add_sub_cancel_left,Metric.mem_closedBall,dist_eq_norm] using hh
  apply frozen_scalar_variation θ K v (frozenGain b δ r j K) r m
  · intro t ht
    exact hnonzero _ (hseg t ht)
  · intro t ht
    exact le_csSup hbdd ⟨θ+t • (v • K),m,hseg t ⟨ht.1,ht.2.le⟩,hmj,hjm,rfl⟩

end Paper002.Moment
