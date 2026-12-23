import TAC.Local9
import TAC.Restart8
import TAC.GramNew
namespace TAC
open Paper002 Paper002.Moment.BurstWindow Matrix MeasureTheory Filter Finset
open scoped MatrixOrder ProbabilityTheory
set_option maxHeartbeats 1700000

-- main.tex 521–530. Scalarize simultaneous matrix order in any direction.
theorem window_scalar {d h : ℕ} (v : ℕ → Vec d) (A : ℕ → Matrix (Fin d) (Fin h) ℝ)
    (X : ℕ → Vec d) (T : ℕ) (c R : ℝ)
    (hm : (∑ t ∈ Ico h T, (c • (vecMulVec (v (t-h)) (v (t-h)) +
      A (t-h) * (A (t-h))ᵀ) - vecMulVec (X (t-h)) (X (t-h)))) ≤ R • (1:Mat d))
    (x : Vec d) :
    c * (∑ j ∈ range (T-h), ((x ⬝ᵥ v j)^2 + coordinateSquare ((A j)ᵀ *ᵥ x))) ≤
      R * coordinateSquare x + ∑ j ∈ range (T-h), (x ⬝ᵥ X j)^2 := by
  have hv (z : Vec d) : x ⬝ᵥ (vecMulVec z z *ᵥ x) = (x ⬝ᵥ z)^2 := by
    rw [vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul,dotProduct_comm z,sq]
  have ha (j : ℕ) : x ⬝ᵥ ((A j * (A j)ᵀ) *ᵥ x) = coordinateSquare ((A j)ᵀ *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct,sq,coordinateSquare]
  have hx : x ⬝ᵥ x = coordinateSquare x := by simp only [dotProduct,sq,coordinateSquare]
  have hd := (Matrix.le_iff.mp hm).2 x
  rw [Finset.sum_Ico_eq_sum_range] at hd
  simp only [star_trivial,sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,smul_eq_mul,
    one_mulVec,hx,Matrix.sum_mulVec,dotProduct_sum,Nat.add_sub_cancel_left,add_mulVec,
    dotProduct_add,hv,ha,sum_sub_distrib,← Finset.mul_sum] at hd
  linarith

-- main.tex 496–530, 561–566. The second exit test controls the true parameter error.
theorem small_before {d : ℕ} (e : Vec d) (A : Mat d) (δ L : ℝ) (hδ : δ ≤ 1)
    (hd : 0 ≤ δ) (hl : 0 < L) (ha : L*coordinateSquare e ≤ energy A e)
    (he : energy A e < δ^2*L/4) : ‖e‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_
  intro i
  have hi : e i ^ 2 ≤ coordinateSquare e :=
    single_le_sum (f:=fun j => e j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hx : e i ^ 2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ hl
    nlinarith only [mul_le_mul_of_nonneg_left hi hl.le,ha,he,hl,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hδ 2) hl.le]
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith

-- main.tex 492–530. Real restart with the pre-exit energy test.
theorem stopped_window (p q : ℕ) (θ : Vec (p+(q+1))) (hh : 0<p+q) (s σ : ℝ) (k : ℕ)
    (hs : 2<s) (hσ : 0<σ^2) :
    let d := p+(q+1)
    let h := p+q
    ∃ c R : ℝ, 0<c ∧ 0≤R ∧
    ∀ {Ω : Type*} [_m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j))
      (u : ClosedState p q) (N : ℕ),
      let F := fullReferenceFiltration r w hr hw
      (∀ j, μ[w j | F j] =ᵐ[μ] fun _ => 0) →
      (∀ j, positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal (w j ω^2))
        =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) →
      ∃ C : Set Ω, MeasurableSet C ∧
        ((fun _ => (7:ℝ)/8) ≤ᵐ[μ] μ[C.indicator (fun _ => (1:ℝ))|F N]) ∧
        ∀ ω ∈ C, ω ∈ levels μ r w hr hw s k →
        let u' := closedRun p q θ u (fun i => r i ω) (fun i => w i ω) N
        let a := fun j => (closedRun p q θ u' (fun i => r (N+i) ω) (fun i => w (N+i) ω) j).1.1
        let v := referenceRow p q θ (fun i => r (N+i) ω)
        let A := fun j => noiseRow p q (a j)
        let X := fun j => v j + A j *ᵥ (fun i => w (N+(j+i.val)) ω)
        ∀ (T : ℕ) (δ : ℝ) (ℓ : ℕ → ℝ) (B : ℕ → Mat d),
        0 ≤ δ → δ ≤ 1 → (∀ j, 0 < ℓ j) →
        (∀ j < T, ℓ j * coordinateSquare (a j-θ) ≤ energy (B j) (a j-θ)) →
        (∀ j < T, energy (B j) (a j-θ) < δ^2*ℓ j/4) →
        ∀ x : Vec d,
        c * (∑ j ∈ range (T-h), ((x ⬝ᵥ v j)^2 + coordinateSquare ((A j)ᵀ *ᵥ x))) ≤
          R * coordinateSquare x + ∑ j ∈ range (T-h), (x ⬝ᵥ X j)^2 := by
  intro d h
  obtain ⟨c,R,hc,hR,hu⟩ := closed_window p q θ hh s σ k hs hσ
  refine ⟨c,R,hc,hR,?_⟩
  intro Ω m μ inst r w hr hw u N F hm hv
  obtain ⟨C,hC,hp,he⟩ := hu μ r w hr hw u N hm hv
  refine ⟨C,hC,hp,?_⟩
  intro ω hω hg u' a v A X T δ ℓ B hd hd1 hl hb ha x
  have heq (j) : a j = (closedRun p q θ u (fun i => r i ω) (fun i => w i ω) (N+j)).1.1 := by
    unfold a u'
    rw [run_tail]
  have hx := he ω hω hg T (by
    intro j hj
    simp only [← heq j]
    exact small_before _ _ δ _ hd1 hd (hl j) (hb j (by omega)) (ha j (by omega)))
  apply window_scalar v A X T c R _ x
  simp only [X,A,v,heq]
  exact hx
end TAC
