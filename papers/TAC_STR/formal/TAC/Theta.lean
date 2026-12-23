import TAC.Symbol
namespace TAC
open Polynomial Paper002 Paper002.Moment.BurstWindow Matrix Filter
open scoped Topology
variable (p q : ℕ) (θ : Vec (p+(q+1)))

-- main.tex 239–243. The theta projection in the finite-window estimate.
theorem theta_identity (v : Vec (p+(q+1))) :
    symbolMap p q θ θ = impulseInputPolynomial p q θ ∧
    -impulseOutputPolynomial p q θ * impulseInputPolynomial p q v -
      impulseInputPolynomial p q θ * (-impulseOutputPolynomial p q v) =
        symbolMap p q θ v - impulseInputPolynomial p q v := by
  simp only [symbolMap,LinearMap.coe_mk,AddHom.coe_mk]
  constructor <;> ring

theorem projection_sum {d : ℕ} (φ : ℕ → Vec d) (x : Vec d) (N : ℕ) :
    (∑ i ∈ Finset.range N, (φ i ⬝ᵥ x)^2) ≤ regressorEnergy φ N * coordinateSquare x := by
  rw [regressorEnergy,add_mul,Finset.sum_mul]
  exact (Finset.sum_le_sum fun i _ => dot_square_coordinate_bound (φ i) x).trans
    (le_add_of_nonneg_left (by rw [one_mul]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _))

-- main.tex 239–243. Normalize by the observation time.
theorem theta_scale (c B D M A X Y S Z t N E : ℝ)
    (hc : 0 < c) (hb : 0 ≤ B) (hd : 0 ≤ D) (hm : 0 ≤ M) (ha : 0 ≤ A)
    (hs : 0 ≤ S) (hz : 0 ≤ Z) (ht : 0 < t) (hn : t ≤ N)
    (he : 0 ≤ E) (hv : X ≤ B * E) (hw : Y ≤ A*t)
    (h : c*Z*N ≤ 2*(M*(D*X)+S*(D*Y))) :
    Z ≤ (2*D*(M*B+A)/c)*(E/t+S) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  apply le_of_mul_le_mul_right _ ht
  have h1 := mul_le_mul_of_nonneg_left hv (show 0 ≤ M*D by positivity)
  have h2 := mul_le_mul_of_nonneg_left hw (show 0 ≤ S*D by positivity)
  have h3 := mul_le_mul_of_nonneg_left hn (show 0 ≤ c*Z by positivity)
  rw [mul_assoc (2*D*(M*B+A)),add_mul,div_mul_cancel₀ _ ht.ne']
  nlinarith only [h,h1,h2,h3,show 0 ≤ D*M*B*S*t by positivity,show 0 ≤ D*A*E by positivity]

-- main.tex 239–243. Coefficient convergence for the physical symbol.
theorem symbol_limit (v : ℕ → EuclideanSpace ℝ (Fin (p+(q+1))))
    (u : EuclideanSpace ℝ (Fin (p+(q+1)))) (hv : Tendsto v atTop (𝓝 u))
    (i : Fin (p+q+1)) :
    Tendsto (fun k => (symbolMap p q θ (WithLp.ofLp (v k))).coeff i.val)
      atTop (𝓝 ((symbolMap p q θ (WithLp.ofLp u)).coeff i.val)) := by
  exact ((PiLp.continuous_apply 2 (fun _ : Fin (p+q+1) => ℝ) i).tendsto _).comp (((symbolOp p q θ).continuous.tendsto u).comp hv)

theorem input_limit (v : ℕ → EuclideanSpace ℝ (Fin (p+(q+1))))
    (u : EuclideanSpace ℝ (Fin (p+(q+1)))) (hv : Tendsto v atTop (𝓝 u))
    (i : Fin (q+1)) :
    Tendsto (fun k => (impulseInputPolynomial p q (WithLp.ofLp (v k))).coeff i.val)
      atTop (𝓝 ((impulseInputPolynomial p q (WithLp.ofLp u)).coeff i.val)) := by
  simp only [input_polynomial_ofFn,ofFn_coeff_eq_val_of_lt _ i.isLt]
  exact ((PiLp.continuous_apply 2 (fun _ : Fin (p+(q+1)) => ℝ) (Fin.natAdd p i)).tendsto _).comp hv

theorem symbol_degree (x : Vec (p+(q+1))) : (symbolMap p q θ x).natDegree ≤ p+q := by
  have hA : (1-impulseOutputPolynomial p q θ).natDegree ≤ p := by
    have h := (lag_degrees p q θ).1
    rw [natDegree_neg] at h
    exact (natDegree_sub_le _ _).trans (max_le (by simp) h)
  exact (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add hA (lag_degrees p q x).2))
    (natDegree_mul_le.trans ((Nat.add_le_add (lag_degrees p q θ).2 (lag_degrees p q x).1).trans
      (Nat.add_comm q p).le)))

-- main.tex 239–243. Exclude the zero limit using only the theta inequality.
theorem symbol_survives (v : ℕ → EuclideanSpace ℝ (Fin (p+(q+1))))
    (u : EuclideanSpace ℝ (Fin (p+(q+1)))) (hv : Tendsto v atTop (𝓝 u)) (hu : ‖u‖ = 1)
    (hB : impulseInputPolynomial p q θ ≠ 0) (C : ℝ)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ k in atTop, coordinateSquare (coeffVector (p+q)
      (symbolMap p q θ (WithLp.ofLp (v k)) - impulseInputPolynomial p q (WithLp.ofLp (v k)))) ≤
      C*(e k + coordinateSquare (coeffVector (p+q) (symbolMap p q θ (WithLp.ofLp (v k)))))) :
    ∃ i < p+q+1, (symbolMap p q θ (WithLp.ofLp u)).coeff i ≠ 0 := by
  let a : Vec p := fun i => u (Fin.castAdd (q+1) i)
  let b : Vec (q+1) := fun i => u (Fin.natAdd p i)
  have h1 : coordinateSquare a + coordinateSquare b = 1 := by
    have hx := coordinate_square_euclidean (WithLp.ofLp u)
    rw [coordinateSquare,Fin.sum_univ_add,WithLp.toLp_ofLp,hu,one_pow] at hx
    exact hx
  have eq : (1-impulseOutputPolynomial p q θ)*ofFn (q+1) b -
      impulseInputPolynomial p q θ*(-X*ofFn p a) = symbolMap p q θ (WithLp.ofLp u) := by
    simp only [symbolMap,LinearMap.coe_mk,AddHom.coe_mk]
    rw [input_polynomial_ofFn p q (WithLp.ofLp u),output_polynomial_ofFn p q (WithLp.ofLp u),← neg_mul]
    rfl
  have hs : symbolMap p q θ (WithLp.ofLp u) ≠ 0 := by
    rw [← eq]
    refine nonzero_symbol a b h1 _ _ hB C (p+q+1) ?_
    intro i
    rw [eq,show ofFn (q+1) b = _ from (input_polynomial_ofFn p q (WithLp.ofLp u)).symm,coeff_sub]
    have ht := symbol_limit p q θ v u hv
    have hl := ((ht ⟨i.val,by omega⟩).sub (input_limit p q v u hv i)).pow 2
    have hr := (he.add (tendsto_finset_sum Finset.univ (fun j _ => (ht j).pow 2))).const_mul C
    rw [zero_add] at hr
    refine le_of_tendsto_of_tendsto hl hr ?_
    filter_upwards [h] with k hk
    have hx := Finset.single_le_sum (f := fun j : Fin (p+q+1) =>
      ((symbolMap p q θ (WithLp.ofLp (v k)) - impulseInputPolynomial p q (WithLp.ofLp (v k))).coeff j.val)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨i.val,by omega⟩ : Fin (p+q+1)))
    simpa only [coeff_sub] using hx.trans hk
  exact ⟨_,Nat.lt_succ_of_le (symbol_degree p q θ (WithLp.ofLp u)),by
    rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hs⟩
end TAC
