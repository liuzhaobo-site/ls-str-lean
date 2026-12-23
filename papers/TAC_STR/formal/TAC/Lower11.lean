import TAC.Mixed11
import TAC.Scale10
import TAC.TestBound9
import TAC.HardyJoin9
import TAC.TestNormal9
namespace TAC.Blocks
open Matrix Paper002 Paper002.Moment.BurstWindow Real Finset
set_option maxHeartbeats 2000000
noncomputable section

def rightTerm {d : ℕ} (v : Vec d) (z : ℕ → Vec d) (w : ℕ → ℝ) (D : ℕ → Vec d)
    (t : ℕ) : Vec d := fun i => ∑ j ∈ range t, (v ⬝ᵥ z j + w j)*D j i

-- main.tex 460–488. Apply Schur twice to each coordinate, with no dimension-free claim.
theorem schur_terms (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (hi : s.1.2.PosDef) (r w : ℕ → ℝ) (L : ℝ)
    (V : Mat (p+(q+1)) → Vec (p+(q+1))) (hv : optimal9 p q θ V)
    (N T : ℕ) (hn : 0 < N) (C : ℝ) (hc : 0 ≤ C) (D : ℕ → Vec (p+(q+1))) :
    let A := comparison9 p q θ s r L
    let v := fun i => V (A i)
    let z := ideal9 p q θ s r
    (∀ i, N ≤ i → i < T → energy (A i) (v i) + (∑ k ∈ range i,w k^2) ≤ C*i) →
    (∑ k ∈ range T, coordinateSquare (D k)) ≤ C*clock9 L T →
    (∑ t ∈ (range T).filter (N ≤ ·),
      ((clock9 L t)^2*coordinateSquare (v t) + coordinateSquare (rightTerm (v t) z w D t))/(t:ℝ)^2) ≤
      (p+(q+1):ℕ)*(24*C*(1+2*C))*clock9 L T := by
  intro A v z hb hd
  have hs := physical_schur p q θ s hi r w L V hv N T hn C hc hb
  let S := (range T).filter (N ≤ ·)
  have h (i : Fin (p+(q+1))) :
      (∑ t ∈ S, ((clock9 L t)^2 * (v t i)^2 + (rightTerm (v t) z w D t i)^2)/(t:ℝ)^2) ≤
        24*C*(1+2*C)*clock9 L T := by
    have hx := hs (Pi.single i 1) 0 0
    have hy := hs 0 (fun j => D j i) (fun j => D j i)
    have hz : coordinateSquare (Pi.single i 1) = 1 := by
      simp [coordinateSquare,Pi.single_apply,ite_pow]
    simp only [dotProduct_single,mul_one,hz,Pi.zero_apply,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      sum_const_zero,add_zero,mul_pow] at hx
    have h0 : coordinateSquare (0 : Vec (p+(q+1))) = 0 := by simp [coordinateSquare]
    simp only [h0,dotProduct_zero,mul_zero,zero_add,← sum_add_distrib,← add_mul] at hy
    have hu : (∑ j ∈ range T, D j i ^ 2) ≤ C*clock9 L T := by
      refine le_trans (sum_le_sum fun j _ => ?_) hd
      exact single_le_sum (f:=fun k => D j k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    simp only [add_div,sum_add_distrib]
    refine (add_le_add hx hy).trans ?_
    rw [sum_add_distrib]
    linarith [mul_le_mul_of_nonneg_left hu hc]
  have hb' := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_comm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb'
  simp only [← sum_div,sum_add_distrib,← mul_sum] at hb'
  simpa only [coordinateSquare,S,mul_assoc] using hb'

-- main.tex 451–489. The pointwise bound is used only before the selected horizon.
theorem physical_lower_sum (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (hi : s.1.2.PosDef) (r w : ℕ → ℝ) (L σ δ : ℝ)
    (V : Mat (p+(q+1)) → Vec (p+(q+1))) (hv : optimal9 p q θ V)
    (N T : ℕ) (hn : 0 < N) (C : ℝ) (hc : 0 ≤ C) (D : ℕ → Vec (p+(q+1))) :
    let A := comparison9 p q θ s r L
    let v := fun i => V (A i)
    let z := ideal9 p q θ s r
    let u := fun j => if j = 0 then (0:ℝ) else w (j-1)
    let Z := fun t => ‖Arx.nv p q θ ((closedRun p q θ s r w t).1.1-θ)‖
    let W := test9 p q θ s r w L V
    let c := min (1/3) (σ^4/32*((1/4)/log 2)) / 4
    let B := (p+(q+1):ℕ)*(24*C*(1+2*C))
    mass σ L N W →
    (∀ i, N ≤ i → i < T → energy (A i) (v i) + (∑ k ∈ range i,u k^2) ≤ C*i) →
    (∑ k ∈ range T, coordinateSquare (D k)) ≤ C*clock9 L T →
    (∀ t, N ≤ t → t < T →
      (t:ℝ)^2 * W t ^ 2 ≤ C*((t:ℝ)^2*Z t ^ 2 + δ^2*((clock9 L t)^2*coordinateSquare (v t) +
        coordinateSquare (rightTerm (v t) z u D t)))) →
    2*C*δ^2*B ≤ c →
    c/2*clock9 L T ≤ L + C*∑ t ∈ range T, (Z t)^2 := by
  intro A v z u Z W c B hm hb hd he hδ
  let S := (range T).filter (N ≤ ·)
  let X := fun t => ((clock9 L t)^2*coordinateSquare (v t) +
        coordinateSquare (rightTerm (v t) z u D t))/(t:ℝ)^2
  have hs : (∑ t ∈ S, X t) ≤ B * clock9 L T :=
    schur_terms p q θ s hi r u L V hv N T hn C hc D hb hd
  have ht : (∑ t ∈ S, W t^2) ≤ ∑ t ∈ S, (C*Z t^2+C*δ^2*X t) := by
    refine sum_le_sum fun t ht => ?_
    obtain ⟨ht,hN⟩ := mem_filter.mp ht
    have hp : 0 < (t:ℝ)^2 := pow_pos (by exact_mod_cast hn.trans_le hN) _
    apply le_of_mul_le_mul_left _ hp
    refine (he t hN (mem_range.mp ht)).trans_eq ?_
    unfold X
    have hne : (t:ℝ) ≠ 0 := by exact_mod_cast (hn.trans_le hN).ne'
    field_simp [hne]
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  have hu : (∑ t ∈ S,Z t^2) ≤ ∑ t ∈ range T,Z t^2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hw : c*clock9 L T ≤ L + ∑ t ∈ S, W t^2 := hm T
  have hl : 0 ≤ clock9 L T := by unfold clock9; positivity
  linarith only [ht,hw,mul_le_mul_of_nonneg_left hu hc,
    mul_le_mul_of_nonneg_left hs (mul_nonneg hc (sq_nonneg δ)),
    mul_le_mul_of_nonneg_right hδ hl]

-- main.tex 419–456. Split off the right perturbation and absorb the left term.
theorem error_square {d : ℕ} (t : ℕ) (v e : Vec d) (z D : ℕ → Vec d)
    (w : ℕ → ℝ) (W Z δ L C H X : ℝ) (hc : 1 ≤ C)
    (he : coordinateSquare e ≤ δ^2)
    (hX : X^2 ≤ C*δ^2*L^2*coordinateSquare v)
    (hH : H^2 ≤ C*((t:ℝ)^2*Z^2 + δ^2*L^2*coordinateSquare v))
    (h : t*W = H + X + ∑ j ∈ range t, (v ⬝ᵥ z j + w j)*(D j ⬝ᵥ e)) :
    (t:ℝ)^2*W^2 ≤ 6*C*((t:ℝ)^2*Z^2 + δ^2*(L^2*coordinateSquare v +
        coordinateSquare (rightTerm v z w D t))) := by
  let R := rightTerm v z w D t
  have hr : (∑ j ∈ range t, (v ⬝ᵥ z j + w j)*(D j ⬝ᵥ e)) = R ⬝ᵥ e := by
    simp only [R,rightTerm,dotProduct,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [sum_comm]
  have hp : 0 ≤ coordinateSquare R := sum_nonneg fun _ _ => sq_nonneg _
  have hu := (dot_square_coordinate_bound R e).trans (mul_le_mul_of_nonneg_left he hp)
  rw [← mul_pow,h,hr]
  have hv : 0 ≤ C*(t:ℝ)^2*Z^2 := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
  change (H + X + R ⬝ᵥ e)^2 ≤ 6*C*((t:ℝ)^2*Z^2 + δ^2*(L^2*coordinateSquare v + coordinateSquare R))
  linarith only [sq_nonneg (H-X),sq_nonneg (H-R ⬝ᵥ e),sq_nonneg (X-R ⬝ᵥ e),hH,hX,hu,hv,
    mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg δ) hp),mul_nonneg (sq_nonneg δ) hp]

-- main.tex 425–431. The projection of the left perturbation is controlled by
-- the mixed score and the information energy on the same stopped prefix.
theorem left_perturbation {d : ℕ} (t : ℕ) (v e : Vec d) (φ D : ℕ → Vec d)
    (w : ℕ → ℝ) (M : Mat d) (hi : M.PosDef) (δ L C : ℝ)
    (hd : (∑ j ∈ range t, coordinateSquare (D j)) ≤ C*L)
    (hm : coordinateSquare (∑ j ∈ range t, w j • D j) ≤ C*δ^6*L^2)
    (he : energy (information M φ t) e ≤ δ^3*L) :
    (∑ j ∈ range t, (v ⬝ᵥ D j)*((φ j ⬝ᵥ e)-w j))^2 ≤
      2*C*(δ^3+δ^6)*L^2*coordinateSquare v := by
  have hv : 0 ≤ coordinateSquare v := sum_nonneg fun _ _ => sq_nonneg _
  have h0 : 0 ≤ energy M e := by simpa [energy] using hi.posSemidef.2 e
  have hu : (∑ j ∈ range t,(φ j ⬝ᵥ e)^2) ≤ δ^3*L := by
    unfold energy at he h0
    rw [information_quadratic] at he
    linarith
  have hx : (∑ j ∈ range t,(v ⬝ᵥ D j)^2) ≤ coordinateSquare v * (C*L) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd hv)
    rw [mul_sum]
    exact sum_le_sum fun j _ => dot_square_coordinate_bound v (D j)
  have hy := (sum_mul_sq_le_sq_mul_sq (range t) (fun j => v ⬝ᵥ D j) (fun j => φ j ⬝ᵥ e)).trans
    (mul_le_mul hx hu (sum_nonneg fun _ _ => sq_nonneg _) ((sum_nonneg fun _ _ => sq_nonneg _).trans hx))
  have hz := (dot_square_coordinate_bound v _).trans (mul_le_mul_of_nonneg_left hm hv)
  rw [dotProduct_sum] at hz
  simp only [dotProduct_smul,smul_eq_mul,mul_comm (w _)] at hz
  simp only [mul_sub,sum_sub_distrib]
  linarith only [hy,hz,sq_nonneg ((∑ j ∈ range t,(v ⬝ᵥ D j)*(φ j ⬝ᵥ e)) +
    (∑ j ∈ range t,(v ⬝ᵥ D j)*w j))]

-- main.tex 434–445. The filtered scalar noise contributes at most O(t‖N_e‖).
theorem right_noise (p q : ℕ) (θ e v : Vec (p+(q+1))) (c w u : ℕ → ℝ)
    (hc : Summable fun n => |c n|) (t : ℕ) (z : ℕ → Vec (p+(q+1))) (C : ℝ)
    (hw : (∑ j ∈ range t,w j ^ 2) ≤ C*t)
    (hz : (∑ j ∈ range t,((v ⬝ᵥ z j)^2 + u j^2)) ≤ C*t) :
    let N := symbolMap p q θ e - impulseInputPolynomial p q e
    let f := fun j => PowerSeries.coeff j (PowerSeries.mk c * (N : PowerSeries ℝ))
    let D := (∑' j, |c j|)^2 * (((p+q:ℕ):ℝ)+1)
    (∑ j ∈ range t, (v ⬝ᵥ z j + u j)*PowerSeries.coeff j (PowerSeries.mk f*PowerSeries.mk w))^2 ≤
      2*D*C^2*t^2*‖Arx.nv p q θ e‖^2 := by
  intro N f D
  have hn : N.natDegree ≤ p+q := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (symbol_degree p q θ e) ((lag_degrees p q e).2.trans (Nat.le_add_left _ _)))
  obtain ⟨hs,hu⟩ := impulse_bound _ N hn c hc
  rw [coordinate_square_euclidean] at hu
  have hv : (∑' j, |f j|)^2 ≤ D * ‖Arx.nv p q θ e‖^2 := hu
  have hf := (GramCov.RecordMeasure.summable_convolution_prefix_energy f w hs t).trans
    (mul_le_mul hv hw (sum_nonneg fun _ _ => sq_nonneg _) ((sq_nonneg _).trans hv))
  have ha : (∑ j ∈ range t, (v ⬝ᵥ z j + u j)^2) ≤ 2*(C*t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    exact sum_le_sum fun j _ => by nlinarith [sq_nonneg (v ⬝ᵥ z j - u j)]
  refine (sum_mul_sq_le_sq_mul_sq (range t) (fun j => v ⬝ᵥ z j + u j)
    (fun j => PowerSeries.coeff j (PowerSeries.mk f*PowerSeries.mk w))).trans ?_
  refine (mul_le_mul ha hf (sum_nonneg fun _ _ => sq_nonneg _)
    ((sum_nonneg fun _ _ => sq_nonneg _).trans ha)).trans_eq ?_
  ring

-- main.tex 422–426. Both scores pair against the current estimate in the same metric.
theorem joint_pairing {d : ℕ} (A : Mat d) (ha : A.PosDef) (e x : Vec d) (δ L : ℝ)
    (hd : 0 ≤ δ) (hl : 0 ≤ L) (he : energy A e ≤ δ^2*L)
    (hx : energy A⁻¹ x ≤ δ^4*L) : |x ⬝ᵥ e| ≤ δ^3*L := by
  have h := inverse_quadratic_cauchy A x (A *ᵥ e) ha
  rw [show A⁻¹ *ᵥ (A *ᵥ e) = e by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul A
      (isUnit_iff_ne_zero.mpr (ne_of_gt ha.det_pos)),Matrix.one_mulVec],
    dotProduct_comm (A *ᵥ e) e] at h
  have hp : 0 ≤ energy A e := by simpa [energy] using ha.posSemidef.2 e
  have hq := h.trans (mul_le_mul hx he hp (by positivity))
  exact le_of_sq_le_sq (by rw [sq_abs]; linarith only [hq]) (by positivity)

-- main.tex 430–435. Polarization gives the cross term of the noise matrix.
theorem prior_error (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (r : ℕ → ℝ) (L : ℝ) (t : ℕ) (v e : Vec (p+(q+1))) (K δ : ℝ) :
    let A := comparison9 p q θ s r L t
    let z := ideal9 p q θ s r
    let Z := ‖Arx.nv p q θ e‖
    (v ⬝ᵥ (A *ᵥ e))^2 ≤ K*t^2*Z^2 →
    ‖Arx.nv p q θ v‖^2 ≤ K → coordinateSquare e ≤ δ^2 →
    (v ⬝ᵥ (s.1.2 *ᵥ e) + (∑ j ∈ range t, (v ⬝ᵥ z j)*(z j ⬝ᵥ e)))^2 ≤
      6*K*t^2*Z^2 + 3*δ^2*(clock9 L t)^2*coordinateSquare v := by
  intro A z Z hv hn he
  let B := noiseRow p q θ
  let x := v ⬝ᵥ (A *ᵥ e)
  let y := (t:ℝ)*((Bᵀ *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ e))
  let u := clock9 L t*(v ⬝ᵥ e)
  have hy : y^2 ≤ K*t^2*Z^2 := by
    have h := dot_square_coordinate_bound (Bᵀ *ᵥ v) (Bᵀ *ᵥ e)
    unfold B at h
    rw [Arx.row_norm,Arx.row_norm] at h
    unfold y B Z
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right hn (sq_nonneg _)))
      (sq_nonneg (t:ℝ))).trans_eq ?_
    ring
  have hu : u^2 ≤ δ^2*(clock9 L t)^2*coordinateSquare v := by
    unfold u
    rw [mul_pow]
    have h := (dot_square_coordinate_bound v e).trans (mul_le_mul_of_nonneg_left he
      (sum_nonneg fun _ _ => sq_nonneg _))
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
    ring
  have hh : v ⬝ᵥ (s.1.2 *ᵥ e) + (∑ j ∈ range t, (v ⬝ᵥ z j)*(z j ⬝ᵥ e)) = x-y-u := by
    have hz : v ⬝ᵥ ((B*Bᵀ) *ᵥ e) = (Bᵀ *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ e) := by
      rw [← Matrix.mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
    unfold x A comparison9
    rw [add_mulVec,add_mulVec,dotProduct_add,dotProduct_add,smul_mulVec,smul_mulVec,
      dotProduct_smul,dotProduct_smul,one_mulVec,hz]
    simp only [information,add_mulVec,dotProduct_add,sum_mulVec,dotProduct_sum,
      vecMulVec_mulVec,dotProduct_smul,op_smul_eq_smul,smul_eq_mul]
    unfold y u z
    simp only [mul_comm (ideal9 p q θ s r _ ⬝ᵥ e)]
    ring
  rw [hh]
  change x^2 ≤ _ at hv
  linarith only [hv,hy,hu,sq_nonneg (x+y),sq_nonneg (x+u),sq_nonneg (y-u)]

-- main.tex 419–450. Use one specified inverse for the actual score and both error factors.
theorem split_error (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (hi : s.1.2.PosDef) (hg : θ (Fin.natAdd p 0) ≠ 0) (r w c : ℕ → ℝ)
    (hinv : (impulseInputPolynomial p q θ : PowerSeries ℝ) * PowerSeries.mk c = 1)
    (L : ℝ) (V : Mat (p+(q+1)) → Vec (p+(q+1))) (hv : optimal9 p q θ V) (t : ℕ) (ht : 0<t) :
    let z := ideal9 p q θ s r
    let u := fun j => if j = 0 then (0:ℝ) else w (j-1)
    let v := V (comparison9 p q θ s r L t)
    let φ := closedTrajectory p q θ s r w
    let D := perturb11 p q θ c (closedResidual p q θ s r w)
    let e := (closedRun p q θ s r w t).1.1 - θ
    let N := symbolMap p q θ e - impulseInputPolynomial p q e
    let f := fun j => PowerSeries.coeff j (PowerSeries.mk c * (N : PowerSeries ℝ))
    t*test9 p q θ s r w L V t =
      (v ⬝ᵥ (s.1.2 *ᵥ e) + ∑ j ∈ range t, (v ⬝ᵥ z j)*(z j ⬝ᵥ e)) +
      (∑ j ∈ range t,u j • z j) ⬝ᵥ e +
      (∑ j ∈ range t,(v ⬝ᵥ z j + u j)*PowerSeries.coeff j (PowerSeries.mk f * PowerSeries.mk w)) +
      (∑ j ∈ range t,(v ⬝ᵥ D j)*((φ j ⬝ᵥ e)-w j)) +
      (∑ j ∈ range t,(v ⬝ᵥ z j + u j)*(D j ⬝ᵥ e)) := by
  intro z u v φ D e N f
  have split (x : Vec (p+(q+1))) (j : ℕ) :
      x ⬝ᵥ φ j - x ⬝ᵥ z j = x ⬝ᵥ D j +
        PowerSeries.coeff j (PowerSeries.mk c *
          ((symbolMap p q θ x - impulseInputPolynomial p q x : Polynomial ℝ) : PowerSeries ℝ) *
            PowerSeries.mk w) := by
    have hh := congrArg (fun a : PowerSeries ℝ => PowerSeries.mk c * a) (arx_transfer p q θ x s hg r w)
    dsimp only at hh
    simp only [← mul_assoc,mul_add] at hh
    rw [mul_comm (PowerSeries.mk c) (impulseInputPolynomial p q θ : PowerSeries ℝ),hinv,one_mul] at hh
    have h := congrArg (PowerSeries.coeff j) hh
    rw [PowerSeries.coeff_mk,sub_dotProduct,map_add,dotProduct_comm _ x,dotProduct_comm _ x] at h
    unfold D
    rw [perturb_projection]
    rw [show (1-impulseOutputPolynomial p q θ)*impulseInputPolynomial p q x +
      impulseInputPolynomial p q θ*impulseOutputPolynomial p q x = symbolMap p q θ x by
        simp [symbolMap]] at h
    exact h
  have h1 (j : ℕ) : v ⬝ᵥ φ j = (v ⬝ᵥ z j + u j) + v ⬝ᵥ D j := by
    have hh := split v j
    have hn : symbolMap p q θ v - impulseInputPolynomial p q v = Polynomial.X*impulseInputPolynomial p q θ :=
      (hv _ (comparison_pos p q θ s hi r L t)).1
    rw [hn,Polynomial.coe_mul,Polynomial.coe_X,← mul_assoc (PowerSeries.mk c),
      mul_right_comm (PowerSeries.mk c) PowerSeries.X,
      mul_comm (PowerSeries.mk c) (impulseInputPolynomial p q θ : PowerSeries ℝ),hinv,one_mul] at hh
    have hu : PowerSeries.coeff j (PowerSeries.X * PowerSeries.mk w) = u j := by
      cases j with
      | zero => simp [u,PowerSeries.coeff_mul]
      | succ i => rw [PowerSeries.coeff_succ_X_mul]; simp [u]
    rw [hu] at hh
    linarith
  have h2 (j : ℕ) : φ j ⬝ᵥ e = z j ⬝ᵥ e + D j ⬝ᵥ e +
      PowerSeries.coeff j (PowerSeries.mk f * PowerSeries.mk w) := by
    have hf : PowerSeries.mk f = PowerSeries.mk c * (N : PowerSeries ℝ) := by
      ext i
      rw [PowerSeries.coeff_mk]
    rw [hf,dotProduct_comm _ e,dotProduct_comm _ e,dotProduct_comm _ e]
    unfold N
    linarith only [split e j]
  have hm : v ⬝ᵥ ((closedRun p q θ s r w t).1.2 *ᵥ e) =
      v ⬝ᵥ (s.1.2 *ᵥ (s.1.1 - θ)) + ∑ j ∈ range t,(v ⬝ᵥ φ j)*w j := by
    unfold e
    rw [closed_normal_equation _ _ _ _ hi,dotProduct_add,dotProduct_sum]
    simp only [dotProduct_smul,smul_eq_mul,mul_comm (w _),φ]
  rw [closed_information,information,add_mulVec,dotProduct_add,sum_mulVec,dotProduct_sum] at hm
  simp only [vecMulVec_mulVec,dotProduct_smul,op_smul_eq_smul,smul_eq_mul] at hm
  change v ⬝ᵥ (s.1.2 *ᵥ e) + (∑ j ∈ range t,(φ j ⬝ᵥ e)*(v ⬝ᵥ φ j)) = _ at hm
  unfold test9 score
  rw [mul_div_cancel₀ _ (by positivity : (t:ℝ) ≠ 0),sum_dotProduct]
  simp only [smul_dotProduct,smul_eq_mul]
  change v ⬝ᵥ (s.1.2 *ᵥ (s.1.1 - θ)) + (∑ j ∈ range t,(v ⬝ᵥ z j + u j)*w j) = _
  rw [show v ⬝ᵥ (s.1.2 *ᵥ (s.1.1 - θ)) = _ from (eq_sub_of_add_eq hm.symm)]
  simp only [sub_eq_add_neg,← sum_neg_distrib,add_assoc,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [h1,h2]
  ring

-- main.tex 451. Uniform separation of every feasible vector from zero.
theorem feasible_scale (p q : ℕ) (hp : 0 < p) (θ : Vec (p+(q+1)))
    (hg : θ (Fin.natAdd p 0) ≠ 0) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ v : Vec (p+(q+1)),
      symbolMap p q θ v - impulseInputPolynomial p q v = Polynomial.X * impulseInputPolynomial p q θ →
      1 ≤ B * coordinateSquare v ∧ ‖Arx.nv p q θ v‖^2 ≤ B := by
  let P := Polynomial.X * impulseInputPolynomial p q θ
  let a := coordinateSquare (coeffVector (p+q) P)
  let i : Fin (p+q+1) := ⟨1,by omega⟩
  have h0 : coeffVector (p+q) P i = θ (Fin.natAdd p 0) := by
    change (Polynomial.X * impulseInputPolynomial p q θ).coeff (0+1) = _
    rw [Polynomial.coeff_X_mul]
    simp [impulseInputPolynomial,Fin.sum_univ_succ,Polynomial.coeff_mul]
  have ha : 0 < a := by
    have hh : coeffVector (p+q) P i ^ 2 ≤ a :=
      single_le_sum (f:=fun j => coeffVector (p+q) P j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    rw [h0] at hh
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hg) hh
  obtain ⟨C,hC,h⟩ := Arx.tail_row p q θ
  refine ⟨max 1 (max a (C/a)),le_max_left _ _,?_⟩
  intro v hv
  have hh : ‖Arx.nv p q θ v‖^2 = a := by
    unfold a Arx.nv
    rw [hv,coordinate_square_euclidean]
  have hu := h θ v (by simp)
  rw [Arx.row_norm,hh] at hu
  refine ⟨?_,hh.le.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  have hd : 0 ≤ coordinateSquare v := sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hd)
  rw [div_mul_eq_mul_div,le_div_iff₀ ha,one_mul]
  exact hu

-- main.tex 419–457. Combine the deterministic estimates on a stopped prefix.
theorem combine_error {d : ℕ} (t : ℕ) (v e : Vec d) (z D : ℕ → Vec d)
    (w : ℕ → ℝ) (W Z δ L K P Y F X : ℝ) (hk : 1 ≤ K)
    (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (he : coordinateSquare e ≤ δ^2)
    (hv : 1 ≤ K * coordinateSquare v)
    (hP : P^2 ≤ 6*K*t^2*Z^2 + 3*δ^2*L^2*coordinateSquare v)
    (hY : |Y| ≤ δ^3*L)
    (hF : F^2 ≤ K*t^2*Z^2)
    (hX : X^2 ≤ 2*K*(δ^3+δ^6)*L^2*coordinateSquare v)
    (h : t*W = P + Y + F + X + ∑ j ∈ range t, (v ⬝ᵥ z j + w j)*(D j ⬝ᵥ e)) :
    (t:ℝ)^2*W^2 ≤ 6*(21*K)*((t:ℝ)^2*Z^2 + δ^2*(L^2*coordinateSquare v +
        coordinateSquare (rightTerm v z w D t))) := by
  have hx : 0 ≤ coordinateSquare v := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : δ^6 ≤ δ^2 := pow_le_pow_of_le_one hd hd1 (by decide)
  have h2 : δ^3 ≤ δ^2 := pow_le_pow_of_le_one hd hd1 (by decide)
  have h3 := pow_le_pow_left₀ (abs_nonneg _) hY 2
  rw [sq_abs,mul_pow,← pow_mul] at h3
  have h4 : Y^2 ≤ δ^2*L^2*(K*coordinateSquare v) := by
    exact (h3.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))).trans
      (le_mul_of_one_le_right (by positivity) hv)
  have h5 : δ^2*L^2*coordinateSquare v ≤ K*(δ^2*L^2*coordinateSquare v) :=
    le_mul_of_one_le_left (by positivity) hk
  have hk0 : 0 ≤ K := by linarith
  refine error_square t v e z D w W Z δ L (21*K) (P+Y+F) X (by linarith) he ?_ ?_ h
  · linarith only [hX,mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ K*L^2*coordinateSquare v),
      mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ K*L^2*coordinateSquare v),
      show 0 ≤ K*δ^2*L^2*coordinateSquare v by positivity]
  linarith only [hP,h4,hF,h5,sq_nonneg (P-Y),sq_nonneg (P-F),sq_nonneg (Y-F),
    show 0 ≤ K*δ^2*L^2*coordinateSquare v by positivity]

-- main.tex 380–489. Deterministic implication on the intersection of the
-- energy and block events. Constants are uniform in L, δ, the data and T.
set_option maxHeartbeats 4800000 in
theorem lower_on_energy (p q : ℕ) (hp : 0 < p) (θ : Vec (p+(q+1)))
    (hg : θ (Fin.natAdd p 0) ≠ 0) (c : ℕ → ℝ)
    (hinv : (impulseInputPolynomial p q θ : PowerSeries ℝ) * PowerSeries.mk c = 1)
    (hc : Summable fun n => |c n|) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (s : ClosedState p q), s.1.2.PosDef →
    ∀ (r w : ℕ → ℝ) (L σ δ : ℝ) (V : Mat (p+(q+1)) → Vec (p+(q+1))),
    optimal9 p q θ V → ∀ (N T : ℕ), 0<N → 0≤δ → δ≤1 →
    let A := comparison9 p q θ s r L
    let z := ideal9 p q θ s r
    let u := fun j => if j = 0 then (0:ℝ) else w (j-1)
    let D := perturb11 p q θ c (closedResidual p q θ s r w)
    let run := closedRun p q θ s r w
    let e := fun t => (run t).1.1-θ
    let a := min (1/3) (σ^4/32*((1/4)/log 2)) / 4
    let B := (p+(q+1):ℕ)*(24*K*(1+2*K))
    mass σ L N (test9 p q θ s r w L V) →
    (∀ i, N ≤ i → i < T → (∀ x, energy (A i) x ≤ C*i*coordinateSquare x) ∧
      energy (A i) (V (A i)) + (∑ k ∈ range i,u k^2) ≤ C*i ∧ (∑ k ∈ range i,w k^2) ≤ C*i) →
    (∀ i ≤ T, (∑ j ∈ range i,coordinateSquare (D j)) ≤ C*clock9 L i) →
    (∀ i, N ≤ i → i < T →
      coordinateSquare (∑ j ∈ range i,w j • D j) ≤ C*δ^6*(clock9 L i)^2 ∧
      energy (A i)⁻¹ ((run i).1.2 *ᵥ e i) ≤ δ^4*clock9 L i ∧
      energy (A i)⁻¹ (∑ j ∈ range i,u j • z j) ≤ δ^4*clock9 L i ∧
      energy (A i) (e i) ≤ δ^2*clock9 L i ∧ 0 < clock9 L i) →
    2*K*δ^2*B ≤ a →
    a/2*clock9 L T ≤ L + K*∑ t ∈ range T, ‖Arx.nv p q θ (e t)‖^2 := by
  obtain ⟨F,hF,hv⟩ := feasible_scale p q hp θ hg
  obtain ⟨U,hU,hu⟩ := test_bound p q θ
  let H := (∑' j, |c j|)^2 * (((p+q:ℕ):ℝ)+1)
  let M := max C (max F (max (U*C^2) (2*H*C^2)))
  have hCM : C ≤ M := le_max_left _ _
  have hFM : F ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hUM : U*C^2 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hHM : 2*H*C^2 ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM := hC.trans hCM
  have hC0 : 0 ≤ C := by linarith
  have hK : C ≤ 6*(21*M) := by linarith
  refine ⟨6*(21*M),hC.trans hK,?_⟩
  intro s hi r w L σ δ V hV N T hn hd hd1 A z u D run e a B hm hb hD hx hs
  refine physical_lower_sum p q θ s hi r w L σ δ V hV N T hn _ (hC0.trans hK) D hm
    (fun i h1 h2 => (hb i h1 h2).2.1.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)))
    ((hD T le_rfl).trans (mul_le_mul_of_nonneg_right hK (by unfold clock9; positivity))) ?_ hs
  intro t hnt ht
  have hpos := hn.trans_le hnt
  obtain ⟨hA,hz,hw⟩ := hb t hnt ht
  obtain ⟨hX,hY,hZ,he,hl⟩ := hx t hnt ht
  let v := V (A t)
  have ha : (A t).PosDef := comparison_pos p q θ s hi r L t
  obtain ⟨hN,ho,_⟩ := hV _ ha
  obtain ⟨hv1,hv2⟩ := hv v hN
  have hv3 : 1 ≤ M*coordinateSquare v := hv1.trans (mul_le_mul_of_nonneg_right hFM
    (sum_nonneg fun _ _ => sq_nonneg _))
  have hE : coordinateSquare (e t) ≤ δ^2 := by
    apply le_of_mul_le_mul_left _ hl
    have h := (scale_lower p q θ s hi r L t (e t)).trans he
    linarith only [h,mul_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t) (sq_nonneg ‖Arx.nv p q θ (e t)‖)]
  have hP := hu _ v (C*t) ha (by positivity) hA
    ((le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans hz) ho (e t)
  rw [coordinate_square_euclidean] at hP
  have hP' : (v ⬝ᵥ (A t *ᵥ e t))^2 ≤ M*t^2*‖Arx.nv p q θ (e t)‖^2 := by
    refine hP.trans ?_
    change U*(C*t)^2*‖Arx.nv p q θ (e t)‖^2 ≤ _
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hUM (sq_nonneg _)) (sq_nonneg _)
  have hP0 := prior_error p q θ s r L t v (e t) M δ hP' (hv2.trans hFM) hE
  have hY0 := joint_pairing _ ha (e t) _ δ _ hd hl.le he hZ
  have hV0 := (le_abs_self _).trans (joint_pairing _ ha (e t) _ δ _ hd hl.le he hY)
  rw [dotProduct_comm] at hV0
  have hV1 : energy (information s.1.2 (closedTrajectory p q θ s r w) t) (e t) ≤ δ^3*clock9 L t := by
    rw [← closed_information]
    exact hV0
  have hX0 := left_perturbation t v (e t) _ D w _ hi δ _ M
    ((hD t ht.le).trans (mul_le_mul_of_nonneg_right hCM hl.le))
    (hX.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCM
      (by positivity : 0 ≤ δ^6)) (sq_nonneg _))) hV1
  have hF0 := right_noise p q θ (e t) v c w u hc t z C hw (by
    rw [sum_add_distrib]
    have h1 : (∑ j ∈ range t, (v ⬝ᵥ z j)^2) ≤ energy (A t) v := by
      unfold A
      rw [comparison_energy]
      simp_rw [dotProduct_comm v]
      have hg0 : 0 ≤ energy s.1.2 v := by simpa [energy] using hi.posSemidef.2 v
      have hz0 : 0 ≤ coordinateSquare v := sum_nonneg fun _ _ => sq_nonneg _
      unfold z
      linarith only [hg0,mul_nonneg hl.le hz0,mul_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t)
        (sq_nonneg ‖Arx.nv p q θ v‖)]
    exact (add_le_add h1 le_rfl).trans hz)
  have hF1 := hF0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHM
    (sq_nonneg _)) (sq_nonneg _))
  exact combine_error t v (e t) z D u _ _ δ _ M _ _ _ _ hM hd hd1 hE hv3 hP0 hY0 hF1 hX0
    (split_error p q θ s hi hg r w c hinv L V hV t hpos)
end
end TAC.Blocks
