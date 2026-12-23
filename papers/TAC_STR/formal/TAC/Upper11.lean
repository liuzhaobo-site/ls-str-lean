import TAC.Scale10
import TAC.FirActual
namespace TAC.Arx
open Paper002 Matrix Finset GramCov.SourceWeak
set_option maxHeartbeats 3200000

-- main.tex 496–502, comparing each update to the metric at the end of the window.
theorem frozen_step {d : ℕ} (M : ℕ → Mat d) (φ : ℕ → Vec d)
    (hp : ∀ i, (M i).PosDef) (hM : ∀ i, M (i+1) = informationNext (M i) (φ i))
    (i l m : ℕ) (hi : i ≤ l) (hl : l-i ≤ m) (δ : ℝ) (hd : δ ≤ 1)
    (hh : ∀ j ≤ l, leverage (M j) (φ j) ≤ δ) :
    (φ l ⬝ᵥ ((M i)⁻¹ *ᵥ φ i))^2 ≤ δ*2^m*leverage (M i) (φ i) := by
  let x := (M i)⁻¹ *ᵥ φ i
  have hx (j) : 0 ≤ energy (M j) x := by simpa [energy] using (hp j).posSemidef.2 x
  have hb (j) (hj : i ≤ j) (hj' : j ≤ l) :
      energy (M j) x ≤ 2^(j-i)*leverage (M i) (φ i) := by
    induction j, hj using Nat.le_induction with
    | base =>
      simp only [energy,x,inverse_action _ _ (hp i),Nat.sub_self,pow_zero,one_mul,leverage]
      exact (dotProduct_comm ..).le
    | succ j h ih =>
      have hu := (GramCov.FIRGain.inverse_pairing _ (hp j) (φ j) x).trans
        (mul_le_mul_of_nonneg_right ((hh j (by omega)).trans hd) (hx j))
      have he : energy (M (j+1)) x = energy (M j) x + (φ j ⬝ᵥ x)^2 := by
        rw [hM,informationNext,energy,add_mulVec,dotProduct_add,outer_action,dotProduct_smul,
          smul_eq_mul,dotProduct_comm x (φ j),sq]; rfl
      rw [he,show j+1-i=j-i+1 by omega,pow_succ (2:ℝ) (j-i)]
      change _ ≤ 1*energy (M j) x at hu
      linarith only [ih (by omega),hu]
  have h0 := leverage_nonnegative _ (φ i) (hp i)
  have h1 := (hb l hi le_rfl).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl) h0)
  rw [mul_assoc]
  exact (GramCov.FIRGain.inverse_pairing _ (hp l) (φ l) x).trans
    (mul_le_mul (hh l le_rfl) h1 (hx l) (h0.trans (hh i hi)))

-- main.tex 496–502. The prediction error with the estimate at the left endpoint.
theorem frozen_error (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (hi : s.1.2.PosDef) (r w : ℕ → ℝ) (T : ℕ) (δ : ℝ) (hd : δ ≤ 1) :
    let run := closedRun p q θ s r w
    let φ := closedTrajectory p q θ s r w
    let a := fun j => (run j).1.1
    let M := fun j => (run j).1.2
    let h := fun j => leverage (M j) (φ j)
    let e := closedResidual p q θ s r w
    (∀ j < T, closedGain p q (run j) ≠ 0) → (∀ j < T, h j ≤ δ) →
    ∀ (j l m : ℕ), j ≤ l → l ≤ j+m → j+m < T →
    (φ l ⬝ᵥ a j - r l)^2 ≤ m*(δ*2^m)*
      ∑ i ∈ Ico j (j+m+1), h i * (e i+w i)^2 := by
  intro run φ a M h e hg hh j l m hj hl ht
  have hp (i) : (M i).PosDef := closed_information_positive p q θ s hi r w i
  have hM (i) : M (i+1) = informationNext (M i) (φ i) := by unfold M run; rw [closedRun]; rfl
  have hc i (h : i < T) : φ i ⬝ᵥ a i = r i := closed_ce _ _ _ _ (hg i h)
  have hn (i) : 0 ≤ h i := leverage_nonnegative _ _ (hp i)
  have hd' := (hn j).trans (hh j (by omega))
  let f := fun i => φ l ⬝ᵥ a i
  have hstep (i) (hii : i ∈ Ico j l) :
      (f (i+1)-f i)^2 ≤ δ*2^m*(h i*(e i+w i)^2) := by
    obtain ⟨hij,hil⟩ := mem_Ico.mp hii
    have hu : a (i+1) = a i + ((e i+w i)/(1+h i)) • ((M i)⁻¹ *ᵥ φ i) := by
      have hx : a (i+1) = update (M i) (a i) (φ i) (φ i ⬝ᵥ θ + w i) := by
        unfold a run; rw [closedRun]; rfl
      rw [hx,update,hc i (by omega),add_sub_right_comm]; rfl
    have hz := frozen_step M φ hp hM i l m hil.le (by omega) δ hd (fun i ih => hh i (by omega))
    unfold f
    rw [hu,dotProduct_add,add_sub_cancel_left,dotProduct_smul,smul_eq_mul,mul_pow,div_pow]
    have hw := div_le_self (sq_nonneg (e i + w i))
      (one_le_pow₀ (le_add_of_nonneg_right (hn i) : 1 ≤ 1+h i) (n:=2))
    exact (mul_le_mul hw hz (sq_nonneg _) (sq_nonneg _)).trans (by unfold h; exact le_of_eq (by ring))
  have ha := sum_mul_sq_le_sq_mul_sq (Ico j l) (fun _ => (1:ℝ)) (fun i => f (i+1)-f i)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,sum_Ico_sub f hj] at ha
  have hb := sum_le_sum hstep
  rw [← mul_sum] at hb
  have hs := sum_le_sum_of_subset_of_nonneg (show Ico j l ⊆ Ico j (j+m+1) from Ico_subset_Ico le_rfl (by omega))
    (f:=fun i => h i*(e i+w i)^2) (fun i _ _ => mul_nonneg (hn i) (sq_nonneg _))
  rw [← hc l (by omega),sub_sq_comm, mul_assoc (m:ℝ)]
  exact ha.trans (mul_le_mul (Nat.cast_le.mpr (show l-j ≤ m by omega))
    (hb.trans (mul_le_mul_of_nonneg_left hs (by positivity))) (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
-- main.tex 503–519. The coefficient square controls each filtered window.
theorem row_upper (p q : ℕ) (θ v : Vec (p+(q+1))) (x : ℕ → ℝ) (j : ℕ) :
    (polynomialFilter (symbolMap p q θ v) (extendZero x) ((p+q+j:ℕ):ℤ))^2 ≤
      ‖symbolOp p q θ‖^2 * coordinateSquare v * ∑ i ∈ Ico j (j+(p+q)+1), x i^2 := by
  rw [padded_filter _ _ _ (symbol_degree p q θ v)]
  refine (sum_mul_sq_le_sq_mul_sq _ (fun i : Fin (p+q+1) => (symbolMap p q θ v).coeff i.val)
    (fun i => x (p+q+j-i.val))).trans (mul_le_mul (symbol_bound p q θ v) ?_
      (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)))
  let f := fun i : Fin (p+q+1) => p+q+j-i.val
  have hf : Function.Injective f := by intro i k h; unfold f at h; omega
  rw [← sum_image (f:=fun i => x i^2) hf.injOn]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro i hi
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  unfold f
  exact mem_Ico.mpr (by omega)

theorem visits (m T : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ j ∈ range (T-m), ∑ i ∈ Ico j (j+m+1), x i) ≤ ((m:ℝ)+1)*∑ j ∈ range T, x j := by
  simp_rw [sum_Ico_eq_sum_range, show ∀ j : ℕ, j+m+1-j=m+1 by intro j; omega]
  rw [sum_comm,show ((m:ℝ)+1)*(∑ j ∈ range T, x j) =
      ∑ _i ∈ range (m+1), ∑ j ∈ range T, x j by simp]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [← sum_image (f:=x) (g:=fun j => j+i) (by intro a _ b _ h; dsimp at h; omega)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hx a)
  intro a ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  simp only [mem_range] at *
  omega

theorem frozen_upper (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (hi : s.1.2.PosDef) (r w : ℕ → ℝ) (T : ℕ) (δ : ℝ) (hd : δ ≤ 1) (hδ : 0 ≤ δ) (D : ℝ) :
    let m := p+q
    let run := closedRun p q θ s r w
    let φ := closedTrajectory p q θ s r w
    let a := fun j => (run j).1.1
    let M := fun j => (run j).1.2
    let h := fun j => leverage (M j) (φ j)
    let e := closedResidual p q θ s r w
    let V := referenceRow p q θ r
    let X := fun j => V j + noiseRow p q (a j) *ᵥ (fun i => w (j+i.val))
    let C := ‖symbolOp p q θ‖^2
    (∀ j < T, closedGain p q (run j) ≠ 0) → (∀ j < T, h j ≤ δ) →
    (∀ j < T, coordinateSquare (a j) ≤ D) → 0 ≤ D →
    ∀ v, (∑ j ∈ range (T-m), (v ⬝ᵥ X j)^2) ≤
      2*C*D*(m+1:ℝ)*(∑ i ∈ range T, (φ i ⬝ᵥ v)^2) +
      2*C*coordinateSquare v*(m+1:ℝ)*(m*(m+1:ℝ)*(δ*2^m))*
        (∑ i ∈ range T, h i*(e i+w i)^2) := by
  intro m run φ a M h e V X C hg hh ha hD v
  let x := fun i => φ i ⬝ᵥ v
  let y := fun i => h i*(e i+w i)^2
  let b := fun j => Ico j (j+m+1)
  have hn i : 0 ≤ y i := mul_nonneg (leverage_nonnegative _ _
    (closed_information_positive p q θ s hi r w i)) (sq_nonneg _)
  have hc : 0 ≤ C := sq_nonneg _
  have hv : 0 ≤ coordinateSquare v := sum_nonneg fun _ _ => sq_nonneg _
  have hu (j) (hj : j ∈ range (T-m)) :
      (v ⬝ᵥ X j)^2 ≤ 2*C*D*(∑ i ∈ b j, x i^2) +
        2*C*coordinateSquare v*(m*(m+1:ℝ)*(δ*2^m))*(∑ i ∈ b j, y i) := by
    have ht := mem_range.mp hj
    let u := fun i => φ i ⬝ᵥ a j - r i
    have hb := row_upper p q θ v u j
    have he : (∑ i ∈ b j, u i^2) ≤ ((m:ℝ)+1)*(m*(δ*2^m) * ∑ i ∈ b j, y i) := by
      have hs := sum_le_sum (s:=b j) (fun i hii => frozen_error p q θ s hi r w T δ hd hg hh
        j i m (mem_Ico.mp hii).1 (by have := (mem_Ico.mp hii).2; omega) (by omega))
      simpa [b,Nat.card_Ico,add_assoc,u,φ,a,run,y,h,M,e] using hs
    have hf := hb.trans (mul_le_mul_of_nonneg_left he (mul_nonneg hc hv))
    have hx := (row_upper p q θ (a j) x j).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha j (by omega)) hc)
        (sum_nonneg fun _ _ => sq_nonneg _))
    let g := fun z => polynomialFilter (symbolMap p q θ z)
    have heq : v ⬝ᵥ X j = g (a j) (extendZero x) ((m+j:ℕ):ℤ) -
        g v (extendZero u) ((m+j:ℕ):ℤ) := by
      have he' : extendZero u = extendZero (fun i => φ i ⬝ᵥ a j) - extendZero r := by
        ext i; simp [extendZero,u]; split <;> simp
      rw [he',map_sub,Pi.sub_apply]
      unfold X V
      rw [affine_window]
      have H := trajectory_direction p q θ (a j) v s r w (p+q+j) (by omega)
      rw [← H]
      change _ + (g (a j) (extendZero x) ((m+j:ℕ):ℤ) - g v (extendZero (fun i => φ i ⬝ᵥ a j)) ((m+j:ℕ):ℤ)) = _
      unfold g m
      ring
    rw [heq]
    have hvv (a b : ℝ) : (a-b)^2 ≤ 2*a^2+2*b^2 := by nlinarith [sq_nonneg (a+b)]
    refine (hvv _ _).trans ?_
    unfold g
    unfold C m b at *
    linarith only [hf,hx]
  have h := sum_le_sum hu
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  apply h.trans
  have h1 := mul_le_mul_of_nonneg_left (visits m T (fun i => x i^2) (fun i => sq_nonneg _))
    (show 0 ≤ 2*C*D by positivity)
  have h2 := mul_le_mul_of_nonneg_left (visits m T y hn)
    (show 0 ≤ 2*C*coordinateSquare v*(m*(m+1:ℝ)*(δ*2^m)) by positivity)
  unfold b
  exact (add_le_add h1 h2).trans (by unfold x y; exact le_of_eq (by ring))
open Paper002.Moment.BurstWindow GramCov.FrozenTracking GramCov.RecordMeasure
-- main.tex 505 and 532. The identity holds after the first complete window.
theorem ideal_filter (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (hg : θ (Fin.natAdd p 0) ≠ 0) (r : ℕ → ℝ) (j : ℕ) (v : Vec (p+(q+1))) :
    polynomialFilter (impulseInputPolynomial p q θ)
      (extendZero (fun i => ideal9 p q θ s r i ⬝ᵥ v)) ((p+q+j:ℕ):ℤ) =
      v ⬝ᵥ referenceRow p q θ r j := by
  let u : ClosedState p q := ((θ,s.1.2),s.2)
  have he (i) : (closedRun p q θ u r 0 i).1.1 = θ := by
    induction i with
    | zero => rfl
    | succ i ih => simp [closedRun,closedStep,update,ih]
  have hce : (fun i => closedTrajectory p q θ u r 0 i ⬝ᵥ θ) = r := by
    funext i
    have h := closed_ce p q (closedRun p q θ u r 0 i) (r i) (by rwa [closedGain,he])
    rw [he] at h
    exact h
  have hz : extendZero 0 = 0 := by funext i; simp [extendZero]
  have h := trajectory_direction p q θ θ v u r 0 (p+q+j) (by omega)
  change polynomialFilter (symbolMap p q θ θ) _ _ - polynomialFilter (symbolMap p q θ v) _ _ = _ at h
  dsimp only at h
  rw [hce,(theta_identity p q θ v).1,hz,map_zero,Pi.zero_apply,sub_eq_zero] at h
  have h' := affine_window p q j θ θ v 0 r
  dsimp only at h'
  rw [hz,map_zero,Pi.zero_apply,add_zero] at h'
  simp only [Pi.zero_apply,show (fun _ : Fin (p+q) => (0:ℝ)) = 0 from rfl,mulVec_zero,add_zero] at h'
  exact h.trans h'.symm

-- main.tex 532. Isolate the transient in the first p+q rows, including T < p+q.
theorem recover_ideal (p q : ℕ) (θ : Vec (p+(q+1))) (hg : θ (Fin.natAdd p 0) ≠ 0)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z (impulseInputPolynomial p q θ) ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ClosedState p q) (r : ℕ → ℝ) (T : ℕ) (v : Vec (p+(q+1))),
      let f := fun i => ideal9 p q θ s r i ⬝ᵥ v
      (∑ i ∈ range T, f i^2) ≤ K * ((∑ i ∈ range (p+q), f i^2) +
        ∑ j ∈ range (T-(p+q)), (v ⬝ᵥ referenceRow p q θ r j)^2) := by
  let B := impulseInputPolynomial p q θ
  let m := p+q
  obtain ⟨c,_,hc,_,hinv⟩ := minimum_phase_causal_inverse B hB
  let D := (∑' i, |c i|)^2
  let H := (∑ i ∈ range (B.natDegree+1), |B.coeff i|)^2
  have hd : 0 ≤ D := sq_nonneg _
  have hh : 0 ≤ H := sq_nonneg _
  refine ⟨D*(1+m*H),by positivity,?_⟩
  intro s r T v f
  let g := fun i : ℕ => polynomialFilter B (extendZero f) (i:ℤ)
  have he : PowerSeries.mk g = (B : PowerSeries ℝ)*PowerSeries.mk f := by
    ext i
    rw [PowerSeries.coeff_mk]
    simpa [extendZero,g] using zero_prehistory_filter_series B (extendZero f)
      (fun j hj => by simp [extendZero,hj]) i
  have hs := summable_convolution_prefix_energy c g hc T
  rw [he,← mul_assoc,mul_comm (PowerSeries.mk c),hinv,one_mul] at hs
  simp only [PowerSeries.coeff_mk] at hs
  let E := ∑ i ∈ range m, f i^2
  have hE : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have hinit (i) (hi : i ∈ range m) : g i^2 ≤ H*E := by
    have hu : |g i| ≤ (∑ k ∈ range (B.natDegree+1), |B.coeff k|)*Real.sqrt E := by
      unfold g
      rw [polynomial_filter_coefficients,sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      unfold extendZero
      split
      · simp [Real.sqrt_nonneg]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (single_le_sum (f:=fun j => f j^2) (fun _ _ => sq_nonneg _)
        (mem_range.mpr (by have := mem_range.mp hi; omega)))
    have hx := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs,mul_pow,Real.sq_sqrt hE] at hx
    exact hx
  have hsum := sum_le_sum hinit
  rw [sum_const,nsmul_eq_mul,card_range] at hsum
  have ht := sum_le_sum_of_subset_of_nonneg (f:=fun i => g i^2)
    (range_mono (show T ≤ m+(T-m) by omega)) (fun _ _ _ => sq_nonneg _)
  rw [sum_range_add] at ht
  have htail (j) : g (m+j) = v ⬝ᵥ referenceRow p q θ r j := ideal_filter p q θ s hg r j v
  simp_rw [htail] at ht
  have hn : 0 ≤ ∑ j ∈ range (T-m), (v ⬝ᵥ referenceRow p q θ r j)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  apply hs.trans
  rw [mul_assoc D]
  apply mul_le_mul_of_nonneg_left _ hd
  change _ ≤ (1+m*H)*(E+_)
  linarith only [ht,hsum,hE,mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hh) hn]

-- main.tex 493–559. Apply the frozen upper estimate, inversion and product separation together.
theorem compare_physical (p q : ℕ) (θ : Vec (p+(q+1))) (hg : θ (Fin.natAdd p 0) ≠ 0)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z (impulseInputPolynomial p q θ) ≠ 0)
    (c R m B J D F : ℝ) (hc : 0<c) (hr : 0≤R) (hm : 0<m) (hb : 0≤B) (hj : 0<J)
    (hd : 0≤D) (hf : 1≤F) :
    ∃ H : ℝ, 0 < H ∧ ∀ (s : ClosedState p q) (r w : ℕ → ℝ) (L T : ℕ) (δ : ℝ),
    let A := comparison9 p q θ s r L
    let run := closedRun p q θ s r w
    let a := fun j => (run j).1.1
    let M := fun j => (run j).1.2
    let φ := closedTrajectory p q θ s r w
    let h := fun i => leverage (M i) (φ i)
    let e := closedResidual p q θ s r w
    let ℓ := clock9 L
    s.1.2.PosDef → 1 ≤ L → 0 ≤ δ → δ ≤ 1 → H*δ ≤ 1/2 →
    window_test p q θ s r w c R δ →
    (∀ i < T, closedGain p q (run i) ≠ 0) →
    (∀ i < T, h i ≤ δ) →
    (∀ i < T, energy (A i) (a i-θ) < δ^2*ℓ i/4) →
    (∀ i < T, m ≤ ‖bv p q (a i)‖^2 ∧ ‖bv p q (a i)‖^2 ≤ B ∧ coordinateSquare (a i) ≤ D) →
    (∑ i ∈ range T, h i*(e i+w i)^2) ≤ F*ℓ T →
    ℓ T ≤ F*(L + ∑ i ∈ range T, ‖nv p q θ (a i-θ)‖^2) →
    ∀ x, L*coordinateSquare x ≤ energy s.1.2 x →
    (∑ i ∈ range (p+q), (ideal9 p q θ s r i ⬝ᵥ x)^2) ≤ F*energy s.1.2 x →
    ‖bv p q x‖^2 ≤ coordinateSquare x →
    ‖nv p q θ x‖^2 ≤ J*coordinateSquare x →
    coordinateSquare x ≤ J*(‖nv p q θ x‖^2 + ‖bv p q x‖^2) →
    energy (A T) x ≤ (1+6*H)*energy (M T) x := by
  obtain ⟨W,hw,hrec⟩ := recover_ideal p q θ hg hB
  obtain ⟨P,hp,hhalf⟩ := half_uniform p q θ
  let d := p+q
  let C := ‖symbolOp p q θ‖^2
  let C₁ := 2*C*D*(d+1:ℝ)
  let C₂ := 2*C*(d+1:ℝ)*(d*(d+1:ℝ)*(2:ℝ)^d)*F
  let K := max (max F P) (max (W*F) (max C₁ C₂))
  have hF : F ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hP : P ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hW : W*F ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC : max C₁ C₂ ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨H,hh,hu⟩ := gram_join p q θ c R m B J K hc hr hm hb hj (hf.trans hF)
  refine ⟨H,hh,?_⟩
  intro s r w L T δ A run a M φ h e ℓ hi hL hδ h1 hsmall hwin hgain hlev henergy ha hsum hlow x hx hinit hbx hnx hinj
  have hℓ (j) : 0 < ℓ j := lt_of_lt_of_le (by exact_mod_cast (show 0 < L by omega)) ((clock_bounds L).2 j).1
  have hscale (j) (_ : j < T) : ℓ j*coordinateSquare (a j-θ) ≤ energy (A j) (a j-θ) :=
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) (sq_nonneg ‖nv p q θ (a j-θ)‖))).trans
      (scale_lower p q θ s hi r L j _)
  let V := referenceRow p q θ r
  let X := fun j => V j + noiseRow p q (a j) *ᵥ (fun i => w (j+i.val))
  have h0 : 0 ≤ energy s.1.2 x := by simpa [energy] using hi.posSemidef.2 x
  have he : energy (M T) x = energy s.1.2 x + ∑ i ∈ range T, (φ i ⬝ᵥ x)^2 := by
    unfold energy M run
    rw [closed_information,information_quadratic]
  have hm0 : energy s.1.2 x ≤ energy (M T) x := by rw [he]; exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  have hz : 0 ≤ coordinateSquare x := sum_nonneg fun _ _ => sq_nonneg _
  have hlt := (hℓ T).le
  have hu0 := le_add_of_nonneg_right (mul_nonneg (mul_nonneg hδ hlt) hz) (a:=energy (M T) x)
  unfold A
  rw [comparison_energy]
  apply hu T a x (energy (M T) x) (energy s.1.2 x) L (ℓ T)
    (∑ i ∈ range T,(ideal9 p q θ s r i ⬝ᵥ x)^2) δ V X hlt (sum_nonneg fun _ _ => sq_nonneg _)
    hδ h1 hsmall (by exact_mod_cast hL) hx hm0 ((clock_bounds L).2 T).2 hbx hnx hinj
  · intro j hj
    exact ⟨small_before _ _ _ _ h1 hδ (hℓ j) (hscale j hj) (henergy j hj),(ha j hj).1,(ha j hj).2.1⟩
  · intro j hj
    exact (hhalf s hi r L T hL δ a henergy j hj).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (sq_nonneg _)) hlt)
  · exact hlow.trans (mul_le_mul_of_nonneg_right hF (add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)))
  · exact hwin T ℓ A hℓ hscale henergy x
  · have hfro := frozen_upper p q θ s hi r w T δ h1 hδ D hgain hlev (fun j hj => (ha j hj).2.2) hd x
    have hi1 : C₁*(∑ i ∈ range T, (φ i ⬝ᵥ x)^2) ≤ K*energy (M T) x :=
      mul_le_mul ((le_max_left _ _).trans hC) (by rw [he]; exact le_add_of_nonneg_left h0)
        (sum_nonneg fun _ _ => sq_nonneg _) (by linarith)
    have hi2 := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC) (mul_nonneg (mul_nonneg hδ hlt) hz)
    have hi3 := mul_le_mul_of_nonneg_left hsum
      (show 0 ≤ 2*C*coordinateSquare x*(d+1:ℝ)*(d*(d+1:ℝ)*(δ*2^d)) by unfold C; positivity)
    apply hfro.trans
    unfold C₁ C₂ at *
    change 2*C*D*(d+1:ℝ)*(∑ i ∈ range T, (φ i ⬝ᵥ x)^2) +
      2*C*coordinateSquare x*(d+1:ℝ)*(d*(d+1:ℝ)*(δ*2^d))*(∑ i ∈ range T,h i*(e i+w i)^2)
        ≤ K*(energy (M T) x + δ*ℓ T*coordinateSquare x)
    linarith only [hi1,hi2,hi3]
  · let Y := ∑ j ∈ range (T-d), (x ⬝ᵥ V j)^2
    have hy : 0 ≤ Y := sum_nonneg fun _ _ => sq_nonneg _
    have hY := mul_le_mul_of_nonneg_right hf hy
    apply (hrec s r T x).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hW (add_nonneg ((h0.trans hm0).trans hu0) hy))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hw
    rw [mul_add]
    exact add_le_add (hinit.trans (mul_le_mul_of_nonneg_left (hm0.trans hu0) (by linarith))) (by simpa using hY)
end TAC.Arx
