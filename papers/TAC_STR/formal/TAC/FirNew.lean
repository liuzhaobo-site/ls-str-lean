import TAC.FirActual
namespace TAC.FirNew
open Matrix Paper002 TAC.FirActual
variable {d : ℕ}
set_option maxHeartbeats 800000

-- main.tex 637–645. Symmetry of the lag array, with zero extension of the past.
theorem projection (X : ℕ → Vec d) (a e : Vec d) (j : ℕ)
    (Y : Fin d → Vec d) (hs : ∀ i k, Y i k = Y k i)
    (hy : ∀ k : Fin d, k.val ≤ j → Y k = X (j-k.val)) :
    (∑ i, a i * (e ⬝ᵥ Y i)) =
      ∑ k, e k * (if k.val ≤ j then a ⬝ᵥ X (j-k.val) else a ⬝ᵥ Y k) := by
  simp only [dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  split
  · next h =>
      rw [← hy k h,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hs i k]; ring
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hs i k]; ring

-- main.tex 649–656. The trace and update use the same post-update matrix.
theorem lag (A M H : ℕ → Mat d) (v e : ℕ → Vec d) (lam w ε : ℕ → ℝ)
    (s δ K L R a : ℝ) (k j : ℕ) (hk : k ≤ j)
    (hs : 2 < s) (hd : 0 ≤ δ) (hK : 0 ≤ K)
    (hu : ∀ i, k ≤ i → i < j →
       (A (i+1)).PosDef ∧ (M (i+1)).PosDef ∧ (H i).PosSemidef ∧
       (∀ x, (1/2:ℝ)*(x ⬝ᵥ (A (i+1) *ᵥ x)) ≤ x ⬝ᵥ (M (i+1) *ᵥ x)) ∧
       (∀ l, k ≤ l → l ≤ i → ∀ x, x ⬝ᵥ (vecMulVec (v l) (v l) *ᵥ x) ≤ K*(x ⬝ᵥ (H i *ᵥ x))) ∧
       e (i+1) = e i + (ε i+w i) • ((M (i+1))⁻¹ *ᵥ v i) ∧
       0 ≤ lam i ∧ lam i^(1+s/2) = trace ((A (i+1))⁻¹ * H i) ∧
       |a| * lam i^(s/2) * Real.sqrt L ≤ R ∧
       lam i * |w i| ≤ δ * Real.sqrt L ∧ lam i * |ε i| ≤ δ * Real.sqrt L) :
    |a * ((e j-e k) ⬝ᵥ v k)| ≤ (j-k:ℕ)*(4*K*δ*R) := by
  apply lag_sum _ _ _ _ _ _ hk
  intro i hi hj
  obtain ⟨ha,hm,hh,hc,hv,he,hl,ht,hb,hw,hr⟩ := hu i hi hj
  apply weighted_increment _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hl hd hK he _ hb hw hr
  rw [ht]
  exact cross_gain _ _ _ ha hm hh K hK hc _ _ (hv k le_rfl hi) (hv i hi le_rfl)

-- main.tex 637–657. Contributions from the history rows are retained in Y.
theorem projected_bound (X : ℕ → Vec d) (a e : Vec d) (j : ℕ)
    (Y : Fin d → Vec d) (hs : ∀ i k, Y i k = Y k i)
    (hy : ∀ k : Fin d, k.val ≤ j → Y k = X (j-k.val))
    (D U : Vec d) (δ W R : ℝ)
    (hf : D = -(fun i => e ⬝ᵥ Y i) + U)
    (he : ∀ k, |e k| ≤ δ) (hd : 0 ≤ δ)
    (hp : ∀ k, |a ⬝ᵥ Y k| ≤ W)
    (hu : ∀ i, |a i * U i| ≤ R) :
    |a ⬝ᵥ D| ≤ d*(δ*W+R) := by
  rw [hf,dotProduct_add,dotProduct_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,show (a ⬝ᵥ fun i => e ⬝ᵥ Y i) = _ from projection X a e j Y hs hy]
  have hb (k : Fin d) :
      |e k * (if k.val ≤ j then a ⬝ᵥ X (j-k.val) else a ⬝ᵥ Y k)| ≤ δ*W := by
    rw [abs_mul]
    apply mul_le_mul (he k) _ (abs_nonneg _) hd
    split
    · next h => rw [← hy k h]; exact hp k
    · exact hp k
  have h1 := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun k _ => hb k))
  have h2 := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hu i))
  simpa [dotProduct, mul_add] using add_le_add h1 h2

-- main.tex 657–662. Induct on time rather than assuming a stopping time is infinite.
theorem no_exit (B : Polynomial ℝ) (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z B ≠ 0) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
      ∀ (δ M : ℝ) (H : ℕ → Mat d) (x : ℕ → Vec d), 0 < δ → 0 ≤ M →
      C*δ ≤ 1/2 → C*δ*M ≤ Real.sqrt δ/2 → (∀ n, (H n).PosDef) →
      (∀ n, (∀ j < n, ∀ v, (v ⬝ᵥ x j)^2 ≤ δ*(v ⬝ᵥ (H j *ᵥ v))) →
        ∀ a : Vec d, a ⬝ᵥ (H n *ᵥ a) = 1 → ∀ i ≤ n,
        ρ^i * |PowerSeries.coeff (n-i) ((B : PowerSeries ℝ)*
          PowerSeries.mk (fun t => a ⬝ᵥ x t))| ≤
            δ*(Real.sqrt ρ)^i*(M + |a ⬝ᵥ x n|)) →
      ∀ n, ∀ v : Vec d, (v ⬝ᵥ x n)^2 ≤ δ*(v ⬝ᵥ (H n *ᵥ v)) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,h⟩ := exclude (d:=d) B hB
  refine ⟨ρ,C,hρ,hρ1,hC,?_⟩
  intro δ M H x hd hm hs ht hp hb n
  induction n using Nat.strong_induction_on with
  | h n ih => exact h n δ M (H n) x hd hm hs ht (hp n) (hb n ih)

-- main.tex 637–645. Index every past row in the current closed-loop history.
variable (q : ℕ) (θ : Vec (0+(q+1))) (s : ClosedState 0 q) (r w : ℕ → ℝ)
noncomputable def past (j : ℕ) (i k : Fin (0+(q+1))) :=
  (closedRun 0 q θ s r w (j+1)).2.2 (i.val + k.val)

theorem past_row (j : ℕ) (i : Fin (0+(q+1))) (hi : i.val ≤ j) :
    past q θ s r w j i = closedTrajectory 0 q θ s r w (j-i.val) := by
  ext k
  have shift (m n l : ℕ) :
      (closedRun 0 q θ s r w (n+m)).2.2 (m+l) = (closedRun 0 q θ s r w n).2.2 l := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_add,← Nat.add_assoc n m 1,closedRun]
      exact ih
  unfold past
  rw [show j+1 = j-i.val+1+i.val by omega,shift]
  obtain ⟨u,rfl⟩ : ∃ u : Fin (q+1), k = Fin.natAdd 0 u :=
    ⟨⟨k.val,by omega⟩,Fin.ext (by simp)⟩
  rw [closedTrajectory,closedPhi,closedRegressor,Fin.append_right]
  induction u using Fin.cases with
  | zero => simp [closedRun,closedStep,pushHistory]
  | succ u => simp [closedRun,closedStep,pushHistory]

-- main.tex 637–645. Negative indices contribute exactly zero in the residual vector.
theorem firfiltered (j : ℕ) (hg : ∀ n ≤ j, closedGain 0 q (closedRun 0 q θ s r w n) ≠ 0) :
    let e := fun n => (closedRun 0 q θ s r w n).1.1 - θ
    let Y := past q θ s r w j
    (fun i : Fin (0+(q+1)) => if i.val ≤ j then closedResidual 0 q θ s r w (j-i.val) else 0) =
      -(fun i => e j ⬝ᵥ Y i) +
      (fun i => if i.val ≤ j then (e j-e (j-i.val)) ⬝ᵥ Y i else e j ⬝ᵥ Y i) := by
  intro e Y
  ext i
  simp only [Pi.add_apply,Pi.neg_apply]
  split
  · next h =>
      rw [sub_dotProduct,show Y i = _ from past_row q θ s r w j i h]
      unfold e closedResidual closedTrajectory
      simp only [sub_dotProduct]
      rw [dotProduct_comm (closedRun 0 q θ s r w (j-i.val)).1.1, closed_ce _ _ _ _ (hg _ (Nat.sub_le _ _)), dotProduct_comm θ]
      ring
  · ring

-- main.tex 649–656. Propagate the injection L λ^s I to the exit metric.
theorem propagation (H : ℕ → Mat d) (z : ℕ → Vec d) (lam : ℕ → ℝ)
    (ρ L ν : ℝ) (hr : 0 ≤ ρ) (hl : 0 ≤ L) (ha : ∀ i, 0 ≤ lam i)
    (hp : ∀ i, (H i).PosSemidef)
    (hu : ∀ i, H (i+1) = ρ • H i + vecMulVec (z (i+1)) (z (i+1)) +
        (L*lam i^ν) • (1 : Mat d)) (a : Vec d) (i n : ℕ) (hi : i < n) (k : Fin d) :
    ρ^(n-(i+1)) * (L*lam i^ν * (a k)^2) ≤ a ⬝ᵥ (H n *ᵥ a) := by
  have hstep (m : ℕ) :
      a ⬝ᵥ (H (m+1) *ᵥ a) = ρ*(a ⬝ᵥ (H m *ᵥ a)) + (z (m+1) ⬝ᵥ a)^2 +
        L*lam m^ν * (a ⬝ᵥ a) := by
    rw [hu,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,outer_action,
      dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,
      dotProduct_comm a (z (m+1)),sq]
    rfl
  have hm (m) : 0 ≤ L*lam m^ν := mul_nonneg hl (Real.rpow_nonneg (ha m) _)
  have hk : (a k)^2 ≤ a ⬝ᵥ a := by
    rw [sq]
    exact Finset.single_le_sum (f:=fun j => a j * a j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ k)
  induction n, hi using Nat.le_induction with
  | base =>
    rw [Nat.sub_self,pow_zero,one_mul,hstep]
    have h : 0 ≤ a ⬝ᵥ (H i *ᵥ a) := by simpa using (hp i).2 a
    linarith only [mul_nonneg hr h,sq_nonneg (z (i+1) ⬝ᵥ a),mul_le_mul_of_nonneg_left hk (hm i)]
  | succ n hn ih =>
    rw [show n+1-(i+1)=n-(i+1)+1 by omega,pow_succ',mul_assoc,hstep]
    linarith only [mul_le_mul_of_nonneg_left ih hr,sq_nonneg (z (n+1) ⬝ᵥ a),
      mul_nonneg (hm n) ((sq_nonneg _).trans hk)]

-- main.tex 649–656. Convert the propagated form to a component bound.
theorem scaled (ρ L ν lam a : ℝ) (hρ : 0 < ρ) (hl : 0 ≤ L) (ha : 0 ≤ lam)
    (m : ℕ) (h : ρ^m * (L*lam^ν*a^2) ≤ 1) :
    |a| * lam^(ν/2) * Real.sqrt L ≤ ((Real.sqrt ρ)^m)⁻¹ := by
  rw [← one_div, le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ zero_le_one
  have hh : (lam^(ν/2))^2 = lam^ν := by
    rw [← Real.rpow_mul_natCast ha]
    norm_num
  rw [mul_pow,mul_pow,mul_pow,sq_abs,hh,Real.sq_sqrt hl,← pow_mul, Nat.mul_comm m 2,pow_mul,Real.sq_sqrt hρ.le]
  convert h using 1 <;> ring
end TAC.FirNew
