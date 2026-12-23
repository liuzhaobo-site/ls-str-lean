import TAC.ArxIdentity
import TAC.Normalized9
import Paper.InnovationBlocks
namespace TAC.Blocks
open Paper002 Matrix MeasureTheory Polynomial Paper002.Moment.BurstWindow
set_option maxHeartbeats 1300000
-- main.tex 387–398. First output coordinate gives exactly the lag-one filter.
theorem physical_minimum (p q : ℕ) (hp : 0 < p) (θ : Vec (p+(q+1))) :
    let N := fun x => symbolMap p q θ x - impulseInputPolynomial p q x
    ∃ v : Mat (p+(q+1)) → Vec (p+(q+1)), Measurable v ∧
      ∀ A : Mat (p+(q+1)), A.PosDef →
      N (v A) = X * impulseInputPolynomial p q θ ∧
      (∀ u, N u = 0 → (A *ᵥ v A) ⬝ᵥ u = 0) ∧
      ∀ u, N u = X * impulseInputPolynomial p q θ → energy A (v A) ≤ energy A u := by
  intro N
  let J : Vec (p+(q+1)) →ₗ[ℝ] ℝ[X] := {
    toFun := impulseInputPolynomial p q
    map_add' := by
      intro v w
      simp only [impulseInputPolynomial,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intro c v
      simp only [impulseInputPolynomial,Pi.smul_apply,smul_eq_mul,map_mul,
        RingHom.id_apply,smul_eq_C_mul,mul_assoc,← Finset.mul_sum] }
  let i : Fin p := ⟨0,hp⟩
  let e : Vec (p+(q+1)) := Pi.single (Fin.castAdd (q+1) i) 1
  have hi : impulseInputPolynomial p q e = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have h : Fin.natAdd p j ≠ Fin.castAdd (q+1) i := by
      intro h
      have h' := congrArg Fin.val h
      simp [i] at h'
      omega
    simp [e,Pi.single_eq_of_ne h]
  have ho : impulseOutputPolynomial p q e = X := by
    unfold impulseOutputPolynomial
    rw [Finset.sum_eq_single i]
    · simp [e,i]
    · intro j _ h
      have h' : Fin.castAdd (q+1) j ≠ Fin.castAdd (q+1) i := by
        intro he
        exact h (Fin.ext (congrArg (@Fin.val (p+(q+1))) he))
      simp [e,Pi.single_eq_of_ne h']
    · simp
  have he : (symbolMap p q θ - J) e = X * impulseInputPolynomial p q θ := by
    simp only [LinearMap.sub_apply,symbolMap,LinearMap.coe_mk,AddHom.coe_mk,J,hi,ho]
    ring
  obtain ⟨v,hm,h⟩ := minimize (symbolMap p q θ - J) e
  refine ⟨v,hm,fun A ha => ?_⟩
  have hu := h A ha
  rw [he] at hu
  exact hu

-- main.tex 400–408. Known history and first feedback coefficient at a block boundary.
theorem score_split {Ω : Type*} [m : MeasurableSpace Ω] {d : ℕ}
    (F : Filtration ℕ m) (w : ℕ → Ω → ℝ)
    (z : ℕ → Ω → Vec d) (v a : Ω → Vec d)
    (hw : ∀ i, Measurable[F (i+1)] (w i))
    (hz : ∀ i, Measurable[F 0] (z i))
    (hv : Measurable[F 0] v) (ha : Measurable[F 0] a) (n : ℕ) :
    let W := fun t ω => v ω ⬝ᵥ a ω + ∑ i ∈ Finset.range t,
       (v ω ⬝ᵥ z i ω + if i = 0 then 0 else w (i-1) ω)*w i ω
    let r := fun j ω => v ω ⬝ᵥ z (n+j) ω + if j = 0 ∧ n ≠ 0 then w (n-1) ω else 0
    Measurable[F n] (W n) ∧ (∀ j, Measurable[F n] (r j)) ∧
    ∀ N ω, W (n+N) ω = W n ω + ∑ j ∈ Finset.range N,
      (r j ω + if j = 0 then 0 else w (n+(j-1)) ω)*w (n+j) ω := by
  intro W r
  have hv' := hv.mono (F.mono (Nat.zero_le n)) le_rfl
  have hz' j := @measurable_dot_product Ω (F n) d v (z j) hv' ((hz j).mono (F.mono (Nat.zero_le n)) le_rfl)
  refine ⟨?_,?_,?_⟩
  · refine (@measurable_dot_product Ω (F n) d v a hv' (ha.mono (F.mono (Nat.zero_le n)) le_rfl)).add ?_
    refine Finset.measurable_fun_sum (Finset.range n) fun i hi => ?_
    have hlt := Finset.mem_range.mp hi
    refine Measurable.mul ((hz' i).add ?_) ((hw i).mono (F.mono hlt) le_rfl)
    by_cases h : i = 0
    · simp [h]
    · simp only [if_neg h]
      exact (hw (i-1)).mono (F.mono (by omega)) le_rfl
  · intro j
    refine (hz' (n+j)).add ?_
    by_cases h : j = 0 ∧ n ≠ 0
    · simp only [if_pos h]
      exact (hw (n-1)).mono (F.mono (by omega)) le_rfl
    · simp [h]
  · intro N ω
    unfold W
    rw [Finset.sum_range_add,← add_assoc]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    cases j with
    | zero => cases n <;> simp [r]
    | succ j => simp [r,← Nat.add_assoc]

-- main.tex 387–390. The disturbance term is exactly w_j (zero at j=0).
theorem isolate (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (hg : θ (Fin.natAdd p 0) ≠ 0) (r w : ℕ → ℝ)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z (impulseInputPolynomial p q θ) ≠ 0) :
    let u : ClosedState p q := ((θ,s.1.2),s.2)
    ∃ c : ℕ → ℝ, Summable (fun n => |c n|) ∧ ∀ v : Vec (p+(q+1)),
    symbolMap p q θ v - impulseInputPolynomial p q v = X*impulseInputPolynomial p q θ →
    ∀ j, v ⬝ᵥ closedTrajectory p q θ s r w j -
      PowerSeries.coeff j (PowerSeries.mk c * (symbolMap p q θ v : PowerSeries ℝ) *
        PowerSeries.mk (closedResidual p q θ s r w)) =
      v ⬝ᵥ closedTrajectory p q θ u r 0 j + if j = 0 then 0 else w (j-1) := by
  intro u
  obtain ⟨c,_,hc,_,hi⟩ := GramCov.SourceWeak.minimum_phase_causal_inverse _ hB
  refine ⟨c,hc,?_⟩
  intro v hv j
  have ht := arx_transfer p q θ v s hg r w
  dsimp only at ht
  have he : (1-impulseOutputPolynomial p q θ)*impulseInputPolynomial p q v +
      impulseInputPolynomial p q θ*impulseOutputPolynomial p q v = symbolMap p q θ v := by
    simp [symbolMap]
  rw [he,hv,Polynomial.coe_mul,Polynomial.coe_X] at ht
  have hh := congrArg (fun a : PowerSeries ℝ => PowerSeries.mk c * a) ht
  simp only [← mul_assoc,mul_add] at hh
  rw [mul_comm (PowerSeries.mk c) (impulseInputPolynomial p q θ : PowerSeries ℝ),hi,one_mul,
      mul_right_comm (PowerSeries.mk c) PowerSeries.X,
      mul_comm (PowerSeries.mk c) (impulseInputPolynomial p q θ : PowerSeries ℝ),hi,one_mul] at hh
  have h := congrArg (PowerSeries.coeff j) hh
  have hw : PowerSeries.coeff j (PowerSeries.X * PowerSeries.mk w) =
      if j = 0 then 0 else w (j-1) := by
    cases j with
    | zero => simp [PowerSeries.coeff_mul]
    | succ i => rw [PowerSeries.coeff_succ_X_mul]; simp
  rw [PowerSeries.coeff_mk,sub_dotProduct,map_add,hw,dotProduct_comm _ v,dotProduct_comm _ v] at h
  unfold u
  linarith only [h]
end TAC.Blocks
