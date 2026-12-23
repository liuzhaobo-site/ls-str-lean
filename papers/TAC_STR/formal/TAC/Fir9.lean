import LegacyPaper002.BurstGram
import TAC.FirJoin8
import TAC.FirNext
import TAC.Fir
namespace TAC.Fir9
open Paper002 Paper002.Moment Matrix TAC.FirNew GramCov.GrowthState TAC.Fir8 Real
set_option maxHeartbeats 2200000
variable {d : ℕ}

-- main.tex 643–647. Current and lagged rows before exit.
theorem previous (H : ℕ → Mat d) (v z : ℕ → Vec d) (ρ δ : ℝ)
    (hr : 0 < ρ) (hr1 : ρ < 1) (hd : δ ≤ 1)
    (hp : ∀ j, (H j).PosSemidef)
    (hstep : ∀ j a, ρ * energy (H j) a ≤ energy (H (j+1)) a)
    (hz : ∀ j a, (a ⬝ᵥ z j)^2 ≤ energy (H j) a)
    (l i q : ℕ) (hl : l ≤ i) (hi : i ≤ l+q)
    (x : Vec d) (hx : (x ⬝ᵥ (v l-z l))^2 ≤ δ*energy (H l) x) :
    (x ⬝ᵥ v l)^2 ≤ 4/(ρ^q)*energy (H i) x := by
  have he : 0 ≤ energy (H l) x := by simpa [energy] using (hp l).2 x
  have ha := hx.trans (mul_le_of_le_one_left he hd)
  rw [dotProduct_sub] at ha
  have hb : (x ⬝ᵥ v l)^2 ≤ 4*energy (H l) x := by
    nlinarith only [ha,hz l x,sq_nonneg (x ⬝ᵥ v l-2*(x ⬝ᵥ z l))]
  have h := (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le hr1.le
    (show i-l ≤ q by omega)) he).trans (move H x ρ hr (fun j => hstep j x) l i hl)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < ρ^q)]
  nlinarith only [h,mul_le_mul_of_nonneg_right hb (show 0 ≤ ρ^q by positivity)]

-- main.tex 657. Bound the residual by testing the row in the actual error direction.
theorem residual (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (r w : ℕ → ℝ) (i : ℕ) (δ L lam : ℝ)
    (hgain : closedGain p q (closedRun p q θ s r w i) ≠ 0)
    (hd : 0 < δ) (hl : 0 ≤ L) (ha : lam ≤ 1) :
    let e := (closedRun p q θ s r w i).1.1-θ
    ‖WithLp.toLp 2 e‖ ≤ δ/2 →
    (e ⬝ᵥ closedTrajectory p q θ s r w i)^2 ≤ 4*L*coordinateSquare e →
    lam * |closedResidual p q θ s r w i| ≤ δ * √L := by
  intro e he hv
  have heq : e ⬝ᵥ closedTrajectory p q θ s r w i = -closedResidual p q θ s r w i := by
    rw [dotProduct_comm]
    unfold e closedResidual closedTrajectory
    rw [dotProduct_sub, closed_ce _ _ _ _ hgain]
    ring
  rw [heq,neg_sq,coordinate_square_euclidean] at hv
  apply (mul_le_of_le_one_left (abs_nonneg _) ha).trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt hl]
  nlinarith only [hv,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2) hl]

-- main.tex 618–662. Discharge the post-update comparison, history metric,
-- residual and lag assumptions of the uniform projection estimate.
theorem nonexit (q : ℕ) (θ : Vec (0+(q+1)))
    (hg : θ (Fin.natAdd 0 0) ≠ 0)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z
      (Polynomial.ofFn (q+1) (trueInputCoefficients 0 q θ)) ≠ 0) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
    ∀ (s : ClosedState 0 q) (r w : ℕ → ℝ)
    (H D : ℕ → Mat (0+(q+1))) (lam : ℕ → ℝ) (ν δ L c : ℝ),
    let u : ClosedState 0 q := ((θ,s.1.2),s.2)
    let v := closedTrajectory 0 q θ s r w
    let z := closedTrajectory 0 q θ u r 0
    let e := fun i => (closedRun 0 q θ s r w i).1.1 - θ
    let b := ((Real.sqrt ρ)^q)⁻¹
    let d := ((0+(q+1):ℕ) : ℝ)
    let K := 4/ρ^q
    let Q := (2+2*d+q*(4*K))*b
    let P := fun n => ∀ j < n, ∀ a, (a ⬝ᵥ (v j-z j))^2 ≤ δ*energy (H j) a
    2 < ν → 0 < δ → δ ≤ 1 → 0 < L → 0 < c → 12*√δ ≤ 1-ρ →
    C*(d*δ) ≤ 1/2 → C*(d*δ)*Q ≤ Real.sqrt δ/2 →
    s.1.2.PosDef → (∀ j, closedGain 0 q (closedRun 0 q θ s r w j) ≠ 0) →
    H 0 = (c*L) • (1 : Mat (0+(q+1))) + vecMulVec (z 0) (z 0) →
    (∀ i, D i = vecMulVec (z i) (z i) + (3*√δ) • H i) →
    (∀ i, 0 ≤ lam i) →
    (∀ i, lam i^(1+ν/2) = trace ((informationPrefix s.1.2 D (i+1))⁻¹ * H i)) →
    (∀ i, H (i+1) = ρ • H i + vecMulVec (z (i+1)) (z (i+1)) +
        (L*lam i^ν) • (1 : Mat (0+(q+1)))) →
    (∀ i x, energy (H i) x ≤ L*coordinateSquare x) →
    Summable (fun i => lam i^ν) → (∑' i, lam i^ν) ≤ 1 →
    (∀ n x, (1-ρ)*(∑ i ∈ Finset.range n, energy (H i) x) ≤
      energy (informationPrefix s.1.2 D n) x) →
    (∀ j, ∀ i : Fin (0+(q+1)), j < i.val → ∀ k, |past q θ s r w j i k| ≤ √(c*L)) →
    (∀ n, P n → ‖WithLp.toLp 2 (e n)‖ ≤ δ/2) →
    (∀ i, lam i * |w i| ≤ δ * √L) → ∀ n, P n := by
  obtain ⟨ρ,C,hr,hr1,hc,hh⟩ := physical q θ hg hB
  refine ⟨ρ,C,hr,hr1,hc,?_⟩
  intro s r w H D lam ν δ L c u v z e b d K Q P hs hd hd1 hl hcp hsmall h1 h2 hi hgain h0 hD ha ht hu hbound hsum hts hb hhist he hw
  have hp (i) : (H i).PosDef := by
    induction i with
    | zero =>
      rw [h0]
      exact (PosDef.one.smul (mul_pos hcp hl)).add_posSemidef (outer_positive _)
    | succ i ih =>
      rw [hu]
      exact ((ih.smul hr).add_posSemidef (outer_positive _)).add_posSemidef
        (PosSemidef.one.smul (mul_nonneg hl.le (Real.rpow_nonneg (ha _) _)))
  have hx (i) (x : Vec (0+(q+1))) : 0 ≤ energy (H i) x := by simpa [energy] using (hp i).posSemidef.2 x
  have hn (x : Vec (0+(q+1))) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have ht0 (x : Vec (0+(q+1))) : energy (H 0) x = c*L*(x ⬝ᵥ x)+(x ⬝ᵥ z 0)^2 := by
    simp only [energy,h0,add_mulVec,dotProduct_add,outer_quadratic,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,one_mulVec]
  have step (i) (x : Vec (0+(q+1))) : ρ * energy (H i) x + (x ⬝ᵥ z (i+1))^2 ≤ energy (H (i+1)) x := by
    simp only [energy,hu i,add_mulVec,dotProduct_add,outer_quadratic,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,one_mulVec]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hl.le (rpow_nonneg (ha i) _)) (hn x))
  have hstep i x := (le_add_of_nonneg_right (sq_nonneg _)).trans (step i x)
  have hz (i) x : (x ⬝ᵥ z i)^2 ≤ energy (H i) x := by
    cases i with
    | zero => rw [ht0]; exact le_add_of_nonneg_left (mul_nonneg (mul_pos hcp hl).le (hn x))
    | succ i => exact (le_add_of_nonneg_left (mul_nonneg hr.le (hx i x))).trans (step i x)
  have hroot : √δ ≤ 1 := by simpa using Real.sqrt_le_sqrt hd1
  have htail := hh s r w H (informationPrefix s.1.2 D) lam ν δ K L (√(c*L)) hs hd hd1
    (by unfold K; positivity) hl.le h1 h2 hi ha hp hgain hu hstep hz (by
      intro a k
      rw [Real.sq_sqrt (by positivity),ht0]
      refine (mul_le_mul_of_nonneg_left ?_ (mul_pos hcp hl).le).trans (le_add_of_nonneg_right (sq_nonneg _))
      rw [sq]
      exact Finset.single_le_sum (f:=fun i => a i*a i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ k))
    hhist (by
      intro n hn' k
      have hco : (e n k)^2 ≤ coordinateSquare (e n) :=
        Finset.single_le_sum (f:=fun i => (e n i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)
      rw [coordinate_square_euclidean] at hco
      apply le_of_sq_le_sq _ hd.le
      rw [sq_abs]
      exact hco.trans (pow_le_pow_left₀ (norm_nonneg _) ((he n hn').trans (by linarith)) 2)) (by
      intro i hpre
      have hap : lam i ≤ 1 := by
        apply (Real.rpow_le_rpow_iff (ha i) zero_le_one (show 0 < ν by linarith)).mp
        rw [Real.one_rpow]
        exact (hsum.le_tsum i (fun j _ => Real.rpow_nonneg (ha j) _)).trans hts
      refine ⟨information_prefix_positive _ hi D (fun j => by
        rw [hD]; exact (outer_positive _).add ((hp j).posSemidef.smul (by positivity))) _,?_,?_,ht i,hw i,?_⟩
      · intro x
        simp only [closed_information]
        exact TAC.Stopped.compare _ H D v z _ _ (sqrt_nonneg δ) hroot hsmall
          (fun j => (hp j).posSemidef) hD _ x (fun j _ => hz j x)
          (fun j hj => by rw [Real.sq_sqrt hd.le]; exact hpre j hj x) (hb _ x)
      · intro l hli hil x
        rw [outer_quadratic]
        exact previous H v z ρ δ hr hr1 hd1 (fun j => (hp j).posSemidef) hstep hz l i q hli hil x
          (hpre l (by omega) x)
      · apply residual _ _ _ _ _ _ _ _ _ _ (hgain i) hd hl.le hap (he i (fun j hj => hpre j (by omega)))
        have hx' := previous H v z ρ δ hr hr1 hd1 (fun j => (hp j).posSemidef) hstep hz i i 0 le_rfl
          le_rfl (e i) (hpre i (by omega) (e i))
        simp only [pow_zero,div_one] at hx'
        exact hx'.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hbound i _) (by norm_num)))
  exact fun _ j _ => htail j

open MeasureTheory Filter Set
open scoped ENNReal ProbabilityTheory
universe u

-- main.tex 618–662. Actual closed trajectory, initial state random at restart.
-- The gain requirement holds only almost surely. Noise index i denotes w_{i+1}.
theorem safe (q : ℕ) (θ : Vec (0+(q+1)))
    (hg : θ (Fin.natAdd 0 0) ≠ 0)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z
      (Polynomial.ofFn (q+1) (trueInputCoefficients 0 q θ)) ≠ 0) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
    ∀ (ν δ Ks : ℝ),
    let b := ((Real.sqrt ρ)^q)⁻¹
    let d := ((0+(q+1):ℕ) : ℝ)
    let K := 4/ρ^q
    let Q := (2+2*d+q*(4*K))*b
    2 < ν → 0 < δ → δ ≤ 1 → 0 ≤ Ks → 12*√δ ≤ 1-ρ →
    C*(d*δ) ≤ 1/2 → C*(d*δ)*Q ≤ Real.sqrt δ/2 →
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (s : Ω → ClosedState 0 q)
    (r w : ℕ → Ω → ℝ) (H D : ℕ → Ω → Mat (0+(q+1))) (lam : ℕ → Ω → ℝ)
    (L c : ℝ) (S : Ω → WithTop ℕ),
    let A := fun ω => (s ω).1.2
    let run := fun ω => closedRun 0 q θ (s ω) (fun j => r j ω) (fun j => w j ω)
    let v := fun n ω => closedTrajectory 0 q θ (s ω) (fun j => r j ω) (fun j => w j ω) n
    let z := fun n ω => closedTrajectory 0 q θ ((θ,A ω),(s ω).2) (fun j => r j ω) 0 n
    let e := fun n ω => (run ω n).1.1 - θ
    let P := fun n ω => ∀ j < n, ∀ a, (a ⬝ᵥ (v j ω-z j ω))^2 ≤ δ*energy (H j ω) a
    0 < L → 0 < c → 1 ≤ δ*√L → R*L^(-ν/2) ≤ 1/2 →
    Measurable[F 0] A → (∀ ω, (A ω).PosDef) → (∀ ω, quadraticLower L (A ω)) →
    (∀ ω, energy (A ω) (e 0 ω) / L ≤ δ^2/16) →
    (∀ n, Measurable[F 0] (D n)) → (∀ n, Measurable[F 0] (lam n)) →
    (∀ n, Measurable[F n] (v n)) → (∀ n, Measurable (e n)) →
    (∀ n : ℕ, MeasurableSet[F n] {ω | S ω ≤ (n : WithTop ℕ)}) →
    (∀ (n : ℕ) ω, (n : WithTop ℕ) ≤ S ω ↔ P n ω) →
    (∀ n, Measurable[F (n+1)] (w n)) →
    (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
    (∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w n ω| ^ ν)) ≤ᵐ[μ] fun _ => ENNReal.ofReal Ks) →
    (∀ᵐ ω ∂μ, ∀ j, closedGain 0 q (run ω j) ≠ 0) →
    (∀ ω, H 0 ω = (c*L) • (1 : Mat (0+(q+1))) + vecMulVec (z 0 ω) (z 0 ω)) →
    (∀ i ω, D i ω = vecMulVec (z i ω) (z i ω) + (3*√δ) • H i ω) →
    (∀ i ω, 0 ≤ lam i ω) →
    (∀ i ω, lam i ω^(1+ν/2) = trace ((informationPrefix (A ω) (fun j => D j ω) (i+1))⁻¹ * H i ω)) →
    (∀ i ω, H (i+1) ω = ρ • H i ω + vecMulVec (z (i+1) ω) (z (i+1) ω) +
        (L*lam i ω^ν) • (1 : Mat (0+(q+1)))) →
    (∀ i ω, (H i ω).PosSemidef) →
    (∀ i ω x, (x ⬝ᵥ z i ω)^2 ≤ energy (H i ω) x) →
    (∀ i ω x, energy (H i ω) x ≤ L*coordinateSquare x) →
    (∀ ω, Summable (fun i => lam i ω^ν)) → (∀ ω, (∑' i, lam i ω^ν) ≤ 1) →
    (∀ n ω x, (1-ρ)*(∑ i ∈ Finset.range n, energy (H i ω) x) ≤
      energy (informationPrefix (A ω) (fun i => D i ω) n) x) →
    (∀ ω j, ∀ i : Fin (0+(q+1)), j < i.val → ∀ k,
      |past q θ (s ω) (fun l => r l ω) (fun l => w l ω) j i k| ≤ √(c*L)) →
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, ω ∈ E → ∀ n, leverage (run ω n).1.2 (v n ω) ≤ 4) ∧
      (∀ᵐ ω ∂μ, 1/2 ≤ μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω) := by
  obtain ⟨ρ,C,hr,hr1,hc,hh⟩ := nonexit q θ hg hB
  refine ⟨ρ,C,hr,hr1,hc,?_⟩
  intro ν δ Ks b d K Q hs hd hd1 hk hsmall h1 h2
  obtain ⟨R,hR,h⟩ := TAC.Stopped.simultaneous.{u} (0+(q+1)) ν Ks δ ρ hs hd hk
    (by simpa using Real.sqrt_le_sqrt hd1) hsmall
  refine ⟨R,hR,?_⟩
  intro Ω m μ inst F s r w H D lam L c S A run v z e P hl hcp hlarge hhalf hA hi hlow hprior hDm hlm hv hem hS hP hwm hm hn hgain h0 hD ha ht hu hp hz hbound hsum hts hb hhist
  have hrow (i) (ω) (hi : P (i+1) ω) (x) :
      (x ⬝ᵥ v i ω)^2 ≤ 4*L*coordinateSquare x := by
    have hx := hi i (by omega) x
    have hx' : 0 ≤ energy (H i ω) x := by simpa [energy] using (hp i ω).2 x
    have ha := hx.trans (mul_le_of_le_one_left hx' hd1)
    rw [dotProduct_sub] at ha
    nlinarith only [ha,hz i ω x,hbound i ω x,sq_nonneg (x ⬝ᵥ v i ω-2*(x ⬝ᵥ z i ω))]
  have hvB (n : ℕ) (ω) (h : P (n+1) ω) : coordinateSquare (v n ω) ≤ 4*L := by
    have heq : v n ω ⬝ᵥ v n ω = coordinateSquare (v n ω) := by simp [coordinateSquare,dotProduct,pow_two]
    have hx := hrow n ω h (v n ω)
    rw [heq] at hx
    nlinarith [sq_nonneg (coordinateSquare (v n ω)-4*L)]
  let W := fun j => w (j-1)
  have hearly (n : ℕ) ω (h : (n : WithTop ℕ) < S ω) : P (n+1) ω := by
    apply (hP _ _).mp
    cases hS' : S ω with
    | top => exact le_top
    | coe k => rw [hS'] at h; exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp h)
  have hprob := h μ F S v z e H D A W lam (√(4*L)) L hA hi hDm hp hv hem hS
    (by positivity) (fun n ω h' => Real.le_sqrt_of_sq_le (by rw [← coordinate_square_euclidean]; exact hvB n ω (hearly n ω h')))
    hwm hm hn hD hz (fun n ω h' => hearly n ω h' n (by omega)) hb hl hlow hprior
    (fun n ω => by
      have hne := closed_normal_equation 0 q θ (s ω) (hi ω) (fun j => r j ω) (fun j => w j ω) n
      rw [closed_information] at hne
      exact hne) hlarge hlm ha hsum hts
  let E := {ω | ∃ n : ℕ, (n : WithTop ℕ) ≤ S ω ∧ δ/2 < ‖WithLp.toLp 2 (e n ω)‖}
  let G := {ω | ∃ j, δ*√L < lam j ω * |w j ω|}
  have hE : MeasurableSet E := by
    simp only [E,Set.setOf_exists, Set.setOf_and]
    refine MeasurableSet.iUnion fun n => MeasurableSet.inter ?_ (measurableSet_lt measurable_const (euclidean_norm_measurable _ (hem n)))
    cases n with
    | zero => simp
    | succ n =>
      have heq : {ω | ((n+1:ℕ) : WithTop ℕ) ≤ S ω} = {ω | S ω ≤ (n : WithTop ℕ)}ᶜ := by
        ext ω
        simp only [mem_setOf_eq,mem_compl_iff,not_le]
        exact ⟨fun h => lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)) h, FirStoppedScore.next_le_stopping (S ω) n⟩
      rw [heq]
      exact ((F.le n) _ (hS n)).compl
  have hG : MeasurableSet G := by
    rw [show G = ⋃ j, {ω | δ*√L < lam j ω * |w j ω|} by ext; simp [G]]
    exact MeasurableSet.iUnion fun j => measurableSet_lt measurable_const
      (((hlm j).mono (F.le 0) le_rfl).mul (continuous_abs.measurable.comp ((hwm j).mono (F.le _) le_rfl)))
  refine ⟨(E ∪ G)ᶜ,(hE.union hG).compl,?_,?_⟩
  · filter_upwards [hgain] with ω hg'
    intro hω n
    have he : ∀ n, P n ω → ‖WithLp.toLp 2 (e n ω)‖ ≤ δ/2 :=
      fun n hn => le_of_not_gt fun h' => hω (Or.inl ⟨n,(hP _ _).mpr hn,h'⟩)
    have hs' := hh (s ω) (fun j => r j ω) (fun j => w j ω) (fun j => H j ω)
      (fun j => D j ω) (fun j => lam j ω) ν δ L c hs hd hd1 hl hcp hsmall h1 h2 (hi ω) hg'
      (h0 ω) (fun j => hD j ω) (fun j => ha j ω) (fun j => ht j ω) (fun j => hu j ω)
      (fun j => hbound j ω) (hsum ω) (hts ω) (fun j => hb j ω) (hhist ω) he
      (fun j => le_of_not_gt fun h' => hω (Or.inr ⟨j,h'⟩))
    have hpos := closed_information_positive 0 q θ (s ω) (hi ω) (fun j => r j ω) (fun j => w j ω) n
    have hx := hvB n ω (hs' (n+1))
    let x := (run ω n).1.2⁻¹ *ᵥ v n ω
    have hlow' : L*coordinateSquare x ≤ energy (run ω n).1.2 x := by
      have h0' : L*coordinateSquare x ≤ energy (A ω) x := by simpa only [energy,coordinateSquare,dotProduct,pow_two] using hlow ω x
      unfold run
      rw [closed_information]
      exact h0'.trans (by
        change energy (A ω) x ≤ x ⬝ᵥ (informationPrefix (A ω) (fun j => vecMulVec (v j ω) (v j ω)) n *ᵥ x)
        rw [information_prefix_quadratic]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by rw [outer_quadratic]; positivity))
    have hmul : (run ω n).1.2 *ᵥ x = v n ω := by
      unfold x
      rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit),one_mulVec]
    rw [energy,hmul,dotProduct_comm] at hlow'
    have hdot := BurstWindow.dot_square_coordinate_bound (v n ω) x
    change v n ω ⬝ᵥ x ≤ 4
    nlinarith only [hdot,hlow',mul_le_mul_of_nonneg_right hx (show 0 ≤ coordinateSquare x by rw [coordinate_square_euclidean]; positivity),sq_nonneg (v n ω ⬝ᵥ x-4)]
  · let one : Ω → ℝ := fun _ => 1
    have heq : (E ∪ G)ᶜ.indicator one = one - (E ∪ G).indicator one := by
      ext ω
      by_cases h' : ω ∈ E ∪ G <;> simp only [Pi.sub_apply,Set.indicator,mem_compl_iff,h',not_true_eq_false,not_false_eq_true,if_true,if_false,sub_self,sub_zero]
    change ∀ᵐ ω ∂μ, 1/2 ≤ μ[(E ∪ G)ᶜ.indicator one | F 0] ω
    rw [heq]
    have hi : Integrable one μ := integrable_const _
    filter_upwards [hprob,condExp_sub hi (hi.indicator (hE.union hG)) (F 0)] with ω hx hy
    rw [hy,Pi.sub_apply,show μ[one | F 0] = one from condExp_const (F.le 0) _]
    have hu : μ[(E ∪ G).indicator one | F 0] ω ≤ 1/2 := hx.trans hhalf
    change 1/2 ≤ (1:ℝ) - _
    linarith
end TAC.Fir9
