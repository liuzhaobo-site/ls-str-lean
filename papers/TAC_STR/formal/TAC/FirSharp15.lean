import TAC.Fir12
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open Paper002.Moment.FirStoppedScore
open scoped ENNReal ProbabilityTheory Topology MatrixOrder
namespace TAC.Fir12
universe u
set_option maxHeartbeats 2600000
open TAC.Fir9 TAC.FirNew GramCov.GrowthState
open GuoBursts
-- main.tex 619–661. The quarter bound gives leverage at most one.
theorem sharpLocal (q : ℕ) (θ : Vec (0+(q+1)))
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
    0 < L → 0 < c → 1 ≤ δ*√L →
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
    (∀ ω, H 0 ω = (c*L) • (1 : Mat (0+(q+1))) + vecMulVec (z 0 ω) (z 0 ω)) →
    (∀ i ω, D i ω = vecMulVec (z i ω) (z i ω) + (3*√δ) • H i ω) →
    (∀ i ω, 0 ≤ lam i ω) →
    (∀ i ω, lam i ω^(1+ν/2) = trace ((informationPrefix (A ω) (fun j => D j ω) (i+1))⁻¹ * H i ω)) →
    (∀ i ω, H (i+1) ω = ρ • H i ω + vecMulVec (z (i+1) ω) (z (i+1) ω) +
        (L*lam i ω^ν) • (1 : Mat (0+(q+1)))) →
    (∀ i ω, (H i ω).PosSemidef) →
    (∀ i ω x, (x ⬝ᵥ z i ω)^2 ≤ energy (H i ω) x) →
    (∀ i ω x, energy (H i ω) x ≤ (L/4)*coordinateSquare x) →
    (∀ ω, Summable (fun i => lam i ω^ν)) → (∀ ω, (∑' i, lam i ω^ν) ≤ 1) →
    (∀ n ω x, (1-ρ)*(∑ i ∈ Finset.range n, energy (H i ω) x) ≤
      energy (informationPrefix (A ω) (fun i => D i ω) n) x) →
    (∀ ω j, ∀ i : Fin (0+(q+1)), j < i.val → ∀ k,
      |past q θ (s ω) (fun l => r l ω) (fun l => w l ω) j i k| ≤ √(c*L)) →
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, ω ∈ E → (∀ j, closedGain 0 q (run ω j) ≠ 0) → ∀ n, ‖WithLp.toLp 2 (e n ω)‖ ≤ δ/2 ∧ leverage (run ω n).1.2 (v n ω) ≤ 1) ∧
      (∀ᵐ ω ∂μ, 1-R*L^(-ν/2) ≤ μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω) := by
  obtain ⟨ρ,C,hr,hr1,hc,hh⟩ := nonexit q θ hg hB
  refine ⟨ρ,C,hr,hr1,hc,?_⟩
  intro ν δ Ks b d K Q hs hd hd1 hk hsmall h1 h2
  obtain ⟨R,hR,h⟩ := TAC.Stopped.simultaneous.{u} (0+(q+1)) ν Ks δ ρ hs hd hk
    (by simpa using Real.sqrt_le_sqrt hd1) hsmall
  refine ⟨R,hR,?_⟩
  intro Ω m μ inst F s r w H D lam L c S A run v z e P hl hcp hlarge hA hi hlow hprior hDm hlm hv hem hS hP hwm hm hn h0 hD ha ht hu hp hz hbound hsum hts hb hhist
  have hrow (i) (ω) (hi : P (i+1) ω) (x) :
      (x ⬝ᵥ v i ω)^2 ≤ L*coordinateSquare x := by
    have hx := hi i (by omega) x
    have hx' : 0 ≤ energy (H i ω) x := by simpa [energy] using (hp i ω).2 x
    have ha := hx.trans (mul_le_of_le_one_left hx' hd1)
    rw [dotProduct_sub] at ha
    nlinarith only [ha,hz i ω x,hbound i ω x,sq_nonneg (x ⬝ᵥ v i ω-2*(x ⬝ᵥ z i ω))]
  have hvB (n : ℕ) (ω) (h : P (n+1) ω) : coordinateSquare (v n ω) ≤ L := by
    have heq : v n ω ⬝ᵥ v n ω = coordinateSquare (v n ω) := by simp [coordinateSquare,dotProduct,pow_two]
    have hx := hrow n ω h (v n ω)
    rw [heq] at hx
    nlinarith [sq_nonneg (coordinateSquare (v n ω)-L)]
  let W := fun j => w (j-1)
  have hearly (n : ℕ) ω (h : (n : WithTop ℕ) < S ω) : P (n+1) ω := by
    apply (hP _ _).mp
    cases hS' : S ω with
    | top => exact le_top
    | coe k => rw [hS'] at h; exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp h)
  have hprob := h μ F S v z e H D A W lam (√(L)) L hA hi hDm hp hv hem hS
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
  · filter_upwards with ω
    intro hω hg' n
    have he : ∀ n, P n ω → ‖WithLp.toLp 2 (e n ω)‖ ≤ δ/2 :=
      fun n hn => le_of_not_gt fun h' => hω (Or.inl ⟨n,(hP _ _).mpr hn,h'⟩)
    have hs' := hh (s ω) (fun j => r j ω) (fun j => w j ω) (fun j => H j ω)
      (fun j => D j ω) (fun j => lam j ω) ν δ L c hs hd hd1 hl hcp hsmall h1 h2 (hi ω) hg'
      (h0 ω) (fun j => hD j ω) (fun j => ha j ω) (fun j => ht j ω) (fun j => hu j ω)
      (fun j x => (hbound j ω x).trans (mul_le_mul_of_nonneg_right (by linarith : L/4 ≤ L) (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (hsum ω) (hts ω) (fun j => hb j ω) (hhist ω) he
      (fun j => le_of_not_gt fun h' => hω (Or.inr ⟨j,h'⟩))
    refine ⟨he n (hs' n),?_⟩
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
    change v n ω ⬝ᵥ x ≤ 1
    nlinarith only [hdot,hlow',mul_le_mul_of_nonneg_right hx (show 0 ≤ coordinateSquare x by rw [coordinate_square_euclidean]; positivity),sq_nonneg (v n ω ⬝ᵥ x-1)]
  · let one : Ω → ℝ := fun _ => 1
    have heq : (E ∪ G)ᶜ.indicator one = one - (E ∪ G).indicator one := by
      ext ω
      by_cases h' : ω ∈ E ∪ G <;> simp only [Pi.sub_apply,Set.indicator,mem_compl_iff,h',not_true_eq_false,not_false_eq_true,if_true,if_false,sub_self,sub_zero]
    change ∀ᵐ ω ∂μ, 1-R*L^(-ν/2) ≤ μ[(E ∪ G)ᶜ.indicator one | F 0] ω
    rw [heq]
    have hi : Integrable one μ := integrable_const _
    filter_upwards [hprob,condExp_sub hi (hi.indicator (hE.union hG)) (F 0)] with ω hx hy
    rw [hy,Pi.sub_apply,show μ[one | F 0] = one from condExp_const (F.le 0) _]
    exact sub_le_sub_left hx 1

-- main.tex 581–593, 656–661. Choose c before the initial state.
theorem sharpFixed (q : ℕ) (θ : Vec (0+(q+1)))
    (hg : θ (Fin.natAdd 0 0) ≠ 0)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z
      (Polynomial.ofFn (q+1) (trueInputCoefficients 0 q θ)) ≠ 0)
    (ν : ℝ) (hs : 2 < ν) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ Y Ks : ℝ, 0 ≤ Ks →
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ c : ℝ in 𝓝[>] 0,
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (s : Ω → ClosedState 0 q)
    (r w : ℕ → Ω → ℝ) (L : ℝ),
    let A := fun ω => (s ω).1.2
    let run := fun ω => closedRun 0 q θ (s ω) (fun j => r j ω) (fun j => w j ω)
    let v := fun n ω => closedTrajectory 0 q θ (s ω) (fun j => r j ω) (fun j => w j ω) n
    0 < L →
    Measurable[F 0] s → (∀ ω, (A ω).PosDef) → (∀ ω, quadraticLower L (A ω)) →
    (∀ ω, energy (A ω) ((s ω).1.1 - θ) / L ≤ δ^2/16) →
    (∀ ω, 1+physicalHistorySquare 0 q (s ω) ≤ c*L) →
    (∀ n, Measurable[F 0] (r n)) → (∀ n ω, |r n ω| ≤ Y) →
    (∀ n, Measurable[F (n+1)] (w n)) →
    (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
    (∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w n ω| ^ ν)) ≤ᵐ[μ] fun _ => ENNReal.ofReal Ks) →
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, ω ∈ E → (∀ j, closedGain 0 q (run ω j) ≠ 0) → ∀ n,
        ‖WithLp.toLp 2 ((run ω n).1.1 - θ)‖ ≤ δ/2 ∧ leverage (run ω n).1.2 (v n ω) ≤ 1) ∧
      (∀ᵐ ω ∂μ, 1-R*L^(-ν/2) ≤ μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω) := by
  obtain ⟨ρ,C,hr,hr1,hc,h⟩ := sharpLocal.{u} q θ hg hB
  let d := ((0+(q+1):ℕ) : ℝ)
  let Q := (2+2*d+q*(4*(4/ρ^q)))*((√ρ)^q)⁻¹
  have he : Tendsto (fun x : ℝ => √x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have ha : Tendsto (fun x : ℝ => C*(d*x)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0))).const_mul d).const_mul C
  have hb : Tendsto (fun x : ℝ => C*(d*√x)*Q) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((he.const_mul d).const_mul C).mul_const Q
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    (show Tendsto (fun x : ℝ => 12*√x) (𝓝[>] 0) (𝓝 0) by simpa using he.const_mul 12).eventually
      (ge_mem_nhds (by linarith : 0 < 1-ρ)),
    ha.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hb.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with δ hd hd1 hsmall h1 h2
  change 0 < δ at hd
  change δ < 1 at hd1
  have ht : C*(d*δ)*Q ≤ √δ/2 := by
    have hm := mul_le_mul_of_nonneg_right (show C*(d*√δ)*Q ≤ 1/2 from h2) (Real.sqrt_nonneg δ)
    calc
      _ = C*(d*√δ)*Q*√δ := by nth_rw 1 [← Real.sq_sqrt hd.le]; ring
      _ ≤ _ := by linarith only [hm]
  intro Y Ks hk
  obtain ⟨R,hR,hu⟩ := h ν δ Ks hs hd hd1.le hk hsmall h1 ht
  have hp : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) (trueInputCoefficients 0 q θ)).map
      Complex.ofRealHom).eval z ≠ 0 := by
    intro z hz
    simpa only [Polynomial.eval_map,Polynomial.aeval_def] using hB z hz
  obtain ⟨K,hK,hk'⟩ := TAC.Fir.physical_lemma_seven 0 q θ hp Y ρ hr.le hr1
  refine ⟨R,hR,?_⟩
  filter_upwards [self_mem_nhdsWithin,hk' δ ν hd hs,
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : 0 < δ^2)),
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : 0 < (1/4)/K))] with c hcp hrec hδc hkc
  change 0 < c at hcp
  have hkc' : K*c ≤ 1/4 := by rw [mul_comm]; exact ((lt_div_iff₀ hK).mp hkc).le
  intro Ω m μ inst F s r w L A run v hl hm hi hlow he0 hhist hrm hry hwm hmean hnoise
  have hlarge : 1 ≤ δ*√L := by
    obtain ⟨ω, _⟩ := (show ∀ᵐ _ ∂μ, True from Filter.Eventually.of_forall fun _ => trivial).exists
    have hn : 0 ≤ physicalHistorySquare 0 q (s ω) := physical_history_square_nonneg _ _ _
    have hle := (hhist ω).trans (mul_le_mul_of_nonneg_right (le_of_lt (show c < δ^2 from hδc)) hl.le)
    have hsq : 1 ≤ (δ*√L)^2 := by rw [mul_pow, Real.sq_sqrt hl.le]; linarith
    nlinarith [show 0 ≤ δ*√L by positivity]
  let t := fun ω => pad q (s ω)
  have htm : Measurable[F 0] t := (padding_measurable q).comp hm
  let z := fun n ω => ideal9 0 q θ (t ω) (fun j => r j ω) n
  have hz (n) : Measurable[F 0] (z n) := by
    let b := fun ω => ((θ,A ω),(t ω).2)
    have hbm : Measurable[F 0] b := (measurable_const.prodMk hm.fst.snd).prodMk htm.snd
    letI : MeasurableSpace Ω := F 0
    have hrun (j) : Measurable (fun ω => closedRun 0 q θ (b ω) (fun l => r l ω) 0 j) := by
      induction j with
      | zero => exact hbm
      | succ j ih => exact measurable_closed_step _ _ _ _ _ _ ih (hrm j) measurable_const
    exact measurable_closed_phi _ _ _ _ (hrun n) (hrm n)
  have hrows (ω) := hrec L hl (t ω) (fun j => r j ω) (hi ω)
    (fun x => by simpa only [coordinateSquare,dotProduct,pow_two] using hlow ω x) (fun j => hry j ω)
    (by unfold t; rw [padding_history]; exact hhist ω)
  choose T H a hrow using hrows
  let B := fun n ω => T ω n
  let J := fun n ω => H ω n
  let lam := fun n ω => a ω n
  let D := fun n ω => vecMulVec (z n ω) (z n ω) + (3*√δ) • J n ω
  have ha0 : Measurable[F 0] (B 0) := by
    rw [show B 0 = A from funext fun ω => (hrow ω).1]
    exact hm.fst.snd
  have hj0 : Measurable[F 0] (J 0) := by
    rw [show J 0 = fun ω => (c*L) • (1 : Mat (0+(q+1))) + vecMulVec (z 0 ω) (z 0 ω)
      from funext fun ω => (hrow ω).2.1]
    letI : MeasurableSpace Ω := F 0
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro k
    exact measurable_const.add (((measurable_pi_apply i).comp (hz 0)).mul ((measurable_pi_apply k).comp (hz 0)))
  have hknown := @known Ω (F 0) _ B J lam z ν δ L ρ hs ha0 hj0 hz
    (fun j ω => (hrow ω).2.2.1 j) (fun j ω => (hrow ω).2.2.2.1 j)
    (fun j ω => (hrow ω).2.2.2.2.1 j)
  have hdm (n) : Measurable[F 0] (D n) := by
    letI : MeasurableSpace Ω := F 0
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro k
    exact (((measurable_pi_apply i).comp (hz n)).mul ((measurable_pi_apply k).comp (hz n))).add
      (measurable_const.mul ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp (hknown n).2.1)))
  let v' := fun n ω => closedTrajectory 0 q θ (t ω) (fun j => r j ω) (fun j => w j ω) n
  have hrun := closed_run_initial_adapted F 0 q θ t htm r w hrm hwm
  have hv (n) : Measurable[F n] (v' n) := @measurable_closed_phi Ω (F n) _ _ _ _ (hrun n)
    ((hrm n).mono (F.mono (Nat.zero_le _)) le_rfl)
  obtain ⟨S,hS,hP⟩ := stopping F v' z J δ hv hz (fun n => (hknown n).2.1)
  have hB' (ω) (n) : informationPrefix (A ω) (fun j => D j ω) n = B n ω := by
    induction n with
    | zero => simpa [informationPrefix] using (hrow ω).1.symm
    | succ n ih =>
      rw [show B (n+1) ω = B n ω + D n ω from (hrow ω).2.2.1 n, ← ih]
      simp [informationPrefix,Finset.sum_range_succ,add_assoc]
  have hJ (n) (ω) : (J n ω).PosSemidef := ((hrow ω).2.2.2.2.2.1 n).1
  have htrace (i) (ω) : lam i ω^(1+ν/2) = trace ((informationPrefix (A ω) (fun j => D j ω) (i+1))⁻¹ * J i ω) := by
    rw [hB']
    exact ((hrow ω).2.2.2.1 i).2
  have hsum (n) (ω) (x) : (1-ρ)*(∑ i ∈ Finset.range n, energy (J i ω) x) ≤
      energy (informationPrefix (A ω) (fun i => D i ω) n) x := by
    rw [hB']
    exact (hrow ω).2.2.2.2.2.2.2.2 n x
  obtain ⟨E,hE,hgood,hprob⟩ := hu μ F t r w J D lam L c S hl hcp hlarge hm.fst.snd hi hlow he0 hdm
    (fun n => (hknown n).2.2) hv (fun n => ((hrun n).fst.fst.sub measurable_const).mono (F.le _) le_rfl)
    hS hP hwm hmean hnoise (fun ω => (hrow ω).2.1) (fun _ _ => rfl)
    (fun j ω => ((hrow ω).2.2.2.1 j).1) htrace
    (fun j ω => (hrow ω).2.2.2.2.1 j) hJ
    (fun n ω => row_bound (H ω) (fun i => z i ω) (a ω) ρ c L ν hr.le hcp.le hl.le
      (hrow ω).2.1 (fun j => ((hrow ω).2.2.2.1 j).1) (hrow ω).2.2.2.2.1 (fun i => hJ i ω) n)
    (fun n ω x => (((hrow ω).2.2.2.2.2.1 n).2 x).trans (mul_le_mul_of_nonneg_right
      (show K*c*L ≤ L/4 by linarith [mul_le_mul_of_nonneg_right hkc' hl.le]) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    (fun ω => (hrow ω).2.2.2.2.2.2.1)
    (fun ω => by linarith only [hcp,(hrow ω).2.2.2.2.2.2.2.1]) hsum
    (fun ω => padding_past q θ (s ω) _ _ c L (hhist ω))
  refine ⟨E,hE,?_,hprob⟩
  filter_upwards [hgood] with ω hω
  intro hmem hgain n
  have heq := padding q θ (s ω) (fun j => r j ω) (fun j => w j ω)
  have ht' := hω hmem (fun j => by
    unfold closedGain
    rw [(heq j).1]
    exact hgain j) n
  unfold closedTrajectory at ht'
  rw [(heq n).1,(heq n).2] at ht'
  exact ht'
end TAC.Fir12
