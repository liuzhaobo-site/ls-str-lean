import LegacyPaper002.FirStoppedScore

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial
open scoped ENNReal ProbabilityTheory Topology MatrixOrder
namespace Paper002.Moment.FirStoppedScore
universe u

theorem normal_equation_norm_bound {d : ℕ} (S₀ S : Mat d) (e₀ e N : Vec d) (L δ : ℝ)
    (h₀ : S₀.PosDef) (hS : S.PosDef) (hL : 0 < L) (hδ : 0 < δ)
    (hle : ∀ x : Vec d, x ⬝ᵥ (S₀ *ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x))
    (hlower : ∀ x : Vec d, L * coordinateSquare x ≤ x ⬝ᵥ (S₀ *ᵥ x))
    (hprior : (e₀ ⬝ᵥ (S₀ *ᵥ e₀)) / L ≤ δ ^ 2 / 16)
    (hnormal : S *ᵥ e = S₀ *ᵥ e₀ + N) :
    ‖WithLp.toLp 2 e‖ ≤ δ / 4 + ‖WithLp.toLp 2 (S⁻¹ *ᵥ N)‖ := by
  have hnorm := (prior_euclidean_contraction S₀ S e₀ L h₀ hS hL hle hlower).trans hprior
  have hp : ‖WithLp.toLp 2 (S⁻¹ *ᵥ (S₀ *ᵥ e₀))‖ ≤ δ / 4 := by
    nlinarith [norm_nonneg (WithLp.toLp 2 (S⁻¹ *ᵥ (S₀ *ᵥ e₀)))]
  have he : e = S⁻¹ *ᵥ (S₀ *ᵥ e₀) + S⁻¹ *ᵥ N := by
    have h := congrArg (fun x => S⁻¹ *ᵥ x) hnormal
    change S⁻¹ *ᵥ (S *ᵥ e) = S⁻¹ *ᵥ (S₀ *ᵥ e₀ + N) at h
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (ne_of_gt hS.det_pos)), one_mulVec, mulVec_add] at h
    exact h
  rw [he, WithLp.toLp_add]
  exact (norm_add_le _ _).trans (add_le_add_right hp _)

theorem actual_regressor_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (q : ℕ) (b : Vec (q+1))
    (s₀ : Ω → ClosedState 0 q) (hs₀ : Measurable[F 0] s₀) (r w : ℕ → Ω → ℝ)
    (hr : ∀ j, Measurable[F 0] (r j)) (hw : ∀ j, Measurable[F (j+1)] (w j)) (n : ℕ) :
    Measurable[F n] (fun ω => firActualRegressor q
      (closedRun 0 q (Fin.append (fun i : Fin 0 => Fin.elim0 i) b)
        (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω)) := by
  have hs := closed_run_initial_adapted F 0 q
    (Fin.append (fun i : Fin 0 => Fin.elim0 i) b) s₀ hs₀ r w hr hw n
  have hp := @measurable_closed_phi Ω (F n) 0 q _ (r n) hs
    ((hr n).mono (F.mono (Nat.zero_le n)) le_rfl)
  letI : MeasurableSpace Ω := F n
  apply measurable_pi_lambda
  intro i
  exact (measurable_pi_apply (Fin.natAdd 0 i)).comp hp

noncomputable def FirNonexitStatement {q : ℕ} (b : Vec (q+1))
    (δ M Y s Ks C L₀ : ℝ) : Prop :=
  ∀ L ≥ L₀, ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState 0 q) (_ : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ),
    (∀ j, Measurable[F 0] (r j)) → (∀ j, Measurable[F (j+1)] (w j)) →
    (∀ j ω, |r j ω| ≤ Y) → (∀ ω, (s₀ ω).1.2.PosDef) →
    (∀ ω (x : Vec (q+1)), L * coordinateSquare x ≤
      x ⬝ᵥ (firActualInformation q (s₀ ω) *ᵥ x)) →
    (∀ ω (i : Fin q), |(s₀ ω).2.2 i| ≤ M) →
    (∀ ω, (firActualParameter q (s₀ ω)-b) ⬝ᵥ
      (firActualInformation q (s₀ ω) *ᵥ (firActualParameter q (s₀ ω)-b)) ≤ L*δ^2/16) →
    (∀ j, μ[w j | F j] =ᵐ[μ] fun _ => 0) →
    (∀ j, positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal (|w j ω|^s)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal Ks) →
    let truth := Fin.append (fun i : Fin 0 => Fin.elim0 i) b
    let run := fun n ω => closedRun 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
    μ[({ω | ENNReal.ofReal δ ≤ ⨆ n : ℕ, ENNReal.ofReal
      (‖WithLp.toLp 2 (firActualParameter q (run n ω)-b)‖)}).indicator (fun _ => (1 : ℝ)) | F 0] ≤ᵐ[μ]
      fun _ => C * L ^ (-(s-2)/4)

theorem fir_nonexit_probability_with_radius {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (D : FirFilterData b hB) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ D.radius ∧ ∀ M Y s Ks : ℝ, 0 ≤ M → 0 ≤ Y →
      2 < s → s < 3 → 0 ≤ Ks →
      ∃ C L₀ : ℝ, 0 ≤ C ∧ 0 < L₀ ∧ FirNonexitStatement.{u} b δ M Y s Ks C L₀ := by
  obtain ⟨δ, ρ, c, κ, Kout, hδ, hδD, hρ, hρ1, hc, hc1, hκ, hκ1, hKout, hcomparison⟩ :=
    comparison_with_radius b hB D
  refine ⟨δ, hδ, hδD, ?_⟩
  intro M Y s Ks hM hY hs hs3 hKs
  obtain ⟨Cenv, Dt, Lcomp, hCenv, hDt, hLcomp, hDtLcomp, hcomparison⟩ :=
    hcomparison M Y s Ks hM hY hs hs3 hKs
  obtain ⟨Cscore, hCscore, hscore⟩ := stopped_score_maximal.{u}
    (q+1) Kout (2*c) s Ks hKout (by linarith) hs
  let exponent : ℝ := (s-2)/4
  let Cnoise : ℝ := Ks * ((2 * Dt ^ exponent / exponent) * (q+1 : ℕ))
  let Ctotal : ℝ := Cnoise + Cscore / (δ/2)^s
  let L₀ : ℝ := max Lcomp 1
  have hexp : 0 < exponent := by dsimp [exponent]; linarith
  have hCnoise : 0 ≤ Cnoise := by dsimp [Cnoise]; positivity
  have hCtotal : 0 ≤ Ctotal := add_nonneg hCnoise (div_nonneg hCscore (Real.rpow_nonneg (by linarith) _))
  refine ⟨Ctotal, L₀, hCtotal, lt_of_lt_of_le zero_lt_one (le_max_right Lcomp 1), ?_⟩
  intro L hL Ω mΩ μ inst F s₀ hs₀ r w hr hw hrb hS₀ hAlower hhistory henergy hmean hhigh truth run
  have hLc : Lcomp ≤ L := (le_max_left Lcomp 1).trans hL
  have hL1 : 1 ≤ L := (le_max_right Lcomp 1).trans hL
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hwm (j : ℕ) : Measurable (w j) := (hw j).mono (F.le (j+1)) le_rfl
  have hwi (j : ℕ) : Integrable (fun ω => |w j ω|^s) μ :=
    positive_moment_integrable_bound (F j) (F.le j) _
      ((continuous_abs.measurable.comp (hwm j)).pow_const s)
      (fun ω => Real.rpow_nonneg (abs_nonneg _) _) Ks (hhigh j)
  have hmom (j : ℕ) : μ[fun ω => |w j ω|^s | F j] ≤ᵐ[μ] fun _ => Ks :=
    positive_moment_real_bound (F j) (F.le j) _ _
      ((continuous_abs.measurable.comp (hwm j)).pow_const s)
      (fun ω => Real.rpow_nonneg (abs_nonneg _) _) (hwi j) (fun _ => hKs) (hhigh j)
  let A₀ : Ω → Mat (q+1) := fun ω => firActualInformation q (s₀ ω)
  let φ : ℕ → Ω → Vec (q+1) := fun n ω => firActualRegressor q (run n ω) (r n ω)
  let H : ℕ → Ω → Mat (q+1) := fun n ω => firProfile ρ
    (firKnownRegressor (Polynomial.ofFn (q+1) b) (fun j => r j ω) (q+1)) n
  let lev : ℕ → Ω → ℝ := fun n ω => Matrix.trace
    ((informationPrefix (A₀ ω) (fun j => H j ω) n)⁻¹ * H n ω)
  let ζ : ℕ → Ω → ℝ := fun n ω => knownError κ Cenv (1-noiseExponent s) (fun j => lev j ω) n
  let Hstar : ℕ → Ω → Mat (q+1) := fun n ω => knownMajorant (fun j => H j ω) (fun j => ζ j ω) n
  let Tw : Ω → WithTop ℕ := fun ω => noiseTime (fun j => lev j ω) (fun j => w j ω) (noiseExponent s)
  let Tθ : Ω → WithTop ℕ := fun ω => parameterTime b δ (fun j => run j ω)
  let S : Ω → WithTop ℕ := fun ω => min (Tθ ω) (Tw ω)
  let W : ℕ → Ω → ℝ := fun j ω => w (j-1) ω
  let e : ℕ → Ω → Vec (q+1) := fun n ω => firActualParameter q (run n ω)-b
  let e₀ : Ω → Vec (q+1) := fun ω => firActualParameter q (s₀ ω)-b
  have hdata := hcomparison L hLc Ω μ F s₀ hs₀ r w hr hw hrb hS₀ hAlower hhistory henergy hwi hmom
  change (∀ n, Measurable[F 0] (Hstar n)) ∧ (∀ n ω, (Hstar n ω).PosSemidef) ∧
    (∀ n : ℕ, MeasurableSet[F n] {ω | Tw ω ≤ (n : WithTop ℕ)}) ∧
    (∀ n : ℕ, MeasurableSet[F n] {ω | Tθ ω ≤ (n : WithTop ℕ)}) ∧
    (μ[({ω | Tw ω < ⊤}).indicator (fun _ => (1 : ℝ)) | F 0] ≤ᵐ[μ]
      fun _ => Cnoise * L ^ (-(s-2)/4)) ∧
    (∀ n : ℕ, ∀ ω, (n : WithTop ℕ) < S ω → ∀ x : Vec (q+1),
      x ⬝ᵥ (Matrix.vecMulVec (φ n ω) (φ n ω) *ᵥ x) ≤ Kout*(x ⬝ᵥ (Hstar n ω *ᵥ x))) ∧
    (∀ n : ℕ, ∀ ω, (n : WithTop ℕ) ≤ S ω → ∀ x : Vec (q+1),
      2*c*(x ⬝ᵥ (informationPrefix (A₀ ω) (fun j => Hstar j ω) n *ᵥ x)) ≤
        x ⬝ᵥ (firActualInformation q (run n ω) *ᵥ x)) at hdata
  rcases hdata with ⟨hHstar, hHstarPos, hTw, hTθ, hTwprob, hdom, hlower⟩
  have hexpEq : (-(s-2)/4 : ℝ) = -exponent := by dsimp [exponent]; ring
  rw [hexpEq] at hTwprob
  have hA₀ : Measurable[F 0] A₀ := @fir_actual_information_measurable Ω (F 0) q s₀ hs₀
  have hApos (ω : Ω) : (A₀ ω).PosDef := fir_actual_information_positive q (s₀ ω) (hS₀ ω)
  have hφ (n : ℕ) : Measurable[F n] (φ n) := actual_regressor_adapted F q b s₀ hs₀ r w hr hw n
  have hStop (n : ℕ) : MeasurableSet[F n] {ω | S ω ≤ (n : WithTop ℕ)} := by
    have heq : {ω | S ω ≤ (n : WithTop ℕ)} = {ω | Tθ ω ≤ (n : WithTop ℕ)} ∪ {ω | Tw ω ≤ (n : WithTop ℕ)} := by
      ext ω
      simp only [S, Set.mem_setOf_eq, min_le_iff, Set.mem_union]
    rw [heq]
    exact (hTθ n).union (hTw n)
  let B : ℝ := (2*D.normC*q)*M +
    (2*D.inverseC*companionNorm b hB (Pi.single 0 1)/(1-D.contraction))*Y
  have hB0 : 0 ≤ B := by
    have hnorm : 0 ≤ D.normC := by linarith [D.normC_gt_one]
    have hcompanion : 0 ≤ companionNorm b hB (Pi.single 0 1 : Vec (q+1)) := apply_nonneg _ _
    have hinverse : 0 ≤ D.inverseC := D.inverseC_nonneg
    have hden : 0 < 1-D.contraction := sub_pos.mpr D.contraction_lt_one
    dsimp [B]
    positivity
  have hφB (n : ℕ) (ω : Ω) (hn : (n : WithTop ℕ) < S ω) : ‖WithLp.toLp 2 (φ n ω)‖ ≤ B := by
    have hθ (j : ℕ) (hj : j ≤ n) : ‖WithLp.toLp 2 (firActualParameter q (run j ω)-b)‖ ≤ D.radius := by
      have hjt : (j : WithTop ℕ) < Tθ ω :=
        (WithTop.coe_le_coe.mpr hj).trans_lt (hn.trans_le (min_le_left _ _))
      change (j : WithTop ℕ) < firstFailure
        (fun j => δ ≤ ‖WithLp.toLp 2 (firActualParameter q (run j ω)-b)‖) at hjt
      exact (lt_of_not_ge (first_failure_before
        (fun j => δ ≤ ‖WithLp.toLp 2 (firActualParameter q (run j ω)-b)‖) j hjt)).le.trans hδD
    have hi := D.input truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) M Y hM hY
      (fun j => hrb j ω) (hhistory ω) n hθ
    have hp : D.contraction^n ≤ 1 := pow_le_one₀ D.contraction_pos.le D.contraction_lt_one.le
    have hcM : 0 ≤ (2*D.normC*q)*M := by
      have hnorm : 0 ≤ D.normC := by linarith [D.normC_gt_one]
      positivity
    dsimp [φ, B]
    dsimp [run] at hi
    nlinarith [abs_nonneg (closedInput 0 q
      (closedRun 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω)),
      mul_le_mul_of_nonneg_right hp hcM]
  have hW (n : ℕ) : Measurable[F (n+1)] (W (n+1)) := by simpa only [W, Nat.add_sub_cancel] using hw n
  have hWmean (n : ℕ) : μ[W (n+1) | F n] =ᵐ[μ] fun _ => 0 := by
    simpa only [W, Nat.add_sub_cancel] using hmean n
  have hWhigh (n : ℕ) : positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|W (n+1) ω|^s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal Ks := by
    simpa only [W, Nat.add_sub_cancel] using hhigh n
  have hIrun (n : ℕ) (ω : Ω) : firActualInformation q (run n ω) =
      informationPrefix (A₀ ω) (fun j => Matrix.vecMulVec (φ j ω) (φ j ω)) n := by
    exact fir_actual_information_run q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  have hlow (n : ℕ) (ω : Ω) (hn : (n : WithTop ℕ) ≤ S ω) (x : Vec (q+1)) := hlower n ω hn x
  simp only [hIrun] at hlow
  have hAL (ω : Ω) : quadraticLower L (A₀ ω) := by
    intro x
    simpa only [quadraticLower, coordinateSquare, dotProduct, pow_two] using hAlower ω x
  have hmax := hscore μ F S φ Hstar A₀ W B hA₀ hApos hHstar hHstarPos hφ hStop hB0 hφB
    hW hWmean hWhigh hdom hlow L hLp hAL
  let U : ℕ → Ω → Vec (q+1) := fun n ω =>
    (informationPrefix (A₀ ω) (fun j => completedIncrement S φ Hstar Kout j ω) n)⁻¹ *ᵥ
      predictableSum (retained S φ) W n ω
  have hU (n : ℕ) : Measurable (U n) := completed_inverse_score_measurable (μ := μ) F S φ Hstar Kout A₀ W hA₀ hHstar hφ hStop hW n
  have hscoreprob := conditional_process_maximal_markov (F 0) μ (F.le 0) U hU
    s (δ/2) (Cscore * L ^ (-s/2)) (by linarith) (by linarith)
    (mul_nonneg hCscore (Real.rpow_nonneg hLp.le _)) hmax
  let E : Set Ω := {ω | ENNReal.ofReal δ ≤ ⨆ n : ℕ, ENNReal.ofReal (‖WithLp.toLp 2 (e n ω)‖)}
  let Ew : Set Ω := {ω | Tw ω < ⊤}
  let En : Set Ω := {ω | ∃ n, δ/2 ≤ ‖WithLp.toLp 2 (U n ω)‖}
  have hem (n : ℕ) : Measurable (e n) := by
    letI : MeasurableSpace Ω := mΩ
    apply Measurable.sub _ measurable_const
    apply measurable_pi_lambda
    intro i
    exact (measurable_pi_apply (Fin.natAdd 0 i)).comp
      ((closed_run_initial_adapted F 0 q truth s₀ hs₀ r w hr hw n).mono (F.le n) le_rfl).fst.fst
  have hE : MeasurableSet E := measurableSet_le measurable_const
    (Measurable.iSup fun n => (euclidean_norm_measurable _ (hem n)).ennreal_ofReal)
  have hEw : MeasurableSet Ew := stopping_finite_measurable F Tw hTw
  have hEn : MeasurableSet En := by
    simp only [En, Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_le measurable_const
      (euclidean_norm_measurable _ (hU n))
  have hprior (ω : Ω) : (e₀ ω ⬝ᵥ (A₀ ω *ᵥ e₀ ω)) / L ≤ δ^2/16 := by
    apply (div_le_iff₀ hLp).2
    nlinarith [henergy ω]
  have hnormal (n : ℕ) (ω : Ω) :
      informationPrefix (A₀ ω) (fun j => Matrix.vecMulVec (φ j ω) (φ j ω)) n *ᵥ e n ω =
        A₀ ω *ᵥ e₀ ω + predictableSum φ W n ω := by
    have h := fir_actual_normal_equation q b (s₀ ω) (hS₀ ω) (fun j => r j ω) (fun j => w j ω) n
    change firActualInformation q (run n ω) *ᵥ e n ω = A₀ ω *ᵥ e₀ ω + _ at h
    rw [hIrun] at h
    simpa only [predictableSum, W, Nat.add_sub_cancel] using h
  have hsub : E ⊆ Ew ∪ En := by
    intro ω hω
    by_cases hwf : Tw ω < ⊤
    · exact Or.inl hwf
    · apply Or.inr
      by_cases hθf : Tθ ω < ⊤
      · exact (first_exit_requires_completed_score A₀ φ W e₀ e Hstar Kout L δ hLp hδ hApos hAL hprior hnormal Tw ω hθf).resolve_left hwf
      · have hwtop : Tw ω = ⊤ := top_le_iff.mp (le_of_not_gt hwf)
        have hθtop : Tθ ω = ⊤ := top_le_iff.mp (le_of_not_gt hθf)
        by_contra hn
        have hsmall (n : ℕ) : ‖WithLp.toLp 2 (U n ω)‖ < δ/2 :=
          lt_of_not_ge (fun h => hn ⟨n, h⟩)
        have heach (n : ℕ) : ‖WithLp.toLp 2 (e n ω)‖ ≤ 3*δ/4 := by
          have hns : (n : WithTop ℕ) ≤ S ω := by simp only [S, hθtop, hwtop, min_self, le_top]
          have hnormalbound := normal_equation_norm_bound (A₀ ω)
            (informationPrefix (A₀ ω) (fun j => Matrix.vecMulVec (φ j ω) (φ j ω)) n)
            (e₀ ω) (e n ω) (predictableSum φ W n ω) L δ (hApos ω)
            (information_prefix_positive _ (hApos ω) _ (fun j => outer_positive _) n) hLp hδ
            (fun x => by
              rw [information_prefix_quadratic]
              exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => by
                simpa only [star_trivial] using (outer_positive (φ j ω)).2 x))
            (hAlower ω) (hprior ω) (hnormal n ω)
          have hUsmall := hsmall n
          dsimp [U] at hUsmall
          rw [completed_information_before S φ Hstar Kout A₀ n ω hns,
            retained_score_before S φ W n ω hns] at hUsmall
          linarith
        have hsuple : (⨆ n : ℕ, ENNReal.ofReal (‖WithLp.toLp 2 (e n ω)‖)) ≤ ENNReal.ofReal (3*δ/4) :=
          iSup_le fun n => ENNReal.ofReal_le_ofReal (heach n)
        have hfalse := hω.trans hsuple
        have hreal : δ ≤ 3*δ/4 := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 hfalse
        linarith
  have hsplit := conditional_event_split (F 0) μ E Ew En hE hEw hEn hsub
  filter_upwards [hsplit, hTwprob, hscoreprob] with ω hsplit hTwprob hscoreprob
  apply (hsplit.trans (add_le_add hTwprob hscoreprob)).trans
  have hpow : L ^ (-s/2) ≤ L ^ (-exponent) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [exponent]; linarith)
  have hterm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCscore)
    (Real.rpow_nonneg (show 0 ≤ δ/2 by linarith) s)
  rw [hexpEq]
  calc
    _ ≤ Cnoise * L ^ (-exponent) + (Cscore * L ^ (-exponent)) / (δ/2)^s :=
      add_le_add_left hterm _
    _ = _ := by dsimp [Ctotal]; ring

theorem fir_nonexit_probability {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M Y s Ks : ℝ, 0 ≤ M → 0 ≤ Y →
      2 < s → s < 3 → 0 ≤ Ks →
      ∃ C L₀ : ℝ, 0 ≤ C ∧ 0 < L₀ ∧ FirNonexitStatement.{u} b δ M Y s Ks C L₀ := by
  obtain ⟨D⟩ := fir_filters b hB
  obtain ⟨δ, hδ, _, h⟩ := fir_nonexit_probability_with_radius.{u} b hB D
  exact ⟨δ, hδ, h⟩

end Paper002.Moment.FirStoppedScore
