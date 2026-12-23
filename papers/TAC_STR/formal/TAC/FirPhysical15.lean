import TAC.AppendixB15
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open Paper002.Moment.FirStoppedScore
open scoped ENNReal ProbabilityTheory Topology MatrixOrder
namespace TAC.Fir12
universe u
set_option maxHeartbeats 2600000
open TAC.Fir9 TAC.FirNew GramCov.GrowthState
open GuoBursts
-- main.tex 584–619, 710–715. Construct the comparison process and first exit.
theorem physical_maxnormal (q : ℕ) (θ : Vec (0+(q+1)))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z
      (Polynomial.ofFn (q+1) (trueInputCoefficients 0 q θ)) ≠ 0)
    (ν : ℝ) (hs : 2 < ν) :
    ∀ Ks : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ρ : ℝ, 0 < δ → 0 < ρ → ρ < 1 →
    √δ ≤ 1 → 12*√δ ≤ 1-ρ → ∀ Y : ℝ, ∀ᶠ c : ℝ in 𝓝[>] 0,
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (s : Ω → ClosedState 0 q)
    (r w : ℕ → Ω → ℝ) (L : ℝ),
    let A := fun ω => (s ω).1.2
    let v := fun n ω => closedTrajectory 0 q θ (s ω) (fun j => r j ω) (fun j => w j ω) n
    0 < L →
    Measurable[F 0] s → (∀ ω, (A ω).PosDef) → (∀ ω, quadraticLower L (A ω)) →
    (∀ ω, 1+physicalHistorySquare 0 q (s ω) ≤ c*L) →
    (∀ n, Measurable[F 0] (r n)) → (∀ n ω, |r n ω| ≤ Y) →
    (∀ n, Measurable[F (n+1)] (w n)) →
    (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
    (∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w n ω| ^ ν)) ≤ᵐ[μ] fun _ => ENNReal.ofReal Ks) →
    let z := fun n ω => ideal9 0 q θ (s ω) (fun j => r j ω) n
    ∃ (H : ℕ → Ω → Mat (0+(q+1))) (lam : ℕ → Ω → ℝ) (S : Ω → WithTop ℕ),
      let D := fun i ω => vecMulVec (z i ω) (z i ω) + (3*√δ) • H i ω
      let B := fun n ω => informationPrefix (A ω) (fun i => D i ω) n
      (∀ ω, H 0 ω = (c*L) • (1 : Mat (0+(q+1))) + vecMulVec (z 0 ω) (z 0 ω)) ∧
      (∀ i ω, 0 ≤ lam i ω ∧ lam i ω^(1+ν/2) = trace ((B (i+1) ω)⁻¹ * H i ω)) ∧
      (∀ i ω, H (i+1) ω = ρ • H i ω + vecMulVec (z (i+1) ω) (z (i+1) ω) +
        (L*lam i ω^ν) • (1 : Mat (0+(q+1)))) ∧
      (∀ i, Measurable[F 0] (H i)) ∧
      (∀ n : ℕ, MeasurableSet[F n] {ω | S ω ≤ (n : WithTop ℕ)}) ∧
      (∀ (n : ℕ) ω, (n : WithTop ℕ) ≤ S ω ↔
        ∀ i < n, ∀ x, (x ⬝ᵥ (v i ω-z i ω))^2 ≤ δ*energy (H i ω) x) ∧
      ∀ j : ℕ,
        let U := fun n ω => (informationPrefix (A ω) (fun i => vecMulVec (v i ω) (v i ω)) n)⁻¹ *ᵥ
          predictableSum (retained S v) (fun i => w (i-1)) n ω
        positiveConditionalMoment (F 0) μ
          (fun ω => ⨆ n : ℕ, if j ≤ n ∧ (n : WithTop ℕ) ≤ S ω then
            ENNReal.ofReal (‖WithLp.toLp 2 (CFC.sqrt (B j ω) *ᵥ U n ω)‖ ^ ν) else 0) ≤ᵐ[μ]
          fun _ => ENNReal.ofReal C := by
  intro Ks
  obtain ⟨C0,hC0,hB1⟩ := appendixB_uniform.{u} (0+(q+1)) ν Ks hs
  refine ⟨C0,hC0,?_⟩
  intro δ ρ hd hr hr1 hd1 hsmall Y
  have hp : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) (trueInputCoefficients 0 q θ)).map
      Complex.ofRealHom).eval z ≠ 0 := by
    intro z hz
    simpa only [Polynomial.eval_map,Polynomial.aeval_def] using hB z hz
  obtain ⟨K,hK,hk'⟩ := TAC.Fir.physical_lemma_seven 0 q θ hp Y ρ hr.le hr1
  filter_upwards [self_mem_nhdsWithin,hk' δ ν hd hs] with c hcp hrec
  change 0 < c at hcp
  intro Ω m μ inst F s r w L A v hl hm hi hlow hhist hrm hry hwm hmean hnoise z
  let t := s
  have htm := hm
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
    (hhist ω)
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

  have physicalB1 := hB1 δ ρ hd hd1 hsmall
    μ F S v' z J D A (fun j => w (j-1)) hm.fst.snd hi hdm hJ hv hS hwm hmean hnoise
    (fun _ _ => rfl)
    (fun n ω => row_bound (H ω) (fun i => z i ω) (a ω) ρ c L ν hr.le hcp.le hl.le
      (hrow ω).2.1 (fun j => ((hrow ω).2.2.2.1 j).1) (hrow ω).2.2.2.2.1 (fun i => hJ i ω) n)
    (fun n ω hlt => by
      have hle : ((n+1 : ℕ) : WithTop ℕ) ≤ S ω := by
        cases he : S ω with
        | top => exact le_top
        | coe k => rw [he] at hlt; exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp hlt)
      exact (hP _ _).mp hle n (by omega)) hsum
  exact ⟨J,lam,S,fun ω => (hrow ω).2.1,fun i ω => ⟨((hrow ω).2.2.2.1 i).1,htrace i ω⟩,
    fun i ω => (hrow ω).2.2.2.2.1 i,fun n => (hknown n).2.1,hS,hP,physicalB1⟩
end TAC.Fir12
