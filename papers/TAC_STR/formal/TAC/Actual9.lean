import TAC.Transfer9
import TAC.GramJoin9
namespace TAC
open Paper002 Paper002.Moment Paper002.Moment.BurstWindow MeasureTheory Filter Matrix Real
open scoped ProbabilityTheory ENNReal MatrixOrder
set_option maxHeartbeats 3200000
universe u
noncomputable section
variable (p q : ℕ) (θ : Vec (p+(q+1)))

-- main.tex 288–306. Ideal feedback keeps the entire restart history.
def ideal9 (s : ClosedState p q) (r : ℕ → ℝ) :=
  closedTrajectory p q θ ((θ,s.1.2),s.2) r 0

def clock9 (L : ℝ) (t : ℕ) : ℝ := ⌊L+log (1+(t:ℝ))⌋₊

def comparison9 (s : ClosedState p q) (r : ℕ → ℝ) (L : ℝ) (t : ℕ) :=
  information s.1.2 (ideal9 p q θ s r) t +
    (t:ℝ) • (noiseRow p q θ * (noiseRow p q θ)ᵀ) + clock9 L t • (1 : Mat (p+(q+1)))

theorem comparison_energy (s : ClosedState p q) (r : ℕ → ℝ) (L : ℝ) (t : ℕ) (x : Vec (p+(q+1))) :
    energy (comparison9 p q θ s r L t) x = energy s.1.2 x +
      (∑ j ∈ Finset.range t, (ideal9 p q θ s r j ⬝ᵥ x)^2) +
      t*‖Arx.nv p q θ x‖^2 + clock9 L t*coordinateSquare x := by
  let A := noiseRow p q θ
  have ha : x ⬝ᵥ ((A*Aᵀ) *ᵥ x) = ‖Arx.nv p q θ x‖^2 := by
    rw [← Arx.row_norm,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]
    simp only [A,dotProduct,sq,coordinateSquare]
  have hx : x ⬝ᵥ x = coordinateSquare x := by simp only [dotProduct,sq,coordinateSquare]
  unfold energy comparison9
  rw [add_mulVec,add_mulVec,dotProduct_add,dotProduct_add,information_quadratic,
    smul_mulVec,smul_mulVec,one_mulVec,dotProduct_smul,dotProduct_smul,ha,hx]
  rfl

theorem comparison_pos (s : ClosedState p q) (hi : s.1.2.PosDef) (r : ℕ → ℝ) (L : ℝ) (t : ℕ) :
    (comparison9 p q θ s r L t).PosDef := by
  have ha : (noiseRow p q θ * (noiseRow p q θ)ᵀ).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose (noiseRow p q θ)
  exact ((information_positive_all _ _ hi t).add_posSemidef (ha.smul (Nat.cast_nonneg t : (0:ℝ) ≤ t))).add_posSemidef
    (Matrix.PosSemidef.one.smul (show 0 ≤ clock9 L t by unfold clock9; positivity))

theorem known_rows {Ω : Type*} [MeasurableSpace Ω] (s : Ω → ClosedState p q)
    (r : ℕ → Ω → ℝ) (hs : Measurable s) (hr : ∀ j, Measurable (r j)) (L : ℝ) :
    (∀ j, Measurable (fun ω => ideal9 p q θ (s ω) (fun i => r i ω) j)) ∧
    (∀ j, Measurable (fun ω => comparison9 p q θ (s ω) (fun i => r i ω) L j)) := by
  let z := fun ω => ideal9 p q θ (s ω) (fun i => r i ω)
  have hz (j) : Measurable (fun ω => z ω j) := by
    apply measurable_closed_phi _ _ _ _ _ (hr j)
    induction j with
    | zero => exact (measurable_const.prodMk hs.fst.snd).prodMk hs.snd
    | succ j ih => exact measurable_closed_step _ _ _ _ _ _ ih (hr j) measurable_const
  refine ⟨hz,fun j => ?_⟩
  have hi : Measurable (fun ω => information (s ω).1.2 (z ω) j) := by
    induction j with
    | zero => simpa [information] using hs.fst.snd
    | succ j ih =>
      simp only [information_successor]
      exact measurable_information_next _ _ _ ih (hz j)
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro l
  exact ((((measurable_pi_apply l).comp ((measurable_pi_apply i).comp hi))).add measurable_const).add measurable_const

-- main.tex 387–416. Simultaneous localized bounds with the actual comparison matrix.
def optimal9 (v : Mat (p+(q+1)) → Vec (p+(q+1))) : Prop :=
  let N := fun x => symbolMap p q θ x - impulseInputPolynomial p q x
  ∀ A, A.PosDef →
    N (v A) = Polynomial.X * impulseInputPolynomial p q θ ∧
    (∀ u, N u = 0 → (A *ᵥ v A) ⬝ᵥ u = 0) ∧
    ∀ u, N u = Polynomial.X * impulseInputPolynomial p q θ → energy A (v A) ≤ energy A u

def test9 (s : ClosedState p q) (r w : ℕ → ℝ) (L : ℝ)
    (v : Mat (p+(q+1)) → Vec (p+(q+1))) :=
  Blocks.score (ideal9 p q θ s r) (fun t => v (comparison9 p q θ s r L t))
    (s.1.2 *ᵥ (s.1.1 - θ)) w

theorem joint_test (hp : 0 < p) {Ω : Type u} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r w : ℕ → Ω → ℝ)
    (hr : ∀ i, Measurable (r i)) (hw : ∀ i, Measurable (w i))
    (s : ClosedState p q) (ν σ : ℝ) (k : ℕ) (hs : 2 < ν) (hσ : 0 < σ^2) :
    let F := fullReferenceFiltration r w hr hw
    let b := (1/4)/log 2
    (∀ i, μ[w i | F i] =ᵐ[μ] fun _ => 0) →
    (∀ i, positiveConditionalMoment (F i) μ (fun ω => ENNReal.ofReal (w i ω^2))
        =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) →
    ∃ c R : ℝ, 0<c ∧ 0≤R ∧ ∀ δ : ℝ, 0<δ → δ≤1 → ∃ J H : ℝ, 1≤J ∧ 1≤H ∧
    ∀ (n N : ℕ) (L : ℝ), 4 ≤ N → J ≤ L → (N:ℝ) ≤ 2*exp L → H+1/2+b*log (1+2) ≤ b*L →
    ∃ B : Set Ω, MeasurableSet B ∧
      (∀ᵐ ω ∂μ, 17/24 ≤ μ[B.indicator (fun _ => (1:ℝ)) | F n] ω) ∧
      ∀ ω ∈ B, ω ∈ levels μ r w hr hw ν k →
        let st := closedRun p q θ s (fun i => r i ω) (fun i => w i ω) n
        let y := fun i => r (n+i) ω
        let x := fun i => w (n+i) ω
        window_test p q θ st y x c R δ ∧
        (∀ t, |∑ j ∈ Finset.range t, (x j^2-σ^2)| ≤ δ^2*(L+t)) ∧
        ∃ v, optimal9 p q θ v ∧ Blocks.mass σ L N (test9 p q θ st y x L v) := by
  intro F b hm hv
  obtain ⟨c,R,hc,hR,hw0⟩ := joint_window.{u} p q θ hp ν σ k hs hσ
  refine ⟨c,R,hc,hR,?_⟩
  intro δ hd hd1
  obtain ⟨J,hJ,hwin⟩ := hw0 δ hd hd1
  obtain ⟨H,hH,hM⟩ := Blocks.localized_mass μ F w (full_reference_innovation_measurable r w hr hw)
    σ ν hs hσ hm hv k
  obtain ⟨v,hvm,hopt⟩ := Blocks.physical_minimum p q hp θ
  refine ⟨J,H,hJ,hH,?_⟩
  intro n N L hn hl hN hL
  let st := fun ω => closedRun p q θ s (fun i => r i ω) (fun i => w i ω) n
  have hst : Measurable[F n] st := closed_run_adapted p q θ s r w hr hw n
  have hz := @known_rows p q θ Ω (F n) st (fun i => r (n+i)) hst
    (fun i => full_reference_measurable r w hr hw _ n) L
  have ha : Measurable[F n] (fun ω => (st ω).1.2 *ᵥ ((st ω).1.1 - θ)) := by
    letI : MeasurableSpace Ω := F n
    exact measurable_matrix_mulVec _ _ _ hst.fst.snd (hst.fst.fst.sub measurable_const)
  obtain ⟨A,ha',pa,ea⟩ := hM n N L _ _ _ hn (by linarith) hN hL hz.1
    (fun j => hvm.comp (hz.2 j)) ha
  obtain ⟨C,hc',pc,ec⟩ := hwin μ r w hr hw s n hm hv
  refine ⟨A ∩ C,ha'.inter hc',?_,?_⟩
  · have h := GramCov.PredictableClock.conditional_intersection_lower (F n) μ (F.le _) A C ha' hc'
      (1/8) (1/6) (by norm_num; exact pa) (by norm_num; exact pc)
    norm_num at h
    exact h
  intro ω hω hg
  obtain ⟨h1,h2⟩ := ec ω hω.2 hg
  exact ⟨h1,h2 L hl,v,hopt,ea ω hω.1 (fun j => (hg j).2)⟩
end
end TAC
