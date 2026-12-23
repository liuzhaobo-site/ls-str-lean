import TAC.Complete11
import TAC.Examples
import TAC.Rank

namespace TAC
open Paper002 Paper002.Moment Paper002.Moment.BurstWindow MeasureTheory Filter Asymptotics Matrix
open scoped ProbabilityTheory ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

-- Remark 1, main.tex 145–157. No residual-rate hypothesis.
theorem remark_one
    {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q : ℕ) (truth : Vec (p+(q+1)))
    (hPlantMin : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s_init : Paper002.ClosedState p q) (hI : s_init.1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hmean : ∀j,μ[w j|Paper002.fullReferenceFiltration r w hr hw j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (|w j ω|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (hdefined : ∀ᵐω∂μ,∀j,Paper002.closedGain p q
      (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) j)≠0) :
    ∀ᵐ ω ∂μ, (fun n => (∑ j ∈ Finset.range n,
      ((closedRun p q truth s_init (fun j => r j ω) (fun j => w j ω) (j+1)).2.1 0-r j ω)^2)/(n:ℝ)
        - (∑ j ∈ Finset.range n, w j ω^2)/(n:ℝ)) =o[atTop] (fun n => logSq n / n) := by
  let F := fullReferenceFiltration r w hr hw
  let e := fun j ω => closedResidual p q truth s_init (fun j => r j ω) (fun j => w j ω) j
  have h := tracking_remainder μ F e w σ hσ
    (closed_residual_adapted p q truth s_init r w hr hw)
    (full_reference_innovation_measurable r w hr hw) hmean hvar
  filter_upwards [h, performance11 μ p q truth hPlantMin s_init hI r w hr hw σ ν hσ hν
    hmean hvar hhigh href hdefined] with ω ht hp
  have hout (j : ℕ) :
      (closedRun p q truth s_init (fun j => r j ω) (fun j => w j ω) (j+1)).2.1 0-r j ω =
        e j ω+w j ω := by
    rw [closed_output_equation]
    dsimp only [e,closedResidual]
    ring
  simp_rw [hout]
  exact ht hp.1

-- Example 1, main.tex 159–160. Lean q is the number of past input slots.
theorem example_fir (q : ℕ) (truth : Vec (0+(q+1))) (s : ClosedState 0 q)
    (hu : ∀ j < q, s.2.2 j = 0) (hg : closedGain 0 q s ≠ 0)
    (w : ℕ → ℝ) (n : ℕ) :
    let S := closedRun 0 q truth s (fun _ => 0) w
    closedGain 0 q (S n) ≠ 0 ∧ (S n).1.1 = s.1.1 ∧
    (closedGain 0 q s ≠ truth (Fin.natAdd 0 0) → closedGain 0 q (S n) ≠ truth (Fin.natAdd 0 0)) ∧
    closedTrajectory 0 q truth s (fun _ => 0) w n = 0 ∧
    (∑ i ∈ Finset.range n, closedResidual 0 q truth s (fun _ => 0) w i ^ 2) = 0 := by
  intro S
  obtain ⟨hs, _, hx, hr⟩ := fir_zero q truth s hu w n
  have h : closedGain 0 q (S n) = closedGain 0 q s := by unfold closedGain S; rw [hs]
  rw [h]
  exact ⟨hg,congrArg Prod.fst hs,id,hx,hr⟩

-- Example 1, main.tex 162. Coefficients in the order of lines 73–79.
noncomputable def exampleTruth : Vec (2+(1+1)) := ![-1,-1/2,1,1/2]

open Polynomial in
theorem example_polynomials :
    let A := 1 - impulseOutputPolynomial 2 1 exampleTruth
    let B := impulseInputPolynomial 2 1 exampleTruth
    A = 1 + X + C (1/2) * X^2 ∧ B = 1 + C (1/2) * X ∧
      A - X*B = 1 ∧ IsCoprime A B ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → (B.map Complex.ofRealHom).eval z ≠ 0 := by
  intro A B
  have ha : A = 1 + X + C (1/2) * X^2 := by
    change 1 - (∑ i : Fin 2, C (exampleTruth (Fin.castAdd 2 i))*X^(i.val+1)) = _
    rw [Fin.sum_univ_two]
    change 1 - (C (-1) * X^(0+1) + C (-1/2) * X^(1+1)) = _
    rw [neg_div,map_neg,map_neg,map_one]
    ring
  have hb : B = 1 + C (1/2) * X := by
    unfold B impulseInputPolynomial
    rw [Fin.sum_univ_two]
    change C 1 * X^0 + C (1/2) * X^1 = _
    simp
  have h : A - X*B = 1 := by rw [ha,hb]; ring
  refine ⟨ha,hb,h,⟨1,-X,by simpa [sub_eq_add_neg] using h⟩,?_⟩
  intro z hz he
  rw [hb] at he
  simp at he
  have he' : z = -2 := by linear_combination 2 * he
  rw [he'] at hz
  norm_num at hz

-- Example 1, main.tex 162. The initial observations y₋₁ and u₋₁ are zero.
noncomputable def examplePhi (y u : ℕ → ℝ) (n : ℕ) : Vec 4 :=
  ![y n,if n = 0 then 0 else y (n-1),u n,if n = 0 then 0 else u (n-1)]

-- Ideal control uses the true coefficients, not the estimates in RLS.
def exampleEquations (w y u : ℕ → ℝ) : Prop :=
  y 0 = 0 ∧ ∀ n, examplePhi y u n ⬝ᵥ exampleTruth = 0 ∧
    y (n+1) = examplePhi y u n ⬝ᵥ exampleTruth + w n

-- Lines 80 and 162. In Lean w n represents the innovation at time n+1.
theorem example_ideal (w y u : ℕ → ℝ) :
    exampleEquations w y u ↔ y = pushHistory 0 w ∧ u = pushHistory 0 w := by
  have hd (y u : ℕ → ℝ) (n : ℕ) :
      examplePhi y u n ⬝ᵥ exampleTruth =
        - y n - (if n = 0 then 0 else y (n-1))/2 +
        u n + (if n = 0 then 0 else u (n-1))/2 := by
    by_cases hn : n = 0 <;> simp [examplePhi,exampleTruth,dotProduct,Fin.sum_univ_succ,hn] <;> ring
  constructor
  · rintro ⟨hy,h⟩
    have he : y = pushHistory 0 w := by
      funext n
      cases n with
      | zero => exact hy
      | succ n => rw [(h n).2,(h n).1,zero_add]; rfl
    have hu : u = y := by
      apply arx_ideal
      · have hc := (h 0).1
        rw [hd] at hc
        simp at hc
        linarith
      · intro n
        have hc := (h (n+1)).1
        rw [hd] at hc
        simp at hc
        linarith
    exact ⟨he,hu.trans he⟩
  · rintro ⟨rfl',hu⟩
    rw [rfl',hu]
    refine ⟨rfl,fun n => ?_⟩
    rw [hd]
    change _ ∧ w n = _
    constructor <;> ring

-- Example 1, main.tex 162. Construct the ideal solution and compute covariance
-- at every time n+2. Uniqueness among all ideal solutions follows from example_ideal.
theorem example_arx {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (w : ℕ → Ω → ℝ)
    (σ : ℝ) (hσ : 0 < σ^2) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hvar : ∀ n,positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (w n ω^2)) =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2))
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ]fun _ => 0) :
    let Y := fun ω => pushHistory 0 (fun j => w j ω)
    let U := fun ω => pushHistory 0 (fun j => w j ω)
    (∀ ω, exampleEquations (fun j => w j ω) (Y ω) (U ω)) ∧
    ∀ n : ℕ, let X := fun ω => examplePhi (Y ω) (U ω) (n+2)
             (∀ ω, X ω = ![w (n+1) ω,w n ω,w (n+1) ω,w n ω]) ∧
             (∀ i, (∫ ω, X ω i ∂μ) = 0) ∧
             (Matrix.of fun i j => ∫ ω, X ω i * X ω j ∂μ).rank = 2 := by
  intro Y U
  refine ⟨fun ω => (example_ideal _ _ _).mpr ⟨rfl,rfl⟩,?_⟩
  have hv : ∀ n, μ[(fun ω => w n ω^2) | F n] =ᵐ[μ] fun _ => σ^2 := by
    intro n
    have hwg : Measurable (w n) := (hw n).mono (F.le (n+1)) le_rfl
    have hi := GenuineNoise.genuine_variance_integrable μ F (w n) hwg n σ (hvar n)
    exact positive_constant_to_condExp (F n) μ (F.le n) _
      (hwg.pow_const 2) hi.2 (ae_of_all μ fun _ => sq_nonneg _) (σ^2) (sq_nonneg _) (hvar n)
  intro n X
  have he : X = fun ω => ![w (n+1) ω,w n ω,w (n+1) ω,w n ω] := by
    funext ω
    simp [X,examplePhi,Y,U,pushHistory]
  rw [he]
  exact ⟨fun _ => rfl,arx_covariance μ F w (σ^2) hσ hw hv hmean n⟩

end TAC
