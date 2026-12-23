import TAC.Two11
import TAC.IdealHalf11
namespace TAC
open MeasureTheory Paper002 Paper002.Moment Paper002.Moment.BurstWindow Filter Matrix Finset GramCov.NoiseSquare
open scoped MatrixOrder ENNReal ProbabilityTheory
set_option maxHeartbeats 4000000
variable (p q : ℕ) (θ : Vec (p+(q+1)))
-- main.tex 342–356. Statements on the restarted trajectory.
def mixed11 (s : ClosedState p q) (r w c : ℕ → ℝ) (k L : ℕ) (σ ν C δ : ℝ) : Prop :=
  let a := min (ν/2) 2
  let run := closedRun p q θ s r w
  let h := fun i => leverage (run i).1.2 (closedTrajectory p q θ s r w i)
  let e := closedResidual p q θ s r w
  let d := perturb11 p q θ c e
  let V := fun i => energy (run i).1.2 ((run i).1.1 - θ)
  ∀ n, (∀ i < n, h i ≤ 1) →
    let b := (σ^2+δ^3*(centeredMomentConstant (σ^2) a * (1+k))) *
      (2 * Real.log ((run n).1.2.det / s.1.2.det))
    ‖WithLp.toLp 2 (∑ j ∈ range n, w j • d j)‖ ≤
      δ^3*(L + (1+C)*σ^2*(∑ j ∈ range n, e j ^2)) ∧
    (∑ j ∈ range n, ‖WithLp.toLp 2 (d j)‖^2) ≤ C*(∑ j ∈ range n, e j ^2) ∧
    (∑ j ∈ range n, h j * w j^2) ≤ δ^3*L+b ∧
    V n + (∑ j ∈ range n, e j ^2)/4 ≤ V 0 + 3*δ^3*L + b

-- main.tex 315–376, 400–417, 521–530, 562. All events on the original space.
theorem joint11 (hp : 0 < p) (hg : θ (Fin.natAdd p 0) ≠ 0) (c : ℕ → ℝ)
    (hc : Summable fun j => |c j|) (hinv : (impulseInputPolynomial p q θ : PowerSeries ℝ)*PowerSeries.mk c=1)
    (hB : ∀z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q θ)).map Complex.ofRealHom).eval z≠0)
    {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : ClosedState p q) (hi : s.1.2.PosDef) (r w : ℕ → Ω → ℝ)
    (hr : ∀ i, Measurable (r i)) (hw : ∀ i, Measurable (w i))
    (σ ν : ℝ) (hs : 2<ν) (hσ : 0 < σ^2) (k : ℕ) :
    let F := fullReferenceFiltration r w hr hw
    (∀ i, μ[w i | F i] =ᵐ[μ] fun _ => 0) →
    (∀ i, positiveConditionalMoment (F i) μ (fun x => ENNReal.ofReal (w i x^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) →
    ∃ C K b R : ℝ, 0 ≤ C ∧ 1 ≤ K ∧ 0 < b ∧ 0 ≤ R ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 2*δ^3*((1+C)*σ^2) ≤ 1/4 →
    ∃ H : ℝ, 4 ≤ H ∧ ∀ n L : ℕ, H ≤ L →
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ x ∂μ, 1/2 ≤ μ[E.indicator (fun _ => (1:ℝ)) | F n] x) ∧
      ∀ x ∈ E, x ∈ levels μ r w hr hw ν k →
        (∀ i, closedGain p q (closedRun p q θ s (fun j => r j x) (fun j => w j x) i) ≠ 0) →
        let u := closedRun p q θ s (fun i => r i x) (fun i => w i x) n
        let y := fun i => r (n+i) x
        let f := fun i => w (n+i) x
        K * (1 + coordinateSquare (closedTrajectory p q θ u y f 0)) ≤ L →
        mixed11 p q θ u y f c k L σ ν C δ ∧ two11 p q θ u y f c L δ ∧
        window_test p q θ u y f b R δ ∧
        (∀ t, |∑ j ∈ range t, (f j^2-σ^2)| ≤ δ^2*((L:ℝ)+t)) ∧
        ∃ v, optimal9 p q θ v ∧ Blocks.mass σ L ⌈Real.exp (L:ℝ)⌉₊ (test9 p q θ u y f L v) := by
  intro F hm hv
  obtain ⟨C,hC,hmix⟩ := restart_perturb μ p q θ s hi r w hr hw σ ν hs k c hc
  obtain ⟨K,hK,hup⟩ := ideal_half11 p q θ hB k
  obtain ⟨b,R,hb,hR,ht⟩ := joint_test p q θ hp μ r w hr hw s ν σ k hs hσ hm hv
  refine ⟨C,K,b,R,hC,hK,hb,hR,?_⟩
  intro δ hd hd1 hsmall
  obtain ⟨J,hJ,hpair⟩ := two_scores11 p q θ hg c hc hinv μ s hi r w hr hw σ ν δ hs hd hd1 k hm hv
  obtain ⟨A,H,hA,_,hw0⟩ := ht δ hd hd1
  obtain ⟨P,_,hP⟩ := perturb_threshold (p+(q+1)+1) δ hd
  obtain ⟨Q,_,hQ⟩ := square_threshold (min (ν/2) 2) δ (lt_min (by linarith) (by norm_num)) hd
  let a := (1/4)/Real.log 2
  have ha : 0 < a := by unfold a; positivity
  refine ⟨max 4 (max J (max P (max Q (max A ((H+1/2+a*Real.log (1+2))/a))))),le_max_left _ _,?_⟩
  intro n L hL
  simp only [max_le_iff] at hL
  obtain ⟨hl,hj,hp',hq,ha',hl'⟩ := hL
  have hn := Real.add_one_le_exp (L:ℝ)
  have hN := Nat.le_ceil (Real.exp (L:ℝ))
  have hn' : 4 ≤ ⌈Real.exp (L:ℝ)⌉₊ := by exact_mod_cast (by linarith : (4:ℝ) ≤ ⌈Real.exp (L:ℝ)⌉₊)
  obtain ⟨B,hBm,pb,eb⟩ := hw0 n _ L hn' ha'
    (by linarith [Nat.ceil_lt_add_one (Real.exp_pos (L:ℝ)).le])
    (by simpa only [mul_comm (L:ℝ) a] using (div_le_iff₀ ha).mp hl')
  obtain ⟨D,hD,pD,eD⟩ := hmix n L δ (by linarith) hd hm hsmall (hP _ hp') hv (hQ _ hq)
  obtain ⟨S,hS,pS,eS⟩ := hpair n L hj
  refine ⟨B ∩ (Dᶜ ∩ S),hBm.inter (hD.compl.inter hS),?_,?_⟩
  · have pp := GramCov.PredictableClock.conditional_intersection_lower (F n) μ (F.le _) Dᶜ S hD.compl hS
      (1/12) (1/8) (by
        filter_upwards [pD,conditional_complement (F n) μ (F.le _) D hD] with x hx hy
        rw [hy]; linarith) (by norm_num; exact pS)
    have hh := GramCov.PredictableClock.conditional_intersection_lower (F n) μ (F.le _) B (Dᶜ ∩ S)
      hBm (hD.compl.inter hS) (7/24) (1/12+1/8) (by norm_num; exact pb) pp
    norm_num at hh
    exact hh
  intro x hx hlevel hgain u y f hentry
  obtain ⟨hw',hsq,hW⟩ := eb x hx.1 hlevel
  have hu : u.1.2.PosDef := closed_information_positive p q θ s hi _ _ n
  refine ⟨?_,eS x hx.2.2 hlevel (hup u hu y f (fun j => (hlevel _).1) L hentry) hsq,hw',hsq,hW⟩
  have he := eD x hx.2.1 hlevel hgain
  have her : closedResidual p q θ u y f = fun j => closedResidual p q θ s
      (fun i => r i x) (fun i => w i x) (n+j) := by
    funext j
    simp only [u,y,f,closedResidual,closedTrajectory,run_tail]
  intro t h
  simpa only [her,u,y,f,closedTrajectory,run_tail,Nat.add_zero] using
    he t (by simpa only [u,y,f,closedTrajectory,run_tail] using h)
end TAC
