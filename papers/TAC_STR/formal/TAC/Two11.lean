import TAC.Rows11
import TAC.JoinMixed11
namespace TAC
open MeasureTheory Paper002 Paper002.Moment Paper002.Moment.BurstWindow Filter Matrix Finset
open scoped MatrixOrder ENNReal ProbabilityTheory
set_option maxHeartbeats 3600000
variable (p q : ℕ) (θ : Vec (p+(q+1)))
def two11 (s : ClosedState p q) (r w c : ℕ → ℝ) (L : ℕ) (δ : ℝ) : Prop :=
  let A := comparison9 p q θ s r L
  let z := ideal9 p q θ s r
  let v := clean11 p q θ s c r w
  ∀ t, energy (A t)⁻¹ (∑ j ∈ range t, w j • v j) ≤ δ^4*clock9 L t/16 ∧
    energy (A t)⁻¹ (∑ j ∈ range t, (if j = 0 then (0:ℝ) else w (j-1)) • z j) ≤ δ^4*clock9 L t/16

-- main.tex 358–376. Both actual score sequences, with their distinct time indices.
theorem two_scores11 (hg : θ (Fin.natAdd p 0) ≠ 0) (c : ℕ → ℝ)
    (hc : Summable fun j => |c j|) (hinv : (impulseInputPolynomial p q θ : PowerSeries ℝ)*PowerSeries.mk c=1)
    {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : ClosedState p q) (hi : s.1.2.PosDef) (r w : ℕ → Ω → ℝ)
    (hr : ∀ i, Measurable (r i)) (hw : ∀ i, Measurable (w i))
    (σ ν δ : ℝ) (hs : 2<ν) (hd : 0 < δ) (hd1 : δ ≤ 1) (k : ℕ) :
    let F := fullReferenceFiltration r w hr hw
    (∀ i, μ[w i | F i] =ᵐ[μ] fun _ => 0) →
    (∀ i, positiveConditionalMoment (F i) μ (fun x => ENNReal.ofReal (w i x^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) →
    ∃ H : ℝ, 1 ≤ H ∧ ∀ n L : ℕ, H ≤ L →
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ x ∂μ, 7/8 ≤ μ[E.indicator (fun _ => (1:ℝ)) | F n] x) ∧
      ∀ x ∈ E, x ∈ levels μ r w hr hw ν k →
        let u := closedRun p q θ s (fun i => r i x) (fun i => w i x) n
        let y := fun i => r (n+i) x
        let f := fun i => w (n+i) x
        let A := comparison9 p q θ u y L
        (∀ t, A t ≤ A 0 + ((L:ℝ)/2*t) • (1:Mat (p+(q+1)))) →
        (∀ t, |∑ j ∈ range t, (f j^2-σ^2)| ≤ δ^2*((L:ℝ)+t)) →
        two11 p q θ u y f c L δ := by
  intro F hm hv
  obtain ⟨K,hK,hb⟩ := physical_budget p q θ hg c hc hinv σ
  have hw' := full_reference_innovation_measurable r w hr hw
  obtain ⟨H,hH,h1⟩ := local_score11 μ F w (d:=p+(q+1)) hw' σ ν K δ hs hK.le hd k hm hv
  obtain ⟨G,hG,h2⟩ := local_score11 μ F w (d:=p+(q+1)) hw' σ ν 1 δ hs zero_le_one hd k hm hv
  refine ⟨max H G,hH.trans (le_max_left _ _),?_⟩
  intro n L hL
  let u := fun x => closedRun p q θ s (fun i => r i x) (fun i => w i x) n
  let y := fun x i => r (n+i) x
  let f := fun x i => w (n+i) x
  let A := fun t x => comparison9 p q θ (u x) (y x) L t
  let v := fun i x => clean11 p q θ (u x) c (y x) (f x) i
  let z := fun i x => ideal9 p q θ (u x) (y x) (i+1)
  have hu x : (u x).1.2.PosDef := closed_information_positive p q θ s hi _ _ n
  have ho x := row_order11 p q θ (u x) (hu x) (y x) L
  have hp (t x) : (A t x).PosDef := comparison_pos p q θ _ (hu x) _ _ _
  have hm' x : Monotone (fun i => A i x) := (ho x).1
  have hz := @known_rows p q θ Ω (F n) u (fun i => r (n+i))
    (closed_run_adapted p q θ s r w hr hw n) (fun i => full_reference_measurable r w hr hw _ n) L
  have hvm (i) : Measurable[F (n+i)] (v i) := by
    let e := fun j x => closedResidual p q θ s (fun l => r l x) (fun l => w l x) (n+j)
    have h := (closed_phi_adapted p q θ s r w hr hw (n+i)).sub
      (perturb_adapted F p q n θ c e (fun j => closed_residual_adapted p q θ s r w hr hw (n+j)) i)
    have heq (x) : closedResidual p q θ (u x) (y x) (f x) = fun j => e j x := by
      funext j
      simp only [u,y,f,closedResidual,closedTrajectory,run_tail,e]
    simpa only [v,clean11,heq,u,y,f,closedTrajectory,run_tail] using h
  obtain ⟨D,hD,pD,eD⟩ := h1 n L (max_le_iff.mp hL).1 A v hz.2 hp hm' hvm (fun x => (ho x).2.1)
  obtain ⟨B,hB,pB,eB⟩ := h2 n L (max_le_iff.mp hL).2 (fun t => A (t+1)) z
    (fun t => hz.2 _) (fun t => hp _) (fun x _ _ h => hm' x (Nat.succ_le_succ h))
    (fun j => (hz.1 (j+1)).mono (F.mono (Nat.le_add_right n j)) le_rfl)
    (fun x => (ho x).2.1.trans (hm' x (Nat.zero_le _)))
  refine ⟨Dᶜ ∩ Bᶜ,hD.compl.inter hB.compl,?_,?_⟩
  · have hh := GramCov.PredictableClock.conditional_intersection_lower (F n) μ (F.le _) Dᶜ Bᶜ hD.compl hB.compl
      (1/16) (1/16) (by
        filter_upwards [pD,conditional_complement (F n) μ (F.le _) D hD] with x hx hy
        rw [hy]; linarith) (by
        filter_upwards [pB,conditional_complement (F n) μ (F.le _) B hB] with x hx hy
        rw [hy]; linarith)
    norm_num at hh
    exact hh
  intro x hx hlevel st r' w' A' hup hsq t
  have hloc : x ∈ momentLocalization μ F w ν k := fun i => (hlevel i).2
  have hupper (i : ℕ) : A i x ≤ A 0 x + ((L:ℝ)*i) • (1:Mat (p+(q+1))) := by
    refine (hup i).trans (add_le_add le_rfl (smul_le_smul_of_nonneg_right ?_ Matrix.PosSemidef.one.nonneg))
    linarith [mul_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L) (Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  have hshift (i : ℕ) : A (i+1) x ≤ A 1 x + ((L:ℝ)*i) • (1:Mat (p+(q+1))) := by
    cases i with
    | zero => simp
    | succ i =>
      refine (hup _).trans (add_le_add (hm' x (Nat.zero_le _))
        (smul_le_smul_of_nonneg_right ?_ Matrix.PosSemidef.one.nonneg))
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) L,Nat.cast_nonneg (α:=ℝ) i]
  have ht (i : ℕ) (a : Vec (p+(q+1))) (j : ℕ) (hj : j ≤ i)
      (ha : ‖WithLp.toLp 2 (inverseSqrt (A i x) *ᵥ a)‖ ≤ δ^2/4*Real.sqrt (clock9 L j)) :
      energy (A i x)⁻¹ a ≤ δ^4*clock9 L i/16 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) ha 2
    rw [inverse_sqrt_energy _ (hp i x),mul_pow,Real.sq_sqrt ((Nat.cast_nonneg L).trans ((clock_bounds L).2 j).1)] at h
    unfold energy
    linarith only [h,mul_le_mul_of_nonneg_left ((clock_bounds L).1 hj) (pow_nonneg hd.le 4)]
  constructor
  · exact ht t _ t le_rfl (eD x hx.1 hloc hupper t (fun j _ =>
      hb _ (hu x) _ _ L (j+1) δ hd.le hd1 (hsq _)))
  · rw [lag11]
    cases t with
    | zero => simp [energy,clock9]; positivity
    | succ i =>
      exact ht (i+1) _ i (Nat.le_succ _) (eB x hx.2 hloc hshift i (fun j _ => by
        rw [one_smul]; exact (ho x).2.2 (j+1)))
end TAC
