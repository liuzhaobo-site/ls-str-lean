import TAC.Uniform12
open Real MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
set_option maxHeartbeats 6000000
universe u
namespace TAC
open Matrix Paper002.Moment.BurstWindow Finset GramCov.NoiseSquare
open scoped MatrixOrder
variable (p q : ℕ) (θ : Vec (p+(q+1)))
-- main.tex 315–376, 400–417, 521–530. Separate score, mass and window events.
theorem split12 (hp : 0 < p) (hg : θ (Fin.natAdd p 0) ≠ 0) (c : ℕ → ℝ)
    (hc : Summable fun j => |c j|) (hinv : (impulseInputPolynomial p q θ : PowerSeries ℝ)*PowerSeries.mk c=1)
    (hB : ∀z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q θ)).map Complex.ofRealHom).eval z≠0)
    (σ ν : ℝ) (hs : 2<ν) (hσ : 0 < σ^2) (k : ℕ) :
    ∃ C K b R : ℝ, 0 ≤ C ∧ 1 ≤ K ∧ 0 < b ∧ 0 ≤ R ∧
    ∀ δ η : ℝ, 0 < δ → δ ≤ 1 → 0 < η → η ≤ 1 → 2*δ^3*((1+C)*σ^2) ≤ 1/4 →
    ∃ H : ℝ, 4 ≤ H ∧
    ∀ {Ω : Type u} [_m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : ClosedState p q) (_hi : s.1.2.PosDef) (r w : ℕ → Ω → ℝ)
    (hr : ∀ i, Measurable (r i)) (hw : ∀ i, Measurable (w i)),
    let F := fullReferenceFiltration r w hr hw
    (∀ i, μ[w i | F i] =ᵐ[μ] fun _ => 0) →
    (∀ i, positiveConditionalMoment (F i) μ (fun x => ENNReal.ofReal (w i x^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) →
    ∀ n L : ℕ, H ≤ L →
    let u := fun x => closedRun p q θ s (fun i => r i x) (fun i => w i x) n
    let y := fun x i => r (n+i) x
    let f := fun x i => w (n+i) x
    ∃ E M W : Set Ω, MeasurableSet E ∧ MeasurableSet M ∧ MeasurableSet W ∧
      (∀ᵐ x ∂μ, 3/4 ≤ μ[E.indicator (fun _ => (1:ℝ)) | F n] x) ∧
      (∀ᵐ x ∂μ, 7/8 ≤ μ[M.indicator (fun _ => (1:ℝ)) | F n] x) ∧
      (∀ᵐ x ∂μ, 7/8 ≤ μ[W.indicator (fun _ => (1:ℝ)) | F n] x) ∧
      (∀ x ∈ E, x ∈ levels μ r w hr hw ν k →
        (∀ i, closedGain p q (closedRun p q θ s (fun j => r j x) (fun j => w j x) i) ≠ 0) →
        K * (1 + coordinateSquare (closedTrajectory p q θ (u x) (y x) (f x) 0)) ≤ L →
        mixed11 p q θ (u x) (y x) (f x) c k L σ ν C δ ∧ two11 p q θ (u x) (y x) (f x) c L δ ∧
        ∀ t, |∑ j ∈ range t, (f x j^2-σ^2)| ≤ δ^2*((L:ℝ)+t)) ∧
      (∀ x ∈ M, x ∈ levels μ r w hr hw ν k →
        ∃ v, optimal9 p q θ v ∧ Blocks.mass σ L ⌈Real.exp (L:ℝ)⌉₊ (test9 p q θ (u x) (y x) (f x) L v)) ∧
      (∀ x ∈ W, x ∈ levels μ r w hr hw ν k → window_test p q θ (u x) (y x) (f x) b R η) := by
  obtain ⟨C,hC,hmix⟩ := restart_perturb12.{u} p q θ σ ν hs k c hc
  obtain ⟨K,hK,hup⟩ := ideal_half11 p q θ hB k
  obtain ⟨b,R,hb,hR,ht⟩ := stopped_window.{u} p q θ (by omega) ν σ k hs hσ
  refine ⟨C,K,b,R,hC,hK,hb,hR,?_⟩
  intro δ η hd hd1 he he1 hsmall
  obtain ⟨J,hJ,hpair⟩ := two_scores12.{u} p q θ hg c hc hinv σ ν δ hs hd hd1 k
  obtain ⟨A,hA,hw0⟩ := square_good.{u} ν σ δ k hs hd
  obtain ⟨H,hH,hMass⟩ := Blocks.localized_mass12.{u} σ ν hs hσ k
  obtain ⟨v,hvm,hopt⟩ := Blocks.physical_minimum p q hp θ
  obtain ⟨P,_,hP⟩ := perturb_threshold (p+(q+1)+1) δ hd
  obtain ⟨Q,_,hQ⟩ := square_threshold (min (ν/2) 2) δ (lt_min (by linarith) (by norm_num)) hd
  let a := (1/4)/Real.log 2
  have ha : 0 < a := by unfold a; positivity
  refine ⟨max 4 (max J (max P (max Q (max A ((H+1/2+a*Real.log (1+2))/a))))),le_max_left _ _,?_⟩
  intro Ω m μ inst s hi r w hr hw F hm hv n L hL u y f
  simp only [max_le_iff] at hL
  obtain ⟨hl,hj,hp',hq,ha',hl'⟩ := hL
  have hn := Real.add_one_le_exp (L:ℝ)
  have hN := Nat.le_ceil (Real.exp (L:ℝ))
  have hn' : 4 ≤ ⌈Real.exp (L:ℝ)⌉₊ := by exact_mod_cast (by linarith : (4:ℝ) ≤ ⌈Real.exp (L:ℝ)⌉₊)
  have hM := hMass μ F w (full_reference_innovation_measurable r w hr hw) hm hv
  have hst : Measurable[F n] u := closed_run_adapted p q θ s r w hr hw n
  have hz := @known_rows p q θ Ω (F n) u (fun i => r (n+i)) hst
    (fun i => full_reference_measurable r w hr hw _ n) L
  have har : Measurable[F n] (fun ω => (u ω).1.2 *ᵥ ((u ω).1.1 - θ)) := by
    letI : MeasurableSpace Ω := F n
    exact measurable_matrix_mulVec _ _ _ hst.fst.snd (hst.fst.fst.sub measurable_const)
  obtain ⟨M,hMm,pM,eM⟩ := hM n _ L _ _ _ hn' (Nat.cast_nonneg _)
    (by linarith [Nat.ceil_lt_add_one (Real.exp_pos (L:ℝ)).le])
    (by simpa only [mul_comm (L:ℝ) a] using (div_le_iff₀ ha).mp hl')
    hz.1 (fun j => hvm.comp (hz.2 j)) har
  obtain ⟨W,hW,pW,eW⟩ := ht μ r w hr hw s n hm hv
  obtain ⟨B,hBm,pb,eb⟩ := hw0 L ha' μ r w hr hw n hv
  obtain ⟨D,hD,pD,eD⟩ := hmix μ s hi r w hr hw n L δ (by linarith) hd hm hsmall (hP _ hp') hv (hQ _ hq)
  obtain ⟨S,hS,pS,eS⟩ := hpair μ s hi r w hr hw hm hv n L hj
  refine ⟨B ∩ (Dᶜ ∩ S),M,W,hBm.inter (hD.compl.inter hS),hMm,hW,?_,pM,pW,?_,?_,?_⟩
  · have pp := GramCov.PredictableClock.conditional_intersection_lower (F n) μ (F.le _) Dᶜ S hD.compl hS
      (1/12) (1/8) (by
        filter_upwards [pD,conditional_complement (F n) μ (F.le _) D hD] with x hx hy
        rw [hy]; linarith) (by norm_num; exact pS)
    have hh := GramCov.PredictableClock.conditional_intersection_lower (F n) μ (F.le _) B (Dᶜ ∩ S)
      hBm (hD.compl.inter hS) (1/24) (1/12+1/8) (by norm_num; exact pb) pp
    norm_num at hh
    exact hh
  · intro x hx hlevel hgain hentry
    have hsq := eb x hx.1 hlevel
    have hu : (u x).1.2.PosDef := closed_information_positive p q θ s hi _ _ n
    refine ⟨?_,eS x hx.2.2 hlevel (hup (u x) hu (y x) (f x) (fun j => (hlevel _).1) L hentry) hsq,hsq⟩
    have hD' := eD x hx.2.1 hlevel hgain
    have her : closedResidual p q θ (u x) (y x) (f x) = fun j => closedResidual p q θ s
        (fun i => r i x) (fun i => w i x) (n+j) := by
      funext j
      simp only [u,y,f,closedResidual,closedTrajectory,run_tail]
    intro t h
    simpa only [her,u,y,f,closedTrajectory,run_tail,Nat.add_zero] using
      hD' t (by simpa only [u,y,f,closedTrajectory,run_tail] using h)
  · exact fun x hx hlevel => ⟨v,hopt,eM x hx (fun i => (hlevel i).2)⟩
  · exact fun x hx hlevel T ℓ B => eW x hx hlevel T η ℓ B he.le he1
end TAC
