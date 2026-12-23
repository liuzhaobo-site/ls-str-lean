import TAC.Energy9
namespace TAC
open Paper002 Paper002.Moment.BurstWindow MeasureTheory Filter Matrix Real
open scoped ProbabilityTheory ENNReal Topology
set_option maxHeartbeats 4000000
universe u

-- main.tex 315–377, 419–489, 496–561. Remaining obligations on the actual path.
def remaining9 (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q) (r w : ℕ → ℝ)
    (J δ σ L c R : ℝ) (N : ℕ) : Prop :=
  window_test p q θ s r w c R δ →
  (∀ t, |∑ j ∈ Finset.range t, (w j^2-σ^2)| ≤ δ^2*(L+t)) →
  (∃ v, optimal9 p q θ v ∧ Blocks.mass σ L N (test9 p q θ s r w L v)) →
  stopped_bounds p q θ s r w J δ σ L (clock9 L) (comparison9 p q θ s r L)

-- main.tex 561–577. The remaining conditional failure budget is 3/24.
theorem finish9 {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ m) (n : ℕ) (B E I : Set Ω) (hb : MeasurableSet B) (he : MeasurableSet E)
    (pb : ∀ᵐ ω ∂μ, 15/24 ≤ μ[B.indicator (fun _ => (1:ℝ)) | F n] ω)
    (pe : ∀ᵐ ω ∂μ, ω ∈ I → 21/24 ≤ μ[E.indicator (fun _ => (1:ℝ)) | F n] ω) :
    ∀ᵐ ω ∂μ, ω ∈ I → 1/2 ≤ μ[(B ∩ E).indicator (fun _ => (1:ℝ)) | F n] ω := by
  have h := condExp_mono (m:=F n) ((integrable_const _).indicator (hb.diff he))
    ((integrable_const (μ:=μ) (1:ℝ)).indicator he.compl)
    (show (B \ E).indicator (fun _ => (1:ℝ)) ≤ᵐ[μ] Eᶜ.indicator (fun _ => (1:ℝ)) from by
      filter_upwards with ω
      by_cases h : ω ∈ E <;> by_cases k : ω ∈ B <;> simp [Set.indicator,h,k])
  filter_upwards [pb,pe,h,conditional_complement (F n) μ (F.le _) E he,
    arx_conditional_loss μ F n B E hb he] with ω h1 h2 h3 h4 h5
  intro hi
  rw [h4] at h3
  linarith [h2 hi]

-- main.tex 137–143. The only open branch is p positive.
theorem performance_from_arx (estimates :
    ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q : ℕ) (hp : 0 < p) (truth : Vec (p+(q+1)))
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
      (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) j)≠0),
    let run := fun n ω => closedRun p q truth s_init (fun j => r j ω) (fun j => w j ω) n
    let v := fun ω => closedTrajectory p q truth s_init (fun j => r j ω) (fun j => w j ω)
    let F := fullReferenceFiltration r w hr hw
    let V := fun ω n => energy (run n ω).1.2 ((run n ω).1.1-truth)
    let M := fun ω => information s_init.1.2 (v ω)
    let L := fun ω n => Paper002.Moment.BurstWindow.smallestEigenvalue (by omega)
      (M ω n) (information_positive_all _ (v ω) hI n).isHermitian
    let D := fun ω n => Real.log (1+‖GramCov.euclideanOperator (M ω n)‖ / L ω n)

    let G := levels μ r w hr hw ν
    (∀ k, ∀ c R : ℝ, 0 < c → 0 ≤ R → ∃ J : ℝ, 0 < J ∧ ∀ K : ℝ, 0 < K →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ K*δ^2 < 1/4 ∧ K*δ < 1/2 ∧ K*δ^4 ≤ 1/2 ∧
      ∃ a : ℝ, 0 < a ∧
      ∀ n j : ℕ, 1 ≤ j →
        let U := {ω | ω ∈ G k ∧ (j:ℝ) ≤ L ω n ∧ L ω n < (j:ℝ)+1}
        let I := {ω | ω ∈ U ∧ 1+V ω n+coordinateSquare (v ω n)+D ω n ≤ a*L ω n}
        ∃ E : Set Ω, MeasurableSet E ∧
          (∀ᵐ ω ∂μ, ω ∈ I → 21/24 ≤ μ[E.indicator (fun _ => (1:ℝ)) | F n] ω) ∧
          (∀ᵐ ω ∂μ, ω ∈ E → ω ∈ U →
            logEnergy9 p q truth s_init (fun i => r i ω) (fun i => w i ω) n k σ ν j →
            remaining9 p q truth (run n ω)
            (fun i => r (n+i) ω) (fun i => w (n+i) ω) J δ σ j c R ⌈exp (j:ℝ)⌉₊))) :
    Performance.{u} := by
  apply performance_from_strata
  intro Ω m μ inst p q θ hB s hi r w hr hw σ ν hσ hν hm hv hh href hd run v F V h M L D G k
  rcases Nat.eq_zero_or_pos p with hp|hp
  · subst p
    obtain ⟨a,ha,hu⟩ := fir_entry μ q θ hB s hi r w hr hw σ ν hσ hν hm hv k
    refine ⟨a,ha,fun n j => ?_⟩
    obtain ⟨S,hs,he,hp⟩ := hu n
    exact ⟨S,hs,he.mono fun _ h0 hx _ _ => h0 hx,hp.mono fun _ h0 hg he _ _ => h0 hg he⟩
  have hb : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z (impulseInputPolynomial p q θ) ≠ 0 := by
    intro z hz
    simpa only [Polynomial.eval_map,Polynomial.aeval_def,GramCov.GrowthState.trueInputCoefficients,
      input_polynomial_ofFn] using hB z hz
  have hg : θ (Fin.natAdd p 0) ≠ 0 := by
    have h0 := hb 0 (by simp)
    simpa [impulseInputPolynomial,Fin.sum_univ_succ] using h0
  obtain ⟨c,R,hc,hR,hw0⟩ := joint_test p q θ hp μ r w hr hw s ν σ k hν hσ hm hv
  obtain ⟨J,hJ,hu⟩ := estimates μ p q hp θ hB s hi r w hr hw σ ν hσ hν hm hv hh href hd k c R hc hR
  obtain ⟨K,hK,hout⟩ := physical_nonexit p q θ hg hb J hJ
  obtain ⟨δ,hδ,hd1,h1,h2,h3,hu⟩ := hu K hK
  obtain ⟨A,H,hA,_,hwin⟩ := hw0 δ hδ hd1
  obtain ⟨a,ha,he⟩ := hu
  let b := (1/4)/log 2
  have hb' : 0 < b := by unfold b; positivity
  obtain ⟨Z,hZ,huZ⟩ := energy_good9 μ p q θ s hi r w hr hw σ ν hν k hm hv
  let T := max (max 4 Z) (max A ((H+1/2+b*log (1+2))/b))
  have ht : 4 ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  let a' := min a (1/(T+1))
  have ht' : 0 < T+1 := by linarith
  have ha' : 0 < a' := by unfold a'; positivity
  refine ⟨a',ha',?_⟩
  intro n j
  have hl (ω) : 0 < L ω n := GramCov.FirCooling.smallest_eigenvalue_positive (by omega) _ _
    (information_positive_all _ (v ω) hi n)
  by_cases hj : T ≤ (j:ℝ)
  · have hj' : 1 ≤ j := by exact_mod_cast (by linarith : (1:ℝ) ≤ j)
    have hn := Real.add_one_le_exp (j:ℝ)
    have hN := Nat.le_ceil (exp (j:ℝ))
    have hn' : 4 ≤ ⌈exp (j:ℝ)⌉₊ := by exact_mod_cast (by linarith : (4:ℝ) ≤ ⌈exp (j:ℝ)⌉₊)
    obtain ⟨h4,h5⟩ := max_le_iff.mp ((max_le_iff.mp hj).2)
    obtain ⟨B,hBm,pb,eb⟩ := hwin n _ j hn' h4
      (by linarith [Nat.ceil_lt_add_one (exp_pos (j:ℝ)).le]) (by simpa only [mul_comm (j:ℝ) b] using (div_le_iff₀ hb').mp h5)
    obtain ⟨D₀,hD,pD,eD⟩ := huZ n j ((le_max_right _ _).trans (max_le_iff.mp hj).1)
    have pBD : ∀ᵐ ω ∂μ, 15/24 ≤ μ[(B \ D₀).indicator (fun _ => (1:ℝ)) | F n] ω := by
      have hm' := condExp_mono (m:=F n) ((integrable_const _).indicator (hBm.inter hD))
        ((integrable_const (μ:=μ) (1:ℝ)).indicator hD)
        (show (B ∩ D₀).indicator (fun _ => (1:ℝ)) ≤ᵐ[μ] D₀.indicator (fun _ => (1:ℝ)) from by
          filter_upwards with ω
          by_cases x : ω ∈ B <;> by_cases y : ω ∈ D₀ <;> simp [Set.indicator,x,y])
      filter_upwards [pb,pD,hm',arx_conditional_loss μ F n B D₀ hBm hD] with ω x y z u
      linarith
    obtain ⟨E,hEm,pe,ee⟩ := he n j hj'
    refine ⟨(B \ D₀) ∩ E,(hBm.diff hD).inter hEm,?_,?_⟩
    · filter_upwards [ee,hd] with ω hx hg'
      intro hω hlow hup hG
      obtain ⟨hw',hs',hm'⟩ := eb ω hω.1.1 hG
      obtain ⟨hl',hv',hm'',hp',hpos,hgram,hscore,hnoise⟩ :=
        hx hω.2 ⟨hG,hlow,hup⟩ (eD ω hω.1.2 hG hg') hw' hs' hm'
      have ho := hout (run n ω) (fun i => r (n+i) ω) (fun i => w (n+i) ω)
        (closed_information_positive p q θ s hi _ _ n) (by
          intro i
          unfold run
          rw [run_tail]
          exact hg' _) δ σ j (clock9 j) _ hδ hl' hv' hm'' hp' h1 h2 h3 hpos hgram hscore hnoise
      refine ⟨δ,?_⟩
      filter_upwards [eventually_ge_atTop n] with i hi'
      have hh' := (ho (i-n)).1.le
      simp only [run,closedTrajectory,run_tail,Nat.add_sub_of_le hi'] at hh'
      exact hh'
    · filter_upwards [finish9 μ F n _ E _ (hBm.diff hD) hEm pBD pe] with ω hx
      intro hG hentry hlow hup
      exact hx ⟨⟨hG,hlow,hup⟩,hentry.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (hl ω).le)⟩
  · refine ⟨∅,MeasurableSet.empty,ae_of_all μ fun _ h0 => False.elim h0,?_⟩
    filter_upwards with ω
    intro _ he' _ hup
    have hv' : 0 ≤ V ω n := by
      simpa [V,energy,run] using (closed_information_positive p q θ s hi
        (fun i => r i ω) (fun i => w i ω) n).posSemidef.2 ((run n ω).1.1-θ)
    have hf : 0 ≤ coordinateSquare (v ω n) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hd' : 0 ≤ D ω n := log_nonneg (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (hl ω).le))
    have h6 : a'*L ω n < 1 := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) (hl ω).le) ?_
      rw [one_div,inv_mul_lt_iff₀ ht']
      linarith
    linarith
end TAC
