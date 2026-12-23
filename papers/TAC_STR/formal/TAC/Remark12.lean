import TAC.Joint12
import TAC.Fir12
import Paper.InnovationBlocks
namespace TAC
open Paper002.Moment.BurstWindow MeasureTheory Paper002 Paper002.Moment Filter Asymptotics GramCov.FirCooling GramCov.GrowthState
open scoped ProbabilityTheory Topology
universe u
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000
-- main.tex 664–666. Restart at n with the original information and cumulative residual.
theorem remark_two12 
    (q : ℕ) (θ : Vec (0+(q+1)))
    (hB : ∀z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients 0 q θ)).map Complex.ofRealHom).eval z≠0)
    (ν : ℝ) (hν : 2<ν) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k : ℕ, ∃ R c : ℝ, 0 ≤ R ∧ 0 < c ∧
    ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : ClosedState 0 q) (hi : s.1.2.PosDef)
    (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j))
    (σ : ℝ) (hσ : 0<σ^2),
    let run := fun n ω => closedRun 0 q θ s (fun j => r j ω) (fun j => w j ω) n
    let v := fun ω => closedTrajectory 0 q θ s (fun j => r j ω) (fun j => w j ω)
    let F := fullReferenceFiltration r w hr hw
    let V := fun ω n => energy (run n ω).1.2 ((run n ω).1.1-θ)
    let M := fun ω => information s.1.2 (v ω)
    let L := fun ω n => Paper002.Moment.BurstWindow.smallestEigenvalue (by omega)
      (M ω n) (information_positive_all _ (v ω) hi n).isHermitian

    let ε := fun ω => closedResidual 0 q θ s (fun j => r j ω) (fun j => w j ω)
    (∀ j, μ[w j | F j] =ᵐ[μ] fun _ => 0) →
    (∀ j, positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal (w j ω^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) →
    (∀ᵐ ω ∂μ, ω ∈ levels μ r w hr hw ν k) →
    (∀ᵐ ω ∂μ, ∀ j, closedGain 0 q (run j ω) ≠ 0) →
    ∀ n, ∀ᵐ ω ∂μ, 1+GuoBursts.physicalHistorySquare 0 q (run n ω) ≤ c*L ω n →
      V ω n ≤ δ^2*L ω n/16 →
      1-R*(L ω n)^(-ν/2) ≤ μ[({x | (∃ z : ℚ, (z:ℝ) < δ ∧ ∀ i ≥ n,
        ‖WithLp.toLp 2 ((run i x).1.1-θ)‖ ≤ z) ∧
        (fun t => ∑ j ∈ Finset.range t, ε x j^2) =O[atTop] (fun t => Real.log (t:ℝ))}.indicator
        (fun _ => (1:ℝ))) | F n] ω := by
  have hb : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z
      (Polynomial.ofFn (q+1) (trueInputCoefficients 0 q θ)) ≠ 0 := by
    intro z hz
    simpa only [Polynomial.eval_map,Polynomial.aeval_def] using hB z hz
  have hg : θ (Fin.natAdd 0 0) ≠ 0 := by
    have h0 := hb 0 (by simp)
    unfold trueInputCoefficients at h0
    rw [← input_polynomial_ofFn] at h0
    simpa [impulseInputPolynomial,Fin.sum_univ_succ] using h0
  filter_upwards [Fir12.remark2.{u} q θ hg hb ν hν,self_mem_nhdsWithin] with δ ha hd
  have hδ : 0 < δ := hd
  intro k
  obtain ⟨R,c,hR,hc,he⟩ := ha k k (Nat.cast_nonneg _)
  refine ⟨R,c,hR,hc,?_⟩
  intro Ω m μ inst s hi r w hr hw σ hσ run v F V M L ε hm hv hk hgain n
  let y := fun j ω => min (k:ℝ) (max (-(k:ℝ)) (r (n+j) ω))
  let f := fun j => w (n+j)
  have hy (j) : Measurable[F n] (y j) :=
    measurable_const.min (measurable_const.max (full_reference_measurable r w hr hw _ _))
  have hyb j ω : |y j ω| ≤ k := abs_le.mpr
    ⟨le_min (by simp) (le_max_left _ _),min_le_left _ _⟩
  have hy' ω (hω : ω ∈ levels μ r w hr hw ν k) :
      (fun j => y j ω) = (fun j => r (n+j) ω) := by
    funext j
    obtain ⟨hl,hu⟩ := abs_le.mp (hω (n+j)).1
    exact (congrArg (min (k:ℝ)) (max_eq_right hl)).trans (min_eq_right hu)
  have hM : Measurable[F n] (fun ω => M ω n) := by
    simp only [M,v,← closed_information]
    exact (closed_run_adapted 0 q θ s r w hr hw n).fst.snd
  have hL : Measurable[F n] (fun ω => L ω n) :=
    smallest_eigenvalue_measurable (mΩ := F n) (by omega) _ hM
      (fun ω => (information_positive_all _ (v ω) hi n).isHermitian)
  have hlo ω : quadraticLower (L ω n) (run n ω).1.2 := by
    intro x
    have h1 : (run n ω).1.2 = M ω n := closed_information 0 q θ s _ _ n
    rw [h1]
    simpa only [coordinateSquare,dotProduct,pow_two,energy] using
      smallest_eigenvalue_quadratic_bound (by omega) _ (information_positive_all _ (v ω) hi n).isHermitian x
  have hrst ω (hω : ω ∈ levels μ r w hr hw ν k) (j : ℕ) :
      closedRun 0 q θ (run n ω) (fun i => y i ω) (fun i => f i ω) j = run (n+j) ω := by
    rw [hy' ω hω]
    exact run_tail 0 q θ s (fun i => r i ω) (fun i => w i ω) n j
  obtain ⟨G,hG,hsafe,hprob⟩ := he μ (GramCov.shiftedFiltration F n) (run n) y f
    (fun ω => L ω n) hL (fun ω => smallest_eigenvalue_positive (by omega) _ _
      (information_positive_all _ (v ω) hi n)) (closed_run_adapted _ _ _ _ _ _ hr hw n)
    (fun ω => closed_information_positive 0 q θ s hi _ _ n) hlo hy hyb
    (fun j => full_reference_innovation_measurable r w hr hw (n+j)) (fun j => hm (n+j))
    (fun j => hk.mono fun _ hω => (hω (n+j)).2) (by
      filter_upwards [hk,hgain] with ω hω hw'
      intro j
      rw [hrst ω hω j]
      exact hw' _)
  let I := fun ω => 1+GuoBursts.physicalHistorySquare 0 q (run n ω) ≤ c*L ω n ∧
      V ω n ≤ δ^2*L ω n/16
  have hu := local_joint12 μ 0 q θ hB s hi r w hr hw σ ν hσ hν hm hv (hk.mono fun ω hω => ⟨k,Nat.cast_nonneg _,fun j => (hω j).2⟩) (hk.mono fun ω hω => ⟨k,fun j => (hω j).1⟩) hgain n G hG
    (fun ω => 1-R*(L ω n)^(-ν/2)) I δ (3*δ/4) (by linarith)
    (hprob.mono fun ω hω h => hω h.1 h.2)
  refine (hu ?_).mono fun ω hω h1 h2 => hω ⟨h1,h2⟩
  filter_upwards [hsafe,hk] with ω hs hω
  intro hmem
  have hj (i : ℕ) (hi : n ≤ i) :
      ‖WithLp.toLp 2 ((run i ω).1.1-θ)‖ ≤ 3*δ/4 ∧ leverage (run i ω).1.2 (v ω i) ≤ 4 := by
    have h := hs hmem (i-n)
    unfold closedTrajectory at h
    rw [hy' ω hω] at h
    simp only [run,f,run_tail,Nat.add_sub_of_le hi] at h
    have href : y (i-n) ω = r i ω := by
      have hx := congrFun (hy' ω hω) (i-n)
      simpa only [Nat.add_sub_of_le hi] using hx
    simpa only [run,v,closedTrajectory,href] using h
  exact ⟨fun i hi => (hj i hi).1,4,(eventually_ge_atTop n).mono fun i hi => (hj i hi).2⟩
end TAC
