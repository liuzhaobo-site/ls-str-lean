import Paper.SourceFirCombinedEntryLimit
set_option autoImplicit false
set_option maxHeartbeats 7000000
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics Paper002 Paper002.Moment
open scoped Topology BigOperators ProbabilityTheory ENNReal
namespace GramCov.FirCooling
open Paper002.Moment.BurstWindow Paper002.Moment.GuoGlobal
universe u

theorem source_original_fir_cooling_budget_limit (guo : GuoRegularizedLSBounds.{u})
    (q : ℕ) (truth : Paper002.Vec (0+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients 0 q truth)).map Complex.ofRealHom).eval z≠0)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → Paper002.ClosedState 0 q) (hs₀ : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ) (hr : ∀ n,Measurable[F 0] (r n)) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hS : ∀ ω,(s₀ ω).1.2.PosDef) (σ ν γ γ₁ : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hγ : 2/ν<γ) (hγγ₁ : γ<γ₁) (hγ₁ : γ₁<1)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ] fun _ => 0)
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐ ω ∂μ,∃ Y : ℝ,∀ n,|r n ω|≤Y)
    (hdefined : ∀ᵐ ω ∂μ,∀ n,Paper002.closedGain 0 q
      (Paper002.closedRun 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)≠0)
    (CB κ δ C s : ℝ) (hCB : 0≤CB) (hκ : 0≤κ) (hδ : 0<δ) (hs : 2<s) :
    ∀ᵐω∂μ,
      let run:=fun N=>Paper002.closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (N+(q+1))
      let L:=fun N=>smallestEigenvalue (show 0<0+(q+1) by omega) (run N).1.2
        (Paper002.closed_information_positive 0 q truth (s₀ ω) (hS ω) (fun j=>r j ω) (fun j=>w j ω) (N+(q+1))).isHermitian
      let V:=fun N=>Paper002.energy (run N).1.2 ((run N).1.1-truth)
      let M:=fun N=>‖WithLp.toLp 2 (GramCov.GrowthState.physicalHistory 0 q (run N))‖
      let l:=atTop ⊓ Filter.principal {n : ℕ | |truth (Fin.natAdd 0 0)|/2≤|Paper002.closedGain 0 q
        (Paper002.closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n)-truth (Fin.natAdd 0 0)| ∧
        (n:ℝ)^γ₁≤(Paper002.closedInput 0 q
          (Paper002.closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n) (r n ω))^2 ∧
        (∑j∈Finset.range (q+1),w (n+j) ω^2)≤4*((q+1:ℕ):ℝ)*σ^2}
      Tendsto (fun n=>32*(V n+κ*((q+1+⌈CB*Real.log (Real.exp 1+(M n)^2)⌉₊:ℕ):ℝ))/(δ^2*L n)+
        C*(L n)^(-(s-2)/4)) l (𝓝 0) := by
  have hh:=source_original_fir_burst_limit guo q truth hB μ F s₀ hs₀ r w hr hw hS
    σ ν γ γ₁ hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdefined
  filter_upwards [hh] with ω hh
  dsimp only
  apply fir_cooling_failure_of_combined_ratio _ (q+1) CB κ δ C s hCB hκ hδ hs
  · intro N
    exact smallest_eigenvalue_positive _ _ _ (Paper002.closed_information_positive 0 q truth (s₀ ω) (hS ω)
      (fun j=>r j ω) (fun j=>w j ω) (N+(q+1)))
  · intro N
    have hp:=Paper002.closed_information_positive 0 q truth (s₀ ω) (hS ω) (fun j=>r j ω) (fun j=>w j ω) (N+(q+1))
    simpa only [Paper002.energy,star_trivial] using hp.posSemidef.2
      ((Paper002.closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (N+(q+1))).1.1-truth)
  · have hnorm (st : Paper002.ClosedState 0 q) :
        ‖WithLp.toLp 2 (GramCov.GrowthState.physicalHistory 0 q st)‖^2=GuoBursts.physicalHistorySquare 0 q st:=
        GramCov.FrozenTracking.physical_history_closed_norm 0 q st
    simpa only [Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one,hnorm,Nat.zero_add] using hh

end GramCov.FirCooling
