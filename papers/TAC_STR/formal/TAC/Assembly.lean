import TAC.Spectrum
import TAC.Entry
import TAC.Model
namespace TAC
open MeasureTheory Filter Asymptotics Paper002
open scoped ProbabilityTheory
set_option maxHeartbeats 4000000
universe u

-- main.tex 261–282. Explicit remaining obligations for the actual closed trajectory.
theorem closed_rate_of_entry_and_leverage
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
    let run := fun n ω => closedRun p q truth s_init (fun j => r j ω) (fun j => w j ω) n
    let v := fun ω => closedTrajectory p q truth s_init (fun j => r j ω) (fun j => w j ω)
    let ε := fun ω => closedResidual p q truth s_init (fun j => r j ω) (fun j => w j ω)
    let F := fullReferenceFiltration r w hr hw
    let R := fun ω n => ∑ j ∈ Finset.range n, ε ω j ^ 2
    let a := fun ω => regressorEnergy (v ω)
    let V := fun ω n => energy (run n ω).1.2 ((run n ω).1.1-truth)
    let h := fun ω n => leverage (run n ω).1.2 (v ω n)
    let H := fun ω n => (Finset.range (n+1)).sup' (by simp) (fun i => if i < n then h ω i else 0)
    ∀ (L D : Ω → ℕ → ℝ) (c : ℝ), 0 < c →
    (∀ᵐ ω ∂μ, Monotone (L ω) ∧ (∀ j, 0 ≤ D ω j) ∧
      D ω =O[atTop] (fun n => Real.log (Real.exp 1+a ω n))) →
    (∀ n, ∀ᵐ ω ∂μ, 1+V ω n+coordinateSquare (v ω n)+D ω n ≤ c*L ω n →
      1/2 ≤ μ[({x | R x =o[atTop] logSq}.indicator (fun _ => (1:ℝ))) | F n] ω) →
    (∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ n ≥ N, R ω n ≤ (n:ℝ)/4) →
    (∀ᵐ ω ∂μ, ∀ A B C : ℝ, 0 < A → 0 < B → 0 < C →
      ∀ᶠ n : ℕ in atTop, a ω (2*n) ≤ A*n → L ω (2*n) ≤ B*Real.log n → C*H ω n < Real.log n) →
    ∀ᵐ ω ∂μ, R ω =o[atTop] logSq := by
  intro run v ε F R a V h H L D c hc hd he hs hn
  let W := fun ω n => ∑ j ∈ Finset.range n, ε ω j ^ 2 / (1+h ω j)
  have hls := ls_rates μ p q truth hPlantMin s_init hI r w hr hw σ ν hσ hν hmean hvar hhigh href hdefined
  have hm := rate_measurable F (fun j ω => ε ω j) (closed_residual_adapted p q truth s_init r w hr hw)
  refine ae_rate μ F R a V W L H (fun ω n => coordinateSquare (v ω n)) D c hc hm he hs hn ?_
    (hls.mono fun _ x => x.1) ?_
  · filter_upwards [hd] with ω hD
    have hp (j : ℕ) : (run j ω).1.2.PosDef := closed_information_positive p q truth s_init hI _ _ j
    have hh (j : ℕ) : 0 ≤ h ω j := leverage_nonnegative _ _ (hp j)
    have hu (n i : ℕ) (hi : i ≤ n) : (if i < n then h ω i else 0) ≤ H ω n :=
      Finset.le_sup' (fun j => if j < n then h ω j else 0) (Finset.mem_range.mpr (by omega : i < n+1))
    refine ⟨?_,fun n => Finset.sum_nonneg fun _ _ => sq_nonneg _,regressor_energy_monotone _,
      hD.1,fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _,fun _ => rfl,?_,?_,?_,?_,hD.2.1⟩
    · exact fun i j hij => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hij) (fun _ _ _ => sq_nonneg _)
    · intro n
      simpa using hu n n le_rfl
    · intro n
      exact weighted_loss_to_loss (ε ω) (h ω) n (H ω n) (fun j _ => hh j)
        (fun j hj => by simpa [hj] using hu n j hj.le)
    · intro j
      simpa [V,energy] using (hp j).posSemidef.2 ((run j ω).1.1-truth)
    · exact fun n => Finset.sum_nonneg fun j _ =>
        div_nonneg (sq_nonneg _) (add_nonneg zero_le_one (hh j))
  · filter_upwards [hd,hls] with ω hD h' using h'.2.add hD.2.2

-- main.tex 195–206 and 261–282. Only the three stochastic/pathwise inputs remain.
theorem closed_rate_reduction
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
    let run := fun n ω => closedRun p q truth s_init (fun j => r j ω) (fun j => w j ω) n
    let v := fun ω => closedTrajectory p q truth s_init (fun j => r j ω) (fun j => w j ω)
    let ε := fun ω => closedResidual p q truth s_init (fun j => r j ω) (fun j => w j ω)
    let F := fullReferenceFiltration r w hr hw
    let R := fun ω n => ∑ j ∈ Finset.range n, ε ω j ^ 2
    let a := fun ω => regressorEnergy (v ω)
    let V := fun ω n => energy (run n ω).1.2 ((run n ω).1.1-truth)
    let h := fun ω n => leverage (run n ω).1.2 (v ω n)
    let H := fun ω n => (Finset.range (n+1)).sup' (by simp) (fun i => if i < n then h ω i else 0)
    let M := fun ω => information s_init.1.2 (v ω)
    let L := fun ω n => Paper002.Moment.BurstWindow.smallestEigenvalue (by omega)
      (M ω n) (information_positive_all _ (v ω) hI n).isHermitian
    let D := fun ω n => Real.log (1+‖GramCov.euclideanOperator (M ω n)‖ / L ω n)
    ∀ c : ℝ, 0 < c →
    (∀ n, ∀ᵐ ω ∂μ, 1+V ω n+coordinateSquare (v ω n)+D ω n ≤ c*L ω n →
      1/2 ≤ μ[({x | R x =o[atTop] logSq}.indicator (fun _ => (1:ℝ))) | F n] ω) →
    (∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ n ≥ N, R ω n ≤ (n:ℝ)/4) →
    (∀ᵐ ω ∂μ, ∀ A B C : ℝ, 0 < A → 0 < B → 0 < C →
      ∀ᶠ n : ℕ in atTop, a ω (2*n) ≤ A*n → L ω (2*n) ≤ B*Real.log n → C*H ω n < Real.log n) →
    ∀ᵐ ω ∂μ, R ω =o[atTop] logSq := by
  intro run v ε F R a V h H M L D c hc he hs hn
  exact closed_rate_of_entry_and_leverage μ p q truth hPlantMin s_init hI r w hr hw σ ν
    hσ hν hmean hvar hhigh href hdefined L D c hc
    (ae_of_all μ fun ω => spectral_control (by omega) _ hI (v ω)) he hs hn
end TAC
