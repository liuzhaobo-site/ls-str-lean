import TAC.Raw9
import TAC.Joint9
namespace TAC.Blocks
open Paper002 Paper002.Moment MeasureTheory Filter Matrix Real
open scoped ProbabilityTheory ENNReal
set_option maxHeartbeats 3000000

-- main.tex 400–416. Restart at n with all known rows, including the prior.
noncomputable def score {d : ℕ} (z v : ℕ → Vec d) (a : Vec d) (w : ℕ → ℝ) (t : ℕ) :=
  (v t ⬝ᵥ a + ∑ i ∈ Finset.range t, (v t ⬝ᵥ z i + if i = 0 then 0 else w (i-1))*w i)/(t:ℝ)

def mass (σ L : ℝ) (N : ℕ) (W : ℕ → ℝ) : Prop :=
  let b := (1/4)/Real.log 2
  let c := min (1/3) (σ^4/32*b)
  ∀ T : ℕ, c/4*(⌊L+log (1+(T:ℝ))⌋₊:ℝ) ≤ L + ∑ i ∈ (Finset.range T).filter (fun i => N ≤ i), (W i)^2

theorem mass_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (z v : ℕ → Ω → Vec d) (a : Ω → Vec d) (w : ℕ → Ω → ℝ)
    (hz : ∀ i, Measurable (z i)) (hv : ∀ i, Measurable (v i)) (ha : Measurable a)
    (hw : ∀ i, Measurable (w i)) (σ L : ℝ) (N : ℕ) :
    MeasurableSet {ω | mass σ L N (score (fun i => z i ω) (fun i => v i ω) (a ω) (fun i => w i ω))} := by
  unfold mass
  simp only [Set.setOf_forall]
  refine MeasurableSet.iInter fun T => measurableSet_le measurable_const (measurable_const.add
    (Finset.measurable_fun_sum _ fun t _ => Measurable.pow_const ?_ _))
  unfold score
  refine Measurable.div_const ((measurable_dot_product _ _ _ (hv t) ha).add
    (Finset.measurable_fun_sum _ fun i _ => Measurable.mul (Measurable.add
      (measurable_dot_product _ _ _ (hv t) (hz i)) ?_) (hw i))) _
  by_cases h : i = 0
  · simp [h]
  · simpa [h] using hw (i-1)

-- main.tex 262, 400–416. Transfer the block event from continued innovations.
theorem localized_mass {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (w : ℕ → Ω → ℝ)
    (hw : ∀ i, Measurable[F (i+1)] (w i)) (σ s : ℝ) (hs : 2<s) (hσ : 0<σ^2)
    (hm : ∀ i, μ[w i|F i] =ᵐ[μ] fun _ => 0)
    (hv : ∀ i, positiveConditionalMoment (F i) μ (fun ω => ENNReal.ofReal (w i ω^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) (k : ℕ) :
    let b := (1/4)/log 2
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (n N : ℕ) (L : ℝ) {d : ℕ} (z v : ℕ → Ω → Vec d) (a : Ω → Vec d),
      4 ≤ N → 0 ≤ L → (N:ℝ) ≤ 2*exp L → R+1/2+b*log (1+2) ≤ b*L →
      (∀ i, Measurable[F n] (z i)) → (∀ i, Measurable[F n] (v i)) → Measurable[F n] a →
      ∃ B : Set Ω, MeasurableSet B ∧
        (∀ᵐ ω ∂μ, 7/8 ≤ μ[B.indicator (fun _ => (1:ℝ)) | F n] ω) ∧
        ∀ ω ∈ B, ω ∈ momentLocalization μ F w s k →
          mass σ L N (score (fun i => z i ω) (fun i => v i ω) (a ω) (fun i => w (n+i) ω)) := by
  intro b
  letI : IsProbabilityMeasure (signPathMeasure σ) := sign_path_probability σ
  let ρ := μ.prod (signPathMeasure σ)
  let K := max (k:ℝ) (|σ|^s)
  obtain ⟨R,hR,hu⟩ := raw_lower s K σ hs ((Nat.cast_nonneg _).trans (le_max_left _ _)) hσ ρ
  refine ⟨R,hR,?_⟩
  intro n N L d z v a hn hl hN hL hz hvm ha
  let H := productFiltration F signFiltration
  let G := GramCov.shiftedFiltration H n
  let wf := fun i => continuedNoise μ F w s n (ENNReal.ofReal (k:ℝ)) (n+i)
  have hdata := GramCov.GlobalActual.source_continued_noise_data_from_original_variance μ F w hw σ s hσ hm hv n k
  have hmeas (i) : Measurable[G (i+1)] (wf i) := by
    simpa only [G,H,wf,GramCov.shiftedFiltration,Nat.add_assoc] using hdata.1 (n+i)
  have hf : @Measurable (Ω × (ℕ → ℝ)) Ω (G 0) (F n) Prod.fst := by
    simpa only [G,H,GramCov.shiftedFiltration,Nat.add_zero,productFiltration] using
      (@measurable_fst Ω (ℕ → ℝ) (F n) (signFiltration n))
  obtain ⟨E,he,pe,ae⟩ := hu G N L wf (fun i x => z i x.1) (fun i x => v i x.1)
    (fun x => a x.1) hn hl hN hL hmeas (fun i => (hz i).comp hf) (fun i => (hvm i).comp hf)
    (ha.comp hf) (fun i => hdata.2.1 (n+i)) (fun i => by
      simp only [← sq]; exact hdata.2.2.1 (n+i)) (fun i => hdata.2.2.2.1 (n+i) (Nat.le_add_right _ _))
  let B := (momentLocalization μ F w s k)ᶜ ∪ {ω | mass σ L N
    (score (fun i => z i ω) (fun i => v i ω) (a ω) (fun i => w (n+i) ω))}
  have hB : MeasurableSet B := ((iSup_le F.le) _ (moment_localization_measurable μ F w s k)).compl.union
    (mass_measurable z v a (fun i => w (n+i)) (fun i => (hz i).mono (F.le _) le_rfl)
      (fun i => (hvm i).mono (F.le _) le_rfl) (ha.mono (F.le _) le_rfl)
      (fun i => (hw _).mono (F.le _) le_rfl) σ L N)
  refine ⟨B,hB,?_,fun _ h h' => h.resolve_left (not_not.mpr h')⟩
  have hp : (fun _ => (1:ℝ)-1/8) ≤ᵐ[ρ] ρ[Eᶜ.indicator (fun _ => (1:ℝ)) | G 0] := by
    filter_upwards [pe,conditional_complement (G 0) ρ (G.le _) E he] with x hx hy
    rw [hy]; linarith
  have ht := BurstWindow.coupled_conditional_success_lower μ (signPathMeasure σ) F signFiltration n
    Set.univ B Eᶜ MeasurableSet.univ hB he.compl (1/8) hp (by
      intro x _ hx
      by_cases h : x.1 ∈ momentLocalization μ F w s k
      · right
        have hw' : (fun i => w (n+i) x.1) = (fun i => wf i x) :=
          funext fun i => (congrFun (hdata.2.2.2.2 x.1 h x.2) (n+i)).symm
        simp only [Set.mem_setOf_eq,hw']
        exact ae x hx
      · exact Or.inl h)
  simpa only [Set.compl_univ,Set.indicator_empty,condExp_const (F.le n),condExp_zero,Pi.zero_apply,sub_zero,
    show (1:ℝ)-1/8=7/8 by norm_num] using ht
end TAC.Blocks
