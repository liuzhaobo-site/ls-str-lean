import TAC.Nonexit
import TAC.Stopped
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open Paper002.Moment.FirStoppedScore
open scoped ENNReal ProbabilityTheory Topology
namespace TAC.FirNext
universe u
-- main.tex 618–662. Conditional successful event and pathwise leverage control.
theorem safe_leverage (d : ℕ) (s Ks δ ρ : ℝ) (hs : 2 < s) (hδ : 0 < δ)
    (hK : 0 ≤ Ks) (hδ1 : √δ ≤ 1) (hsmall : 12*√δ ≤ 1-ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
      (S : Ω → WithTop ℕ) (v z e : ℕ → Ω → Vec d) (H D : ℕ → Ω → Mat d)
      (A : Ω → Mat d) (w lam : ℕ → Ω → ℝ) (B L : ℝ),
      Measurable[F 0] A → (∀ ω, (A ω).PosDef) →
      (∀ n, Measurable[F 0] (D n)) → (∀ n ω, (H n ω).PosSemidef) →
      (∀ n, Measurable[F n] (v n)) → (∀ n, Measurable (e n)) →
      (∀ n, MeasurableSet[F n] {ω | S ω ≤ (n : WithTop ℕ)}) →
      0 ≤ B → (∀ (n : ℕ) ω, (n : WithTop ℕ) < S ω → ‖WithLp.toLp 2 (v n ω)‖ ≤ B) →
      (∀ n, Measurable[F (n+1)] (w (n+1))) →
      (∀ n, μ[w (n+1) | F n] =ᵐ[μ] fun _ => 0) →
      (∀ n, positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal (|w (n+1) ω| ^ s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal Ks) →
      (∀ n ω, D n ω = vecMulVec (z n ω) (z n ω) + (3*√δ) • H n ω) →
      (∀ n ω x, (x ⬝ᵥ z n ω)^2 ≤ x ⬝ᵥ (H n ω *ᵥ x)) →
      (∀ (n : ℕ) ω, (n : WithTop ℕ) < S ω → ∀ x : Vec d,
        (x ⬝ᵥ (v n ω-z n ω))^2 ≤ δ*(x ⬝ᵥ (H n ω *ᵥ x))) →
      (∀ n ω x, (1-ρ)*(∑ j ∈ Finset.range n, x ⬝ᵥ (H j ω *ᵥ x)) ≤
        x ⬝ᵥ (informationPrefix (A ω) (fun j => D j ω) n *ᵥ x)) →
      0 < L → (∀ ω, quadraticLower L (A ω)) →
      (∀ ω, (e 0 ω ⬝ᵥ (A ω *ᵥ e 0 ω)) / L ≤ δ ^ 2 / 16) →
      (∀ n ω, informationPrefix (A ω) (fun j => vecMulVec (v j ω) (v j ω)) n *ᵥ e n ω =
        A ω *ᵥ e 0 ω + predictableSum v w n ω) →
      1 ≤ δ*√L → (∀ j, Measurable[F 0] (lam j)) → (∀ j ω, 0 ≤ lam j ω) →
      (∀ ω, Summable (fun j => (lam j ω)^s)) →
      (∀ ω, (∑' j, (lam j ω)^s) ≤ 1) →

      C*L^(-s/2) ≤ 1/2 →
      (∀ ω, (∀ n : ℕ, (n : WithTop ℕ) ≤ S ω → ‖WithLp.toLp 2 (e n ω)‖ ≤ δ/2) →
        (∀ j, lam j ω * |w (j+1) ω| ≤ δ*√L) → S ω = ⊤) →
      ∃ E : Set Ω, MeasurableSet E ∧
        (∀ ω ∈ E, S ω = ⊤ ∧ ∀ n, ‖WithLp.toLp 2 (e n ω)‖ ≤ δ/2 ∧
          leverage (information (A ω) (fun i => v i ω) n) (v n ω) ≤ matrixAbsSum (A ω)⁻¹ * B^2) ∧
        (∀ᵐ ω ∂μ, 1/2 ≤ μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω) := by
  obtain ⟨C,hC,h⟩ := Stopped.simultaneous.{u} d s Ks δ ρ hs hδ hK hδ1 hsmall
  refine ⟨C,hC,?_⟩
  intro Ω mΩ μ inst F S v z e H D A w lam B L hA hAp hDm hHp hv hem hS hB hvB hw hmean
    hnoise hD hz hdev hb hL hlow hprior hnormal hlarge hlm hl0 hsum hQ hhalf hex
  have ht := h μ F S v z e H D A w lam B L hA hAp hDm hHp hv hem hS hB hvB hw hmean
    hnoise hD hz hdev hb hL hlow hprior hnormal hlarge hlm hl0 hsum hQ
  have hwm (j) : Measurable (w (j+1)) := (hw j).mono (F.le _) le_rfl
  let E := {ω | ∃ n : ℕ, (n : WithTop ℕ) ≤ S ω ∧ δ/2 < ‖WithLp.toLp 2 (e n ω)‖}
  let G := {ω | ∃ j, δ*√L < lam j ω * |w (j+1) ω|}
  have hE : MeasurableSet E := by
    simp only [E,setOf_exists]
    apply MeasurableSet.iUnion
    intro n
    have hns : MeasurableSet {ω | (n : WithTop ℕ) ≤ S ω} := by
      cases n with
      | zero => simp
      | succ n =>
        convert ((F.le n) _ (hS n)).compl using 1
        ext ω
        simp only [mem_setOf_eq,mem_compl_iff,not_le]
        exact ⟨fun h => lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)) h,
          next_le_stopping (S ω) n⟩
    exact hns.inter (measurableSet_lt measurable_const (euclidean_norm_measurable _ (hem n)))
  have hG : MeasurableSet G := by
    simp only [G,setOf_exists]
    exact MeasurableSet.iUnion fun j => measurableSet_lt measurable_const
      (((hlm j).mono (F.le 0) le_rfl).mul (continuous_abs.measurable.comp (hwm j)))
  refine ⟨(E ∪ G)ᶜ,(hE.union hG).compl,?_,?_⟩
  · intro ω hω
    have he : ∀ n : ℕ, (n : WithTop ℕ) ≤ S ω → ‖WithLp.toLp 2 (e n ω)‖ ≤ δ/2 :=
      fun n hn => le_of_not_gt fun h' => hω (Or.inl ⟨n,hn,h'⟩)
    have hs' := hex ω he (fun j => le_of_not_gt fun h' => hω (Or.inr ⟨j,h'⟩))
    refine ⟨hs',fun n => ⟨he n (by rw [hs']; exact le_top),?_⟩⟩
    apply (rls_leverage_coordinate_bound _ _ (hAp ω) n).trans
    apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rw [coordinate_square_euclidean]
    exact pow_le_pow_left₀ (norm_nonneg _) (hvB n ω (by simp [hs'])) _
  · let one : Ω → ℝ := fun _ => 1
    have heq : (E ∪ G)ᶜ.indicator one = one - (E ∪ G).indicator one := by
      ext ω
      by_cases h' : ω ∈ E ∪ G <;> simp only [Pi.sub_apply,Set.indicator,mem_compl_iff,h',not_true_eq_false,not_false_eq_true,if_true,if_false,sub_self,sub_zero]
    change ∀ᵐ ω ∂μ, 1/2 ≤ μ[(E ∪ G)ᶜ.indicator one | F 0] ω
    rw [heq]
    have hi : Integrable one μ := integrable_const _
    filter_upwards [ht,condExp_sub hi (hi.indicator (hE.union hG)) (F 0)] with ω hx hy
    rw [hy,Pi.sub_apply,show μ[one | F 0] = one from condExp_const (F.le 0) _]
    have hu : μ[(E ∪ G).indicator one | F 0] ω ≤ 1/2 := hx.trans hhalf
    change 1/2 ≤ (1:ℝ) - _
    linarith
end TAC.FirNext
