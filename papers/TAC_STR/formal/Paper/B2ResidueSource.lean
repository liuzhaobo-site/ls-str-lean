import Paper.B2ResidueUnion

set_option autoImplicit false
open Real Polynomial MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ProbabilityTheory MatrixOrder BigOperators ENNReal
namespace GramCov.SourceWeak
open RLS

noncomputable def sourceFrozenComparisonRow {Ω : Type*} (p q d : ℕ) (A B : ℝ[X])
    (T : (Fin d → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (δ c : ℝ)
    (R : ℤ → Ω → ℝ) (e : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (w : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : Mat (d+1) :=
  let b := p+q-1
  let f := WithLp.ofLp (boundedErrorExtension δ (e (t-b) ω))
  let m := frozenComparisonReference p q d A B T (fun j => R j ω) (t:ℤ)
  let C := frozenComparisonNoise p q d A B T f
  let v := predictiveAugmentationMatrix d f*ᵥm
  let F := predictiveAugmentationMatrix d f*C
  let W : Vec b := fun i => w (t-b+i.val) ω
  let x := Fin.cons (-(f ⬝ᵥ(m+C*ᵥW))) (m+C*ᵥW)
  c • (vecMulVec v v+F*Fᵀ)-vecMulVec x x

theorem augmented_comparison_row_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (d b : ℕ) (f m : Ω → Vec d) (C : Ω → Matrix (Fin d) (Fin b) ℝ)
    (W : Ω → Vec b) (c : ℝ)
    (hf : ∀ i,Measurable (fun ω => f ω i)) (hm : ∀ i,Measurable (fun ω => m ω i))
    (hC : ∀ i j,Measurable (fun ω => C ω i j)) (hW : ∀ i,Measurable (fun ω => W ω i)) :
    Measurable (fun ω =>
      let v := predictiveAugmentationMatrix d (f ω)*ᵥm ω
      let F := predictiveAugmentationMatrix d (f ω)*C ω
      let x := Fin.cons (-(f ω ⬝ᵥ(m ω+C ω*ᵥW ω))) (m ω+C ω*ᵥW ω)
      c • (vecMulVec v v+F*Fᵀ)-vecMulVec x x) := by
  have hpred (i : Fin (d+1)) (j : Fin d) : Measurable (fun ω => predictiveAugmentationMatrix d (f ω) i j) := by
    refine Fin.cases ?_ (fun k => ?_) i
    · exact (hf j).neg
    · exact measurable_const
  have hv (i : Fin (d+1)) : Measurable (fun ω => (predictiveAugmentationMatrix d (f ω)*ᵥm ω) i) := by
    change Measurable (fun ω => ∑ j,predictiveAugmentationMatrix d (f ω) i j*m ω j)
    exact Finset.measurable_fun_sum Finset.univ fun j _ => (hpred i j).mul (hm j)
  have hF (i : Fin (d+1)) (j : Fin b) : Measurable (fun ω => (predictiveAugmentationMatrix d (f ω)*C ω) i j) := by
    change Measurable (fun ω => ∑ k,predictiveAugmentationMatrix d (f ω) i k*C ω k j)
    exact Finset.measurable_fun_sum Finset.univ fun k _ => (hpred i k).mul (hC k j)
  have hx (i : Fin d) : Measurable (fun ω => (m ω+C ω*ᵥW ω) i) := by
    exact (hm i).add (Finset.measurable_fun_sum Finset.univ fun j _ => (hC i j).mul (hW j))
  have haug (i : Fin (d+1)) : Measurable (fun ω =>
      (Fin.cons (-(f ω ⬝ᵥ(m ω+C ω*ᵥW ω))) (m ω+C ω*ᵥW ω) : Fin (d+1) → ℝ) i) := by
    refine Fin.cases ?_ (fun j => hx j) i
    exact (Finset.measurable_fun_sum Finset.univ fun j _ => (hf j).mul (hx j)).neg
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  change Measurable (fun ω => c*((predictiveAugmentationMatrix d (f ω)*ᵥm ω) i*
    (predictiveAugmentationMatrix d (f ω)*ᵥm ω) j+
    ∑ k,(predictiveAugmentationMatrix d (f ω)*C ω) i k*(predictiveAugmentationMatrix d (f ω)*C ω) j k)-
    (Fin.cons (-(f ω ⬝ᵥ(m ω+C ω*ᵥW ω))) (m ω+C ω*ᵥW ω) : Fin (d+1) → ℝ) i*
    (Fin.cons (-(f ω ⬝ᵥ(m ω+C ω*ᵥW ω))) (m ω+C ω*ᵥW ω) : Fin (d+1) → ℝ) j)
  exact (((hv i).mul (hv j)).add (Finset.measurable_fun_sum Finset.univ fun k _ =>
    (hF i k).mul (hF j k))).const_mul c |>.sub ((haug i).mul (haug j))

theorem source_frozen_comparison_row_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (p q d : ℕ) (A B : ℝ[X]) (T : (Fin d → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (δ c : ℝ) (R : ℤ → Ω → ℝ) (hR : ∀ j,StronglyMeasurable (R j))
    (e : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (he : ∀ j,StronglyMeasurable (e j))
    (w : ℕ → Ω → ℝ) (hw : ∀ j,StronglyMeasurable (w j)) (t : ℕ) :
    Measurable (sourceFrozenComparisonRow p q d A B T δ c R e w t) := by
  let Γ := ((signedParameterEquiv p q).toLinearMap.comp T).toMatrix'
  let TE : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)) :=
    T.comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap
  let f := fun ω => WithLp.ofLp (boundedErrorExtension δ (e (t-(p+q-1)) ω))
  let m := fun ω => frozenComparisonReference p q d A B T (fun j => R j ω) (t:ℤ)
  let C := fun ω => frozenComparisonNoise p q d A B T (f ω)
  let W := fun ω (i : Fin (p+q-1)) => w (t-(p+q-1)+i.val) ω
  have hfe := bounded_error_extension_predictable mΩ δ (e (t-(p+q-1))) (he _)
  apply augmented_comparison_row_measurable d (p+q-1) f m C W c
  · intro i
    exact ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp_stronglyMeasurable hfe).measurable
  · intro i
    exact (coordinate_reference_initially_known mΩ p q Γ A B R hR (t:ℤ) i).measurable
  · intro i j
    exact (actual_frozen_noise_predictable mΩ (p+q-1) p q Γ A B TE
      (fun ω => boundedErrorExtension δ (e (t-(p+q-1)) ω)) hfe i j).measurable
  · intro i
    exact (hw _).measurable


theorem source_scalar_shifted_frozen_comparison_constants (p q d : ℕ) (A B : ℝ[X])
    (T : (Fin d → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (edge : ℕ)
    (hb : 0<p+q-1) (hbedge : p+q-1≤edge)
    (δ Mref s K σ2 : ℝ) (hδ : 0≤δ) (href : 0≤Mref) (hs : 2<s) (hK : 0≤K) (hσ : 0<σ2) :
    ∃ c : ℝ,0<c ∧ ∀ η : ℝ,0<η → ∃ E : ℝ,0≤E ∧
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℕ mΩ)
      (hTropp : ∀ a : Fin (p+q-1),NormalizedMatrixLowerBound μ (residueFiltration ℱ (edge-(p+q-1)+a.val) (p+q-1)) (d+1))
      (w : ℕ → Ω → ℝ) (hw : ∀ j,StronglyMeasurable[ℱ (j+1)] (w j))
      (hMoment : ∀ j,Paper002.positiveConditionalMoment (ℱ j) μ
        (fun ω => ENNReal.ofReal (|w j ω|^s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K)
      (hmean : ∀ j,μ[w j | ℱ j] =ᵐ[μ] fun _ => 0)
      (hvar : ∀ j,μ[fun ω => w j ω*w j ω | ℱ j] =ᵐ[μ] fun _ => σ2)
      (R : ℤ → Ω → ℝ) (hR : ∀ j : ℤ,StronglyMeasurable[ℱ 0] (R j))
      (hRb : ∀ ω j,|R j ω|≤Mref)
      (e : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (he : ∀ n,StronglyMeasurable[ℱ n] (e n)),
      (fun _ => 1-η)≤ᵐ[μ] μ[({ω | ∀ N,
        (∑ t∈Finset.Ico edge N,sourceFrozenComparisonRow p q d A B T δ c R e w t ω)≤
          E • (1:Mat (d+1))}.indicator (fun _ => (1:ℝ)))|ℱ 0] := by
  let b := p+q-1
  let offset := edge-b
  obtain ⟨c,hc,hcomp⟩ := source_scalar_frozen_augmented_comparison_constants p q d A B T δ Mref s K σ2 hδ href hs hK hσ
  refine ⟨c,hc,?_⟩
  intro η hη
  have hbR : 0<(b:ℝ) := by exact_mod_cast hb
  obtain ⟨E,hE,hprob⟩ := hcomp (η/(b:ℝ)) (div_pos hη hbR)
  refine ⟨(b:ℝ)*E,mul_nonneg hbR.le hE,?_⟩
  intro Ω mΩ μ hμ ℱ hTropp w hw hMoment hmean hvar R hR hRb e he
  have hD (t : ℕ) : Measurable (sourceFrozenComparisonRow p q d A B T δ c R e w t) :=
    source_frozen_comparison_row_measurable p q d A B T δ c R
      (fun j => (hR j).mono (ℱ.le 0)) e (fun n => (he n).mono (ℱ.le n)) w
      (fun n => (hw n).mono (ℱ.le (n+1))) t
  have hedgeeq : b+offset=edge := by dsimp [offset,b];omega
  rw [← hedgeeq]
  apply conditional_shifted_residue_matrix_assembly μ (ℱ 0) (ℱ.le 0)
    (sourceFrozenComparisonRow p q d A B T δ c R e w) hD b offset hb E η
  intro a
  have hp := hprob μ ℱ (offset+a.val) (hTropp a) w hw hMoment hmean hvar R hR hRb e he
  have hidx (j : ℕ) : a.val+(j+1)*(p+q-1)+offset-(p+q-1)=offset+a.val+j*(p+q-1) := by
    have ht : a.val+(j+1)*(p+q-1)+offset=(offset+a.val+j*(p+q-1))+(p+q-1) := by ring
    rw [ht,Nat.add_sub_cancel]
  have htime (j : ℕ) : a.val+(j+1)*(p+q-1)+offset=(offset+a.val)+(j+1)*(p+q-1) := by ring
  have hidx2 (j : ℕ) : offset+a.val+(j+1)*(p+q-1)-(p+q-1)=offset+a.val+j*(p+q-1) := by
    have ht : offset+a.val+(j+1)*(p+q-1)=(offset+a.val+j*(p+q-1))+(p+q-1) := by ring
    rw [ht,Nat.add_sub_cancel]
  dsimp only [sourceInnovationBlock] at hp
  simpa only [b,sourceFrozenComparisonRow,sourceInnovationBlock,hidx,htime,hidx2,Finset.sum_sub_distrib,
    Finset.smul_sum] using hp

theorem source_scalar_original_edge_comparison_constants (p q : ℕ) (hp : 1≤p) (hq : 1≤q) (A B : ℝ[X])
    (T : (Fin (p+q) → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (δ Mref s K σ2 : ℝ) (hδ : 0≤δ) (href : 0≤Mref) (hs : 2<s) (hK : 0≤K) (hσ : 0<σ2) :
    ∃ c : ℝ,0<c ∧ ∀ η : ℝ,0<η → ∃ E : ℝ,0≤E ∧
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℕ mΩ)
      (hTropp : ∀ a : Fin (p+q-1),NormalizedMatrixLowerBound μ (residueFiltration ℱ ((2*(p+q))-(p+q-1)+a.val) (p+q-1)) ((p+q)+1))
      (w : ℕ → Ω → ℝ) (hw : ∀ j,StronglyMeasurable[ℱ (j+1)] (w j))
      (hMoment : ∀ j,Paper002.positiveConditionalMoment (ℱ j) μ
        (fun ω => ENNReal.ofReal (|w j ω|^s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K)
      (hmean : ∀ j,μ[w j | ℱ j] =ᵐ[μ] fun _ => 0)
      (hvar : ∀ j,μ[fun ω => w j ω*w j ω | ℱ j] =ᵐ[μ] fun _ => σ2)
      (R : ℤ → Ω → ℝ) (hR : ∀ j : ℤ,StronglyMeasurable[ℱ 0] (R j))
      (hRb : ∀ ω j,|R j ω|≤Mref)
      (e : ℕ → Ω → EuclideanSpace ℝ (Fin (p+q))) (he : ∀ n,StronglyMeasurable[ℱ n] (e n)),
      (fun _ => 1-η)≤ᵐ[μ] μ[({ω | ∀ N,
        (∑ t∈Finset.Ico (2*(p+q)) N,sourceFrozenComparisonRow p q (p+q) A B T δ c R e w t ω)≤
          E • (1:Mat ((p+q)+1))}.indicator (fun _ => (1:ℝ)))|ℱ 0]  := by
  exact source_scalar_shifted_frozen_comparison_constants p q (p+q) A B T (2*(p+q))
    (by omega) (by omega) δ Mref s K σ2 hδ href hs hK hσ

end GramCov.SourceWeak
