import Paper.B2JointApplication
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace GramCov.SourceWeak
open Polynomial Matrix RLS MeasureTheory Filter
open scoped BigOperators MatrixOrder ProbabilityTheory
theorem source_actual_joint_principal_probability_general_dimension (p q d : ℕ) (hp : 1≤p) (hq : 1≤q) (A B : ℝ[X])
    (hA0 : A.coeff 0=1) (hA : (A-1).natDegree≤p) (hB : B.natDegree<q)
    (T : Vec d →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (δ Mref s K σ2 : ℝ) (hδ : 0≤δ) (href : 0≤Mref) (hs : 2<s) (hK : 0≤K) (hσ : 0<σ2) :
    ∃ c : ℝ,0<c ∧ ∀ η : ℝ,0<η → ∃ E : ℝ,0≤E ∧
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℕ mΩ)
      (hTropp : ∀ a : Fin (p+q-1),NormalizedMatrixLowerBound μ
        (residueFiltration ℱ ((2*(p+q))-(p+q-1)+a.val) (p+q-1)) (d+1))
      (w : ℕ → Ω → ℝ) (hw : ∀ j,StronglyMeasurable[ℱ (j+1)] (w j))
      (hMoment : ∀ j,Paper002.positiveConditionalMoment (ℱ j) μ
        (fun ω=>ENNReal.ofReal (|w j ω|^s)) ≤ᵐ[μ] fun _=>ENNReal.ofReal K)
      (hmean : ∀ j,μ[w j | ℱ j] =ᵐ[μ] fun _=>0)
      (hvar : ∀ j,μ[fun ω=>w j ω*w j ω | ℱ j] =ᵐ[μ] fun _=>σ2)
      (R : ℤ → Ω → ℝ) (hR : ∀ j,StronglyMeasurable[ℱ 0] (R j)) (hRb : ∀ ω j,|R j ω|≤Mref)
      (e : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (he : ∀ n,StronglyMeasurable[ℱ n] (e n))
      (Y U : ℤ → Ω → ℝ)
      (hplant : ∀ ω (n : ℕ),polynomialFilter A (fun j=>Y j ω) (n:ℤ)=
        polynomialFilter B (fun j=>U j ω) (n:ℤ)+w n ω),
      ∃ good : Set Ω,MeasurableSet good ∧
        ((fun _=>1-η)≤ᵐ[μ] μ[(good.indicator (fun _=>(1:ℝ))) | ℱ 0]) ∧
        ∀ ω∈good,∀ N : ℕ,
          (∀ t∈Finset.Ico (2*(p+q)) N,‖e (t-(p+q-1)) ω‖≤δ) →
          actualJointPrincipalStatement p q d A B T (fun n=>WithLp.ofLp (e n ω))
            (fun j=>Y j ω) (fun j=>U j ω) (fun j=>R j ω) c E (2*(p+q)) N := by
  obtain ⟨c,hc,hsource⟩ := source_scalar_shifted_frozen_comparison_constants p q d A B T (2*(p+q)) (by omega) (by omega)
    δ Mref s K σ2 hδ href hs hK hσ
  refine ⟨c,hc,?_⟩
  intro η hη
  obtain ⟨E,hE,hprob⟩ := hsource η hη
  refine ⟨E,hE,?_⟩
  intro Ω mΩ μ hμ ℱ hTropp w hw hMoment hmean hvar R hR hRb e he Y U hplant
  let D:=sourceFrozenComparisonRow p q d A B T δ c R e w
  let good : Set Ω:={ω | ∀ N,(∑ t∈Finset.Ico (2*(p+q)) N,D t ω)≤E •(1:Mat (d+1))}
  have hD (t : ℕ) : Measurable (D t) := source_frozen_comparison_row_measurable p q d A B T δ c R
    (fun j=>(hR j).mono (ℱ.le 0)) e (fun j=>(he j).mono (ℱ.le j)) w
    (fun j=>(hw j).mono (ℱ.le (j+1))) t
  refine ⟨good,all_time_matrix_comparison_measurable (d+1) (2*(p+q)) D hD E,
    hprob μ ℱ hTropp w hw hMoment hmean hvar R hR hRb e he,?_⟩
  intro ω hω N hball
  have hpw (n : ℕ) : polynomialFilter A (fun j=>Y j ω) (n:ℤ)=
      polynomialFilter B (fun j=>U j ω) (n:ℤ)+natInnovationSignal (fun j=>w j ω) (n:ℤ) := by
    simpa only [nat_innovation_signal_ofNat] using hplant ω n
  apply actual_filtered_joint_statement p q d A B hA0 hA hB T (fun n=>WithLp.ofLp (e n ω))
    (fun j=>Y j ω) (fun j=>U j ω) (natInnovationSignal (fun j=>w j ω)) (fun j=>R j ω)
    hpw (2*(p+q)) N (by omega) c E
  apply le_trans ?_ (hω N)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro t ht
  exact (source_frozen_row_before_exit p q d A B T δ c R e w t ω
    (by have := (Finset.mem_Ico.mp ht).1;omega) (hball t ht)).symm

end GramCov.SourceWeak
