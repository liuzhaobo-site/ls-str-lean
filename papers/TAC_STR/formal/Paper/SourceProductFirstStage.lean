import Paper.SourceFiniteBurstDataHistory
import Paper.SourcePrefixKeptNoise
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace GramCov.GlobalActual
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy Paper002.Moment.BurstWindow
open scoped BigOperators ProbabilityTheory ENNReal
attribute [local instance] sign_path_probability

-- main.tex350–366: clock0 replacement preserves all seven original data tests on the actual known prefix/ref cell.
theorem source_zero_clock_burst_data_agrees {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (p q m k : ℕ)
    (truth : Paper002.Vec (p+(q+1))) (P : GramCov.RLS.Mat (m+(k+1)))
    (Γ : Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ)
    (Ac Bc : ℝ[X]) (Tfilter : Fin m→ℝ[X]) (cP : Fin m→ℕ→ℝ)
    (A : GramCov.RLS.Mat m) (cnoise : GramCov.RLS.Vec m) (s_init : Paper002.ClosedState p q)
    (r w : ℕ→Ω→ℝ) (s : ℝ) (a b : ℕ)
    (ξ : ℕ→(Ω×(ℕ→ℝ))→Paper002.Vec m) (Cξ : (Ω×(ℕ→ℝ))→ℝ) (ρ γ : ℝ)
    (Zprior : Matrix (Fin m) (Fin (k+1)) ℝ) (clower Cupper ε : ℝ) (n : ℕ) (z : Ω×(ℕ→ℝ))
    (hkeep : z.1∈sourceMomentPrefixKeep μ F w s b (n+(p+(q+1))))
    (href : ∀j,|r j z.1|≤(a:ℝ)) :
    sourceBurstData p q m k truth P Γ Ac Bc Tfilter cP A cnoise s_init
      (fun j z=>boundedReference (a:ℝ) (r j) z.1)
      (continuedNoise μ F w s 0 (ENNReal.ofReal (b:ℝ))) ξ Cξ ρ γ Zprior clower Cupper ε n z↔
    sourceBurstData p q m k truth P Γ Ac Bc Tfilter cP A cnoise s_init
      (fun j z=>r j z.1) (fun j z=>w j z.1) ξ Cξ ρ γ Zprior clower Cupper ε n z := by
  rcases z with ⟨ω,sign⟩
  let z : Ω×(ℕ→ℝ):=(ω,sign)
  have hh:=source_continued_zero_clock_prefix_agrees μ F r w s a b (n+(p+(q+1))) p q truth s_init z.1 z.2 hkeep href
  have hrEq : ∀j≤n+(p+(q+1)),boundedReference (a:ℝ) (r j) z.1=r j z.1:=
    fun j _=>bounded_reference_agrees (a:ℝ) (r j) z.1 (href j)
  have hwEq : ∀j≤n+(p+(q+1)),continuedNoise μ F w s 0 (ENNReal.ofReal (b:ℝ)) j z=w j z.1:=hh.1
  have hres:=source_burst_data_finite_history (Ω:=Ω×(ℕ→ℝ)) p q m k truth P Γ Ac Bc Tfilter cP A cnoise s_init
    (fun j (z : Ω×(ℕ→ℝ))=>boundedReference (a:ℝ) (r j) z.1) (fun j (z : Ω×(ℕ→ℝ))=>r j z.1)
    (continuedNoise μ F w s 0 (ENNReal.ofReal (b:ℝ))) (fun j (z : Ω×(ℕ→ℝ))=>w j z.1) ξ Cξ ρ γ Zprior clower Cupper ε n z hrEq hwEq
  exact hres

-- No localization cell is assumed known: only the original G event is lifted by the first projection.
theorem source_product_first_stage_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (σ : ℝ)
    (A G : Set Ω) (n N : ℕ) (hG : MeasurableSet[F N] G) (a : ℝ)
    (hprob : ∀ᵐω∂μ,ω∈A→a≤μ[G.indicator (fun _=>(1:ℝ))|F n] ω) :
    MeasurableSet[productFiltration F signFiltration N] (Prod.fst ⁻¹' G) ∧
      ∀ᵐz∂μ.prod (signPathMeasure σ),z.1∈A→a≤
        (μ.prod (signPathMeasure σ))[(Prod.fst ⁻¹' G).indicator (fun _=>(1:ℝ))|
          productFiltration F signFiltration n] z := by
  refine ⟨hG.preimage measurable_fst,?_⟩
  have hGa : MeasurableSet[mΩ] G:=(F.le N) _ hG
  have hce:=Paper002.condExp_prod_fst (F n) (signFiltration n) μ (signPathMeasure σ)
    (F.le n) (signFiltration.le n) (G.indicator (fun _=>(1:ℝ))) ((integrable_const 1).indicator hGa)
  have hlift : ∀ᵐz∂μ.prod (signPathMeasure σ),z.1∈A→a≤μ[G.indicator (fun _=>(1:ℝ))|F n] z.1:=
    measurePreserving_fst.quasiMeasurePreserving.ae hprob
  filter_upwards [hce,hlift] with z hce hh hz
  have he : (μ.prod (signPathMeasure σ))[(Prod.fst ⁻¹' G).indicator (fun _=>(1:ℝ))|
      productFiltration F signFiltration n] z=μ[G.indicator (fun _=>(1:ℝ))|F n] z.1:=by
    simpa only [productFiltration,Set.indicator_comp_right] using hce
  rw [he]
  exact hh hz

-- The actual G produced by the countable factory supplies the same seven tests for the zero-clock auxiliary process.
theorem source_product_actual_good_data {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (p q m k : ℕ)
    (truth : Paper002.Vec (p+(q+1))) (P : GramCov.RLS.Mat (m+(k+1)))
    (Γ : Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ)
    (Ac Bc : ℝ[X]) (Tfilter : Fin m→ℝ[X]) (cP : Fin m→ℕ→ℝ)
    (A : GramCov.RLS.Mat m) (cnoise : GramCov.RLS.Vec m) (s_init : Paper002.ClosedState p q)
    (r w : ℕ→Ω→ℝ) (s : ℝ) (a b : ℕ) (rawG eligible : Set Ω)
    (χ : ℕ→Paper002.Vec m) (C ρ γ : ℝ)
    (Zprior : Matrix (Fin m) (Fin (k+1)) ℝ) (clower Cupper ε : ℝ) (n : ℕ) :
    let Gbase:=rawG∩(eligible∩
      ({ω | sourceBurstData p q m k truth P Γ Ac Bc Tfilter cP A cnoise s_init r w
        (fun t _=>χ t) (fun _=>C) ρ γ Zprior clower Cupper ε n ω}∩
      (sourceMomentPrefixKeep μ F w s b (n+(p+(q+1)))∩{ω | ∀j,|r j ω|≤(a:ℝ)})))
    ∀z∈Prod.fst ⁻¹' Gbase,
      sourceBurstData p q m k truth P Γ Ac Bc Tfilter cP A cnoise s_init
        (fun j z=>boundedReference (a:ℝ) (r j) z.1)
        (continuedNoise μ F w s 0 (ENNReal.ofReal (b:ℝ)))
        (fun t _=>χ t) (fun _=>C) ρ γ Zprior clower Cupper ε n z := by
  intro Gbase z hz
  have hd:=hz.2.2.1
  have hkeep:=hz.2.2.2.1
  have href:=hz.2.2.2.2
  apply (source_zero_clock_burst_data_agrees μ F p q m k truth P Γ Ac Bc Tfilter cP A cnoise s_init
    r w s a b (fun t _=>χ t) (fun _=>C) ρ γ Zprior clower Cupper ε n z hkeep href).2
  exact hd


-- The same actual lifted stage also preserves the large-input inequality needed by the terminal clock.
theorem source_product_actual_good_entry_data {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (p q m k : ℕ)
    (truth : Paper002.Vec (p+(q+1))) (P : GramCov.RLS.Mat (m+(k+1)))
    (Γ : Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ)
    (Ac Bc : ℝ[X]) (Tfilter : Fin m→ℝ[X]) (cP : Fin m→ℕ→ℝ)
    (A : GramCov.RLS.Mat m) (cnoise : GramCov.RLS.Vec m) (s_init : Paper002.ClosedState p q)
    (r w : ℕ→Ω→ℝ) (s : ℝ) (a b : ℕ) (rawG : Set Ω)
    (χ : ℕ→Paper002.Vec m) (C ρ γ γ₁ : ℝ)
    (Zprior : Matrix (Fin m) (Fin (k+1)) ℝ) (clower Cupper ε : ℝ) (n : ℕ) :
    let Gbase:=rawG∩(sourceBurstEligible p q truth s_init r w γ₁ n∩
      ({ω | sourceBurstData p q m k truth P Γ Ac Bc Tfilter cP A cnoise s_init r w
        (fun t _=>χ t) (fun _=>C) ρ γ Zprior clower Cupper ε n ω}∩
      (sourceMomentPrefixKeep μ F w s b (n+(p+(q+1)))∩{ω | ∀j,|r j ω|≤(a:ℝ)})))
    ∀z∈Prod.fst ⁻¹' Gbase,
      (n:ℝ)^γ₁≤(Paper002.closedInput p q
        (Paper002.closedRun p q truth s_init (fun j=>boundedReference (a:ℝ) (r j) z.1)
          (fun j=>continuedNoise μ F w s 0 (ENNReal.ofReal (b:ℝ)) j z) n)
        (boundedReference (a:ℝ) (r n) z.1))^2 ∧
      sourceBurstData p q m k truth P Γ Ac Bc Tfilter cP A cnoise s_init
        (fun j z=>boundedReference (a:ℝ) (r j) z.1)
        (continuedNoise μ F w s 0 (ENNReal.ofReal (b:ℝ)))
        (fun t _=>χ t) (fun _=>C) ρ γ Zprior clower Cupper ε n z := by
  intro Gbase z hz
  have hkeep:=hz.2.2.2.1
  have href:=hz.2.2.2.2
  have hh:=source_continued_zero_clock_prefix_agrees μ F r w s a b (n+(p+(q+1))) p q truth s_init z.1 z.2 hkeep href
  have hlarge:=(hz.2.1).2
  refine ⟨?_,?_⟩
  · change (n:ℝ)^γ₁≤(Paper002.closedInput p q
      (Paper002.closedRun p q truth s_init (fun j=>boundedReference (a:ℝ) (r j) z.1)
        (fun j=>continuedNoise μ F w s 0 (ENNReal.ofReal (b:ℝ)) j (z.1,z.2)) n)
      (boundedReference (a:ℝ) (r n) z.1))^2
    rw [hh.2 n (by omega),bounded_reference_agrees (a:ℝ) (r n) z.1 (href n)]
    exact hlarge
  · exact source_product_actual_good_data μ F p q m k truth P Γ Ac Bc Tfilter cP A cnoise s_init r w s a b rawG
      (sourceBurstEligible p q truth s_init r w γ₁ n) χ C ρ γ Zprior clower Cupper ε n z hz

end GramCov.GlobalActual
