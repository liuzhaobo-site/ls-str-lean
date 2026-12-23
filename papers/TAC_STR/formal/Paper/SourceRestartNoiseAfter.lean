import Paper.SourceRestartModel
set_option autoImplicit false
namespace GramCov.Restart
open Real Matrix MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
open scoped ProbabilityTheory ENNReal
theorem source_restart_noise_data_after {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (Mstart : ℕ) (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (r w : ℕ→Ω→ℝ) (κ s K : ℝ)
    (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
    (hmean : ∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>κ)
    (hhigh : ∀j,Mstart≤j→positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)
    (N : ℕ) (hMN : Mstart≤N) :
    let FN:=GramCov.shiftedFiltration F N
    (∀j,Measurable[FN 0] (r (N+j))) ∧
    (∀j,Measurable[FN (j+1)] (w (N+j))) ∧
    (∀j,μ[w (N+j)|FN j]=ᵐ[μ]fun _=>0) ∧
    (∀j,μ[(fun ω=>(w (N+j) ω)^2)|FN j]=ᵐ[μ]fun _=>κ) ∧
    (∀j,positiveConditionalMoment (FN j) μ (fun ω=>ENNReal.ofReal (|w (N+j) ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K) := by
  dsimp only
  refine ⟨?_,?_,fun j=>hmean (N+j),fun j=>hvar (N+j),fun j=>hhigh (N+j) (by omega)⟩
  · intro j
    simpa only [GramCov.shiftedFiltration,Nat.add_zero] using
      (hr (N+j)).mono (F.mono (Nat.zero_le N)) le_rfl
  · intro j
    simpa only [GramCov.shiftedFiltration,Nat.add_assoc] using hw (N+j)

end GramCov.Restart
