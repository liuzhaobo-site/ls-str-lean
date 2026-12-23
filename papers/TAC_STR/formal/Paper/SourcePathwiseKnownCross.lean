import Paper.SourceOriginalKnownCross
import Paper.SourceBoundedReference
set_option autoImplicit false
set_option maxHeartbeats 7000000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Paper002 Paper002.Moment
open scoped BigOperators Topology ProbabilityTheory
namespace GramCov.RecordMeasure
open GramCov.SourceWeak Paper002.Moment.BurstWindow GramCov.GlobalActual

theorem source_pathwise_known_cross_square_rate {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (fil : Filtration ℕ mΩ)
    (p q k m : ℕ) (truth : Paper002.Vec (p+(q+1))) (s₀ : Paper002.ClosedState p q)
    (D Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (cD : ℕ→ℝ)
    (hcD : Summable (fun j=>|cD j|)) (hdk : D.natDegree≤k)
    (F : GramCov.RLS.Mat m) (cn : Paper002.Vec m)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (r w : ℕ→Ω→ℝ) (v a : ℝ) (hv : 0≤v) (ha : 0<a)
    (hr : ∀j,Measurable[fil 0] (r j))
    (hw : ∀j,Measurable[fil (j+1)] (w j)) (hwL2 : ∀j,MemLp (w j) 2 μ)
    (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|fil j]=ᵐ[μ]fun _=>v)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y) :
    let qsig:=fun ω=>polynomialFilter Bc (actualInputSignal p q truth s₀ (fun j=>r j ω) (fun j=>w j ω))-
      polynomialFilter Ac (actualOutputSignal p q truth s₀ (fun j=>r j ω) (fun j=>w j ω))
    let ψd:=fun (t : ℕ) ω=>fun i : Fin (k+1)=>initialKnownWeakSignal D cD (qsig ω)
      (natInnovationSignal (fun j=>r j ω)) ((t:ℤ)-(i:ℤ))
    ∀ᵐω∂μ,∀ᶠN : ℕ in atTop,
      ‖GramCov.euclideanOperator (∑t∈Finset.range N,Matrix.vecMulVec
        (GramCov.linearNoiseRun F cn (fun j (_ : Unit)=>w j ω) t ()) (ψd t ω))‖^2≤
      ((2:ℝ)^(1/2+a))^2*(N:ℝ)^(1+2*a) := by
  let rc:=fun (b : ℕ) j=>boundedReference (b:ℝ) (r j)
  have hRm (b j : ℕ) : Measurable[fil 0] (rc b j):=
    @bounded_reference_measurable Ω (fil 0) (b:ℝ) (r j) (hr j)
  have hRb (b j : ℕ) (ω : Ω) : |rc b j ω|≤(b:ℝ):=
    bounded_reference_bound (b:ℝ) (Nat.cast_nonneg b) (r j) ω
  have hRate (b : ℕ):=source_actual_known_cross_square_rate μ fil p q k m truth s₀ D Ac Bc hAc cD hcD hdk
    F cn hF (rc b) w (b:ℝ) v a (Nat.cast_nonneg b) hv ha (hRm b) (hRb b) hw hwL2 hmean hvar
  filter_upwards [ae_all_iff.mpr hRate,href] with ω hh href
  obtain ⟨Y,hY⟩:=href
  obtain ⟨b,hb⟩:=exists_nat_ge Y
  have heq : (fun j=>boundedReference (b:ℝ) (r j) ω)=(fun j=>r j ω):=
    funext (fun j=>bounded_reference_agrees (b:ℝ) (r j) ω ((hY j).trans hb))
  simpa only [rc,heq] using hh b

end GramCov.RecordMeasure
