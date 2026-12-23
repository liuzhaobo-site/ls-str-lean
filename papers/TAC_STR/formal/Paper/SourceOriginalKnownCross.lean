import Paper.StableKnownWeakBound
import Paper.StableCrossRate
import Paper.BurstActualKnownMeasurable
import Paper.SourceCrossPrefixEnergy
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Paper002 Paper002.Moment
open scoped BigOperators Topology ProbabilityTheory
namespace GramCov.RecordMeasure
open GramCov.SourceWeak Paper002.Moment.BurstWindow

theorem source_actual_weak_negative_history (p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (s₀ : Paper002.ClosedState p q) (Ac Bc : ℝ[X]) (r w r' w' : ℕ→ℝ) (t : ℤ) (ht : t<0) :
    (polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) t=
    (polynomialFilter Bc (actualInputSignal p q truth s₀ r' w')-polynomialFilter Ac (actualOutputSignal p q truth s₀ r' w')) t := by
  simp only [Pi.sub_apply,polynomial_filter_coefficients]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj
  · obtain ⟨n,hn⟩:=Int.eq_negSucc_of_lt_zero (show t-(j:ℤ)<0 by omega)
    rw [hn]
    rfl
  · obtain ⟨n,hn⟩:=Int.eq_negSucc_of_lt_zero (show t-(j:ℤ)<0 by omega)
    rw [hn]
    rfl

theorem source_actual_known_weak_uniform {Ω : Type*} (p q k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (s₀ : Paper002.ClosedState p q) (D Ac Bc : ℝ[X]) (cD : ℕ→ℝ)
    (hcD : Summable (fun j=>|cD j|)) (hdk : D.natDegree≤k)
    (r w : ℕ→Ω→ℝ) (Y : ℝ) (hY : 0≤Y) (hr : ∀j ω,|r j ω|≤Y) :
    ∃B : ℝ,0≤B ∧ ∀ω (t : ℕ),
      ‖WithLp.toLp 2 (fun i : Fin (k+1)=>initialKnownWeakSignal D cD
        (polynomialFilter Bc (actualInputSignal p q truth s₀ (fun j=>r j ω) (fun j=>w j ω))-
          polynomialFilter Ac (actualOutputSignal p q truth s₀ (fun j=>r j ω) (fun j=>w j ω)))
        (natInnovationSignal (fun j=>r j ω)) ((t:ℤ)-(i:ℤ)))‖≤B := by
  let q0:=polynomialFilter Bc (actualInputSignal p q truth s₀ 0 0)-polynomialFilter Ac (actualOutputSignal p q truth s₀ 0 0)
  let I:=‖WithLp.toLp 2 (weakEndState q0 0 k)‖
  let S:=∑j∈Finset.range (D.natDegree+1),|D.coeff j|
  let B:=(k+1:ℕ)*(I+(Y+S*I)*(∑'j,|cD j|))
  refine ⟨B,by dsimp [B,I,S];positivity,?_⟩
  intro ω t
  let qω:=polynomialFilter Bc (actualInputSignal p q truth s₀ (fun j=>r j ω) (fun j=>w j ω))-
    polynomialFilter Ac (actualOutputSignal p q truth s₀ (fun j=>r j ω) (fun j=>w j ω))
  have hhist : weakEndState qω 0 k=weakEndState q0 0 k:=by
    funext i
    change qω (0-(i.val:ℤ)-1)=q0 (0-(i.val:ℤ)-1)
    exact source_actual_weak_negative_history p q truth s₀ Ac Bc _ _ 0 0 _ (by omega)
  have hh:=initial_known_weak_lags_uniform D cD hcD k hdk qω (natInnovationSignal (fun j=>r j ω)) Y hY
    (fun n=>by simpa only [nat_innovation_signal_ofNat] using hr n ω) t
  simpa only [hhist] using hh

theorem source_actual_known_cross_square_rate {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (fil : Filtration ℕ mΩ)
    (p q k m : ℕ) (truth : Paper002.Vec (p+(q+1))) (s₀ : Paper002.ClosedState p q)
    (D Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (cD : ℕ→ℝ)
    (hcD : Summable (fun j=>|cD j|)) (hdk : D.natDegree≤k)
    (F : GramCov.RLS.Mat m) (cn : Paper002.Vec m)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (r w : ℕ→Ω→ℝ) (Y v a : ℝ) (hY : 0≤Y) (hv : 0≤v) (ha : 0<a)
    (hr : ∀j,Measurable[fil 0] (r j)) (hrY : ∀j ω,|r j ω|≤Y)
    (hw : ∀j,Measurable[fil (j+1)] (w j)) (hwL2 : ∀j,MemLp (w j) 2 μ)
    (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|fil j]=ᵐ[μ]fun _=>v) :
    let qsig:=fun ω=>polynomialFilter Bc (actualInputSignal p q truth s₀ (fun j=>r j ω) (fun j=>w j ω))-
      polynomialFilter Ac (actualOutputSignal p q truth s₀ (fun j=>r j ω) (fun j=>w j ω))
    let ψd:=fun (t : ℕ) ω=>fun i : Fin (k+1)=>initialKnownWeakSignal D cD (qsig ω)
      (natInnovationSignal (fun j=>r j ω)) ((t:ℤ)-(i:ℤ))
    ∀ᵐω∂μ,∀ᶠN : ℕ in atTop,
      ‖GramCov.euclideanOperator (∑t∈Finset.range N,Matrix.vecMulVec
        (GramCov.linearNoiseRun F cn (fun j (_ : Unit)=>w j ω) t ()) (ψd t ω))‖^2≤
      ((2:ℝ)^(1/2+a))^2*(N:ℝ)^(1+2*a) := by
  dsimp only
  let qsig:=fun ω=>polynomialFilter Bc (actualInputSignal p q truth s₀ (fun j=>r j ω) (fun j=>w j ω))-
    polynomialFilter Ac (actualOutputSignal p q truth s₀ (fun j=>r j ω) (fun j=>w j ω))
  let ψd:=fun (t : ℕ) ω=>fun i : Fin (k+1)=>initialKnownWeakSignal D cD (qsig ω)
    (natInnovationSignal (fun j=>r j ω)) ((t:ℤ)-(i:ℤ))
  obtain ⟨B,hB,hbound⟩:=source_actual_known_weak_uniform p q k truth s₀ D Ac Bc cD hcD hdk r w Y hY hrY
  have hψm (t : ℕ) : Measurable[fil 0] (ψd t):=by
    simpa only [Nat.zero_add,Nat.cast_zero,zero_add] using
      source_actual_known_weak_lags_measurable fil p q k truth (fun _=>s₀) measurable_const r w hr hw D Ac Bc hAc cD 0 t
  have hh:=GramCov.StableEstimates.stable_cross_almost_sure_prefix_rate μ fil F cn hF w ψd v B a hv ha
    (fun j=>(hw j).stronglyMeasurable) hwL2 hmean hvar
    (fun j i=>((measurable_pi_apply i).comp (hψm j)).stronglyMeasurable) (fun j ω=>hbound ω j)
  filter_upwards [hh] with ω hh
  filter_upwards [hh] with N hN
  let A:=∑t∈Finset.range N,Matrix.vecMulVec (GramCov.linearNoiseRun F cn w t ω) (ψd t ω)
  have he : ‖GramCov.euclideanOperator A‖^2≤‖GramCov.StableEstimates.matrixEuclidean A‖^2:=by
    rw [GramCov.StableEstimates.matrix_euclidean_square]
    exact real_operator_square_le_frobenius A
  have hN':=pow_le_pow_left₀ (norm_nonneg _) (hN N le_rfl) 2
  have hp : ((N:ℝ)^(1/2+a))^2=(N:ℝ)^(1+2*a):=by
    rw [←Real.rpow_two,←Real.rpow_mul (Nat.cast_nonneg N)]
    congr 1
    ring
  rw [mul_pow,hp] at hN'
  have hpath (t : ℕ) : GramCov.linearNoiseRun F cn (fun j (_ : Unit)=>w j ω) t ()=GramCov.linearNoiseRun F cn w t ω:=by
    induction t with
    | zero=>rfl
    | succ t ih=>simpa only [GramCov.linearNoiseRun,ih]
  simp_rw [hpath]
  exact he.trans hN'

end GramCov.RecordMeasure
