import Paper.StableStateMoment
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

-- main.tex449: true Gram differences have uniform s/2 moment from the original s>2 noise bound.
theorem actual_gram_difference_initial_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {b : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (w : ℕ→Ω→ℝ) (hw : ∀j,Measurable[fil (j+1)] (w j))
    (p K variance : ℝ) (hp : 1≤p) (hK : 0≤K)
    (hhigh : ∀j,positiveConditionalMoment (fil j) μ (fun ω=>ENNReal.ofReal (|w j ω|^(2*p)))≤ᵐ[μ]
      fun _=>ENNReal.ofReal K) :
    ∃C : ℝ,0≤C ∧ ∀j (r s : Fin b),positiveConditionalMoment (fil 0) μ
      (fun ω=>ENNReal.ofReal (|actualGramDifference F c w variance j ω r s|^p))≤ᵐ[μ]
      fun _=>ENNReal.ofReal C := by
  classical
  let B:=∑r,∑'a : ℕ,|((F^a)*ᵥ(F*ᵥc)) r|
  let Ku:=K*B^(2*p)
  let Kprod:=K+Ku
  let Ksq:=(K+|variance|^p)*2^p
  let Kall:=Kprod+Ksq
  let Cc:=∑r,|c r|
  let A:=2*Cc+Cc^2
  let C:=Kall*A^p
  have hKu : 0≤Ku:=by dsimp [Ku,B];positivity
  have hKprod : 0≤Kprod:=add_nonneg hK hKu
  have hKsq : 0≤Ksq:=by dsimp [Ksq];positivity
  have hKall : 0≤Kall:=add_nonneg hKprod hKsq
  have hCc : 0≤Cc:=sum_nonneg (fun _ _=>abs_nonneg _)
  have hA : 0≤A:=by dsimp [A];positivity
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro j r s
  let u:=fun i ω=>(F*ᵥGramCov.linearNoiseRun F c w j ω) i
  have hu (i : Fin b) : Measurable (u i) := by
    simp_rw [u,linear_noise_commute_input]
    exact (linear_noise_adapted fil F (F*ᵥc) w (fun j=>(hw j).stronglyMeasurable) j i).measurable.mono (fil.le j) le_rfl
  have hwp : positiveConditionalMoment (fil 0) μ (fun ω=>ENNReal.ofReal (|w j ω|^(2*p)))≤ᵐ[μ]
      fun _=>ENNReal.ofReal K :=
    positive_moment_bound_tower (fil 0) (fil j) μ (fil.mono (Nat.zero_le j)) (fil.le j) _
      (((continuous_abs.measurable.comp ((hw j).mono (fil.le (j+1)) le_rfl)).pow_const _).ennreal_ofReal)
      _ (hhigh j)
  have hup (i : Fin b) : positiveConditionalMoment (fil 0) μ
      (fun ω=>ENNReal.ofReal (|u i ω|^(2*p)))≤ᵐ[μ]fun _=>ENNReal.ofReal Ku := by
    have hh:=stable_coordinate_initial_power μ fil F (F*ᵥc)
      (GramCov.stable_matrix_impulse_summable F (F*ᵥc) hF) w hw (2*p) K (by linarith) hK hhigh j i
    simpa only [u,linear_noise_commute_input,Ku,B] using hh
  have hprod (i : Fin b) : positiveConditionalMoment (fil 0) μ
      (fun ω=>ENNReal.ofReal (|w j ω*u i ω|^p))≤ᵐ[μ]fun _=>ENNReal.ofReal Kprod :=
    initial_product_power_two_exponent (fil 0) μ (fil.le 0) (w j) (u i)
      ((hw j).mono (fil.le (j+1)) le_rfl) (hu i) p K Ku hK hKu hwp (hup i)
  have hsq : positiveConditionalMoment (fil 0) μ
      (fun ω=>ENNReal.ofReal (|w j ω^2-variance|^p))≤ᵐ[μ]fun _=>ENNReal.ofReal Ksq :=
    centered_square_initial_power (fil 0) μ (fil.le 0) (w j)
      ((hw j).mono (fil.le (j+1)) le_rfl) p K variance hp hK hwp
  let aa:=fun (i : Fin 3) (_ : Ω)=>![c r,c s,c r*c s] i
  let ff:=fun (i : Fin 3) (ω : Ω)=>![w j ω*u s ω,w j ω*u r ω,w j ω^2-variance] i
  have hfm (i : Fin 3) : Measurable (ff i) := by
    fin_cases i
    · exact ((hw j).mono (fil.le (j+1)) le_rfl).mul (hu s)
    · exact ((hw j).mono (fil.le (j+1)) le_rfl).mul (hu r)
    · exact (((hw j).mono (fil.le (j+1)) le_rfl).pow_const 2).sub_const variance
  have hfb (i : Fin 3) : positiveConditionalMoment (fil 0) μ
      (fun ω=>ENNReal.ofReal (|ff i ω|^p))≤ᵐ[μ]fun _=>ENNReal.ofReal Kall := by
    fin_cases i
    · exact (hprod s).trans (ae_of_all μ (fun _=>ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hKsq)))
    · exact (hprod r).trans (ae_of_all μ (fun _=>ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hKsq)))
    · exact hsq.trans (ae_of_all μ (fun _=>ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hKprod)))
  have hcr : |c r|≤Cc:=single_le_sum (f:=fun i : Fin b=>|c i|) (fun _ _=>abs_nonneg _) (mem_univ r)
  have hcs : |c s|≤Cc:=single_le_sum (f:=fun i : Fin b=>|c i|) (fun _ _=>abs_nonneg _) (mem_univ s)
  have ha (ω : Ω) : (∑i : Fin 3,|aa i ω|)≤A := by
    simp only [aa,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Matrix.cons_val_zero,
      Matrix.cons_val_succ,abs_mul]
    have hm:=mul_le_mul hcr hcs (abs_nonneg _) hCc
    dsimp only [A]
    nlinarith
  have hh:=GramCov.AuxiliaryScore.initial_finite_filter_power_bound (fil 0) μ (fil.le 0)
    3 aa ff p A Kall hp hA hKall (fun _=>measurable_const) hfm ha hfb
  have heq (ω : Ω) : (∑i : Fin 3,aa i ω*ff i ω)=actualGramDifference F c w variance j ω r s := by
    simp only [aa,ff,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    rw [actual_gram_difference_expansion]
    dsimp only [u]
    ring
  simpa only [heq,C] using hh

end GramCov.StableEstimates
