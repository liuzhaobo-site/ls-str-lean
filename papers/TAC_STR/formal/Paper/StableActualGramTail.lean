import Paper.StableMatrixTail
import Paper.StableStateSquareTail
import Paper.StableCovarianceIdentity
import Paper.StableLyapunovInverse
import Paper.StableTailExtension
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

-- main.tex449: the actual accumulated Gram martingale, with no target matrix-tail premise.
theorem actual_gram_martingale_frobenius_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {b : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (w : ℕ→Ω→ℝ) (hw : ∀j,Measurable[fil (j+1)] (w j))
    (p K variance ε : ℝ) (hp : 1<p) (hp2 : p≤2) (hK : 0≤K) (hε : 0<ε)
    (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|fil j]=ᵐ[μ]fun _=>variance)
    (hhigh : ∀j,positiveConditionalMoment (fil j) μ (fun ω=>ENNReal.ofReal (|w j ω|^(2*p)))≤ᵐ[μ]
      fun _=>ENNReal.ofReal K) :
    ∃C : ℝ,0≤C ∧ ∀R : ℝ,((b*b:ℕ)+1)≤R→
      μ[({ω | ∃n : ℕ,ε*n+R< ‖matrixEuclidean (∑j∈range n,actualGramDifference F c w variance j ω)‖}).indicator
        (fun _=>(1:ℝ))|fil 0]≤ᵐ[μ]fun _=>C*R^(1-p) := by
  obtain ⟨C,hC,ht⟩:=actual_gram_entry_linear_tail μ fil F c hF w hw p K variance
    (ε/((b*b:ℕ)+1)) hp hp2 hK (by positivity) hmean hvar hhigh
  refine matrix_entry_tail_to_frobenius μ fil
    (fun n ω=>∑j∈range n,actualGramDifference F c w variance j ω) ?_ p ε C hp hε hC ?_
  · intro n r s
    simpa only [Matrix.sum_apply] using Finset.measurable_sum (range n) (fun j _=>
      (actual_gram_difference_adapted fil F c w hw variance j r s).mono (fil.le (j+1)) le_rfl)
  · intro r s R hR
    simpa only [Matrix.sum_apply] using ht r s R hR

-- main.tex432–437,446–450 (A.6): true covariance series, all times, exact original exponent 1-s/2.
theorem stable_actual_centered_gram_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {b : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (w : ℕ→Ω→ℝ) (hw : ∀j,Measurable[fil (j+1)] (w j))
    (p K variance ε : ℝ) (hp : 1<p) (hp2 : p≤2) (hK : 0≤K) (hε : 0<ε)
    (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|fil j]=ᵐ[μ]fun _=>variance)
    (hhigh : ∀j,positiveConditionalMoment (fil j) μ (fun ω=>ENNReal.ofReal (|w j ω|^(2*p)))≤ᵐ[μ]
      fun _=>ENNReal.ofReal K) :
    let Q:=variance • GramCov.CanonicalNoise.impulseCovariance (fun n : ℕ=>(F^n)*ᵥc)
    let z:=fun n ω=>GramCov.linearNoiseRun F c w n ω
    ∃C : ℝ,0≤C ∧ ∀R : ℝ,1≤R→
      μ[({ω | ∃n : ℕ,ε*(R+n)< ‖matrixEuclidean (∑j∈range n,(vecMulVec (z j ω) (z j ω)-Q))‖}).indicator
        (fun _=>(1:ℝ))|fil 0]≤ᵐ[μ]fun _=>C*R^(1-p) := by
  classical
  dsimp only
  let Q:=variance • GramCov.CanonicalNoise.impulseCovariance (fun n : ℕ=>(F^n)*ᵥc)
  let z:=fun n ω=>GramCov.linearNoiseRun F c w n ω
  let X:=fun n ω=>∑j∈range n,(vecMulVec (z j ω) (z j ω)-Q)
  let D:=fun n ω=>∑j∈range n,actualGramDifference F c w variance j ω
  obtain ⟨KL,hKL,hInv⟩:=stable_lyapunov_norm_inverse F hF
  let e:=ε/(2*KL)
  have he : 0<e:=by dsimp [e];positivity
  obtain ⟨Cm,hCm,hm⟩:=actual_gram_martingale_frobenius_tail μ fil F c hF w hw p K variance e hp hp2 hK he hmean hvar hhigh
  obtain ⟨Cz,hCz,hz⟩:=stable_state_square_linear_tail μ fil F c hF w hw p K e hp hK he hhigh
  let R0:=max 1 (((b*b:ℕ)+1)/e)
  let C0:=2*(Cm*e^(1-p)+Cz)
  let Eall:=fun R : ℝ=>{ω | ∃n : ℕ,ε*(R+n)< ‖matrixEuclidean (X n ω)‖}
  have hzm (n : ℕ) (i : Fin b) : Measurable (fun ω=>z n ω i) :=
    (linear_noise_adapted fil F c w (fun j=>(hw j).stronglyMeasurable) n i).measurable.mono (fil.le n) le_rfl
  have hXm (n : ℕ) : Measurable (fun ω=>‖matrixEuclidean (X n ω)‖) := by
    apply matrix_frobenius_measurable
    intro r s
    simpa only [X,Matrix.sum_apply,Matrix.sub_apply,Matrix.vecMulVec_apply] using
      Finset.measurable_sum (range n) (fun j _=>((hzm j r).mul (hzm j s)).sub measurable_const)
  have hEa (R : ℝ) : MeasurableSet (Eall R) := by
    simp only [Eall,Set.setOf_exists]
    exact MeasurableSet.iUnion (fun n=>measurableSet_lt measurable_const (hXm n))
  have hlarge (R : ℝ) (hR : R0≤R) :
      μ[(Eall R).indicator (fun _=>(1:ℝ))|fil 0]≤ᵐ[μ]fun _=>C0*R^(1-p) := by
    have hR1 : 1≤R:=(le_max_left _ _).trans hR
    have hR0 : 0<R:=by linarith
    have hRe : ((b*b:ℕ)+1)≤e*R := by
      have hh:=(le_max_right 1 (((b*b:ℕ)+1)/e)).trans hR
      simpa only [mul_comm] using (div_le_iff₀ he).mp hh
    let Em : Set Ω:={ω | ∃n : ℕ,e*n+e*R< ‖matrixEuclidean (D n ω)‖}
    let Ez : Set Ω:={ω | ∃n : ℕ,e*(R+n)< ‖WithLp.toLp 2 (z n ω)‖^2}
    have hDm (n : ℕ) : Measurable (fun ω=>‖matrixEuclidean (D n ω)‖) := by
      apply matrix_frobenius_measurable
      intro r s
      simpa only [D,Matrix.sum_apply] using Finset.measurable_sum (range n) (fun j _=>
        (actual_gram_difference_adapted fil F c w hw variance j r s).mono (fil.le (j+1)) le_rfl)
    have hEm : MeasurableSet Em := by
      simp only [Em,Set.setOf_exists]
      exact MeasurableSet.iUnion (fun n=>measurableSet_lt measurable_const (hDm n))
    have hEz : MeasurableSet Ez := by
      simp only [Ez,Set.setOf_exists]
      exact MeasurableSet.iUnion (fun n=>measurableSet_lt measurable_const
        ((euclidean_norm_measurable _ (measurable_pi_lambda _ (hzm n))).pow_const 2))
    have hsub : Eall R⊆Em∪Ez := by
      rintro ω ⟨n,hn⟩
      by_contra hbad
      have hm' : ‖matrixEuclidean (D n ω)‖≤e*n+e*R :=
        le_of_not_gt (fun h=>hbad (Or.inl ⟨n,h⟩))
      have hz' : ‖WithLp.toLp 2 (z n ω)‖^2≤e*(R+n) :=
        le_of_not_gt (fun h=>hbad (Or.inr ⟨n,h⟩))
      have hid : X n ω-F*X n ω*Fᵀ=D n ω-vecMulVec (z n ω) (z n ω) :=
        actual_covariance_centered_gram_identity F c hF w variance n ω
      have hb:=hInv (X n ω)
      rw [hid] at hb
      have htri : ‖matrixEuclidean (D n ω-vecMulVec (z n ω) (z n ω))‖≤
          ‖matrixEuclidean (D n ω)‖+‖WithLp.toLp 2 (z n ω)‖^2 := by
        change ‖matrixEuclidean (D n ω)-matrixEuclidean (vecMulVec (z n ω) (z n ω))‖≤_
        simpa only [outer_frobenius_norm,←pow_two] using norm_sub_le
          (matrixEuclidean (D n ω)) (matrixEuclidean (vecMulVec (z n ω) (z n ω)))
      have hh:=hb.trans (mul_le_mul_of_nonneg_left htri hKL.le)
      have heq : KL*(e*(n:ℝ)+e*R+e*(R+n))=ε*(R+n) := by dsimp [e];field_simp <;> ring
      have hh2:=mul_le_mul_of_nonneg_left (add_le_add hm' hz') hKL.le
      rw [heq] at hh2
      exact hn.not_ge (hh.trans hh2)
    have hepow : (e*R)^(1-p)=e^(1-p)*R^(1-p):=Real.mul_rpow he.le hR0.le
    have hpm : μ[Em.indicator (fun _=>(1:ℝ))|fil 0]≤ᵐ[μ]fun _=>
        (Cm*e^(1-p)+Cz)*R^(1-p) := by
      have hh:=hm (e*R) hRe
      filter_upwards [hh] with ω hω
      rw [hepow] at hω
      nlinarith [Real.rpow_nonneg hR0.le (1-p),Real.rpow_nonneg he.le (1-p)]
    have hpz : μ[Ez.indicator (fun _=>(1:ℝ))|fil 0]≤ᵐ[μ]fun _=>
        (Cm*e^(1-p)+Cz)*R^(1-p) := by
      have hh:=hz R hR1
      filter_upwards [hh] with ω hω
      change (μ[Ez.indicator (fun _=>(1:ℝ))|fil 0]) ω≤Cz*R^(1-p) at hω
      exact hω.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (mul_nonneg hCm (Real.rpow_nonneg he.le (1-p))))
        (Real.rpow_nonneg hR0.le (1-p)))
    let EE : Fin 2→Set Ω:=![Em,Ez]
    have hEE (i : Fin 2) : MeasurableSet (EE i) := by fin_cases i;exact hEm;exact hEz
    have hpp (i : Fin 2) : μ[(EE i).indicator (fun _=>(1:ℝ))|fil 0]≤ᵐ[μ]fun _=>
        (Cm*e^(1-p)+Cz)*R^(1-p) := by fin_cases i;exact hpm;exact hpz
    have huu:=conditional_finite_union_bound (fil 0) μ EE hEE _ hpp
    have heE : (⋃i,EE i)=Em∪Ez := by ext ω;simp [EE,Fin.exists_fin_two]
    rw [heE] at huu
    have hmono:=condExp_mono (m:=fil 0) ((integrable_const (1:ℝ)).indicator (hEa R))
      ((integrable_const (1:ℝ)).indicator (hEm.union hEz))
      (ae_of_all μ (Set.indicator_le_indicator_of_subset hsub (fun _=>zero_le_one)))
    filter_upwards [hmono,huu] with ω hi hu
    simpa only [Fintype.card_fin,Nat.cast_ofNat,C0,mul_assoc] using hi.trans hu
  obtain ⟨C,hC,ht⟩:=extend_conditional_power_tail (fil 0) μ (fil.le 0) Eall hEa p C0 R0 hp
    (by dsimp [C0];positivity) (le_max_left _ _) hlarge
  exact ⟨C,hC,ht⟩

end GramCov.StableEstimates
