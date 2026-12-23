import Paper.StableActualGramTail
import Paper.StableNoiseSquareTail
import Paper.StableCrossTail
import Paper.StableGramLower
import LegacyPaper002.NoiseReplacement
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

-- main.tex438–441 (A.7): a single measurable event controls all three actual quantities at every time.
theorem stable_actual_simultaneous_bounds {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (fil : Filtration ℕ mΩ)
    {b d : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (w : ℕ→Ω→ℝ) (v : ℕ→Ω→GramCov.RLS.Vec d)
    (hw : ∀j,Measurable[fil (j+1)] (w j))
    (hv : ∀j i,StronglyMeasurable[fil 0] (fun ω=>v j ω i))
    (p K variance Y η : ℝ) (hp : 1<p) (hp2 : p≤2) (hK : 0≤K)
    (hvariance : 0<variance) (hη : 0<η) (hY : ∀j ω,‖WithLp.toLp 2 (v j ω)‖≤Y)
    (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|fil j]=ᵐ[μ]fun _=>variance)
    (hhigh : ∀j,positiveConditionalMoment (fil j) μ (fun ω=>ENNReal.ofReal (|w j ω|^(2*p)))≤ᵐ[μ]
      fun _=>ENNReal.ofReal K)
    (hQ : (variance • GramCov.CanonicalNoise.impulseCovariance (fun n : ℕ=>(F^n)*ᵥc)).PosDef) :
    ∃cG Cnoise Ccross Ctail : ℝ,0<cG ∧ 0<Cnoise ∧ 0≤Ccross ∧ 0≤Ctail ∧
      ∀R : ℝ,1≤R→∃G : Set Ω,MeasurableSet G ∧
        ((fun _=>1-3*(Ccross/R+Ctail*R^(1-p)))≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|fil 0]) ∧
        ∀ω∈G,∀n : ℕ,
          ‖matrixEuclidean (∑j∈range n,vecMulVec (GramCov.linearNoiseRun F c w j ω) (v j ω))‖≤η*n+R ∧
          (∀x : GramCov.RLS.Vec b,cG*(n-R)*‖WithLp.toLp 2 x‖^2≤
            x⬝ᵥ((∑j∈range n,vecMulVec (GramCov.linearNoiseRun F c w j ω)
              (GramCov.linearNoiseRun F c w j ω))*ᵥx)) ∧
          (∑j∈range n,w j ω^2)≤Cnoise*(n+R) := by
  classical
  let Q:=variance • GramCov.CanonicalNoise.impulseCovariance (fun n : ℕ=>(F^n)*ᵥc)
  let z:=fun n ω=>GramCov.linearNoiseRun F c w n ω
  obtain ⟨κ,hκ,hQlo⟩:=positive_covariance_uniform_lower Q hQ
  have hκ2 : 0<κ/2:=by positivity
  obtain ⟨Cg,hCg,hg⟩:=stable_actual_centered_gram_tail μ fil F c hF w hw p K variance (κ/2)
    hp hp2 hK hκ2 hmean hvar hhigh
  obtain ⟨Cn,hCn,hn⟩:=actual_noise_square_linear_tail μ fil w hw p K variance 1
    hp hp2 hK zero_lt_one hvar hhigh
  have hwL2 (j : ℕ) : MemLp (w j) 2 μ:=
    (memLp_of_positive_power_bound (fil j) μ (fil.le j) (w j)
      ((hw j).mono (fil.le (j+1)) le_rfl) (2*p) K (by linarith) (hhigh j)).mono_exponent (by
      simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (show (2:ℝ)≤2*p by linarith))
  let Ccross:=(2+4/η^2)*(4*variance*(∑'a : ℕ,‖WithLp.toLp 2 ((F^a)*ᵥc)‖)^2*Y^2)
  let Cnoise:=max (variance+1) 1
  have hCcross : 0≤Ccross:=by dsimp [Ccross];positivity
  have hCnoise : 0<Cnoise:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨κ/2,Cnoise,Ccross,Cg+Cn,hκ2,hCnoise,hCcross,add_nonneg hCg hCn,?_⟩
  intro R hR
  let Ec : Set Ω:={ω | ∃n : ℕ,η*n+R< ‖matrixEuclidean (∑j∈range n,vecMulVec (z j ω) (v j ω))‖}
  let Eg : Set Ω:={ω | ∃n : ℕ,(κ/2)*(R+n)< ‖matrixEuclidean (∑j∈range n,(vecMulVec (z j ω) (z j ω)-Q))‖}
  let En : Set Ω:={ω | ∃n : ℕ,(n:ℝ)+R< |∑j∈range n,(w j ω^2-variance)|}
  have hzc (j : ℕ) (i : Fin b) : Measurable (fun ω=>z j ω i):=
    (linear_noise_adapted fil F c w (fun j=>(hw j).stronglyMeasurable) j i).measurable.mono (fil.le j) le_rfl
  have hEc : MeasurableSet Ec := by
    simp only [Ec,Set.setOf_exists]
    exact MeasurableSet.iUnion (fun n=>measurableSet_lt measurable_const
      (actual_cross_norm_measurable F c w v (fun j=>(hw j).stronglyMeasurable.mono (fil.le (j+1)))
        (fun j i=>(hv j i).mono (fil.le 0)) n))
  have hEg : MeasurableSet Eg := by
    simp only [Eg,Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro n
    apply measurableSet_lt measurable_const
    apply matrix_frobenius_measurable
    intro r s
    simpa only [Matrix.sum_apply,Matrix.sub_apply,Matrix.vecMulVec_apply] using
      Finset.measurable_sum (range n) (fun j _=>((hzc j r).mul (hzc j s)).sub measurable_const)
  have hEn : MeasurableSet En := by
    simp only [En,Set.setOf_exists]
    exact MeasurableSet.iUnion (fun n=>measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (Finset.measurable_sum (range n) (fun j _=>
        (((hw j).mono (fil.le (j+1)) le_rfl).pow_const 2).sub_const variance))))
  let B:=Ccross/R+(Cg+Cn)*R^(1-p)
  have hc:=stable_cross_linear_crossing μ fil F c hF w v variance Y η hvariance.le hη
    (fun j=>(hw j).stronglyMeasurable) hwL2 hmean hvar hv hY R hR
  have hpc : μ[Ec.indicator (fun _=>(1:ℝ))|fil 0]≤ᵐ[μ]fun _=>B := by
    filter_upwards [hc] with ω hc
    exact hc.trans (le_add_of_nonneg_right (mul_nonneg (add_nonneg hCg hCn) (Real.rpow_nonneg (by linarith) _)))
  have hpg : μ[Eg.indicator (fun _=>(1:ℝ))|fil 0]≤ᵐ[μ]fun _=>B := by
    filter_upwards [hg R hR] with ω hg
    change (μ[Eg.indicator (fun _=>(1:ℝ))|fil 0]) ω≤Cg*R^(1-p) at hg
    exact hg.trans (by
      dsimp [B]
      nlinarith [div_nonneg hCcross (show 0≤R by linarith),
        mul_nonneg hCn (Real.rpow_nonneg (by linarith : 0≤R) (1-p))])
  have hpn : μ[En.indicator (fun _=>(1:ℝ))|fil 0]≤ᵐ[μ]fun _=>B := by
    filter_upwards [hn R hR] with ω hn
    have hn' : (μ[En.indicator (fun _=>(1:ℝ))|fil 0]) ω≤Cn*R^(1-p) := by
      simpa only [one_mul] using hn
    exact hn'.trans (by
      dsimp [B]
      nlinarith [div_nonneg hCcross (show 0≤R by linarith),
        mul_nonneg hCg (Real.rpow_nonneg (by linarith : 0≤R) (1-p))])
  let EE : Fin 3→Set Ω:=![Ec,Eg,En]
  have hEE (i : Fin 3) : MeasurableSet (EE i):=by fin_cases i;exact hEc;exact hEg;exact hEn
  have hpE (i : Fin 3) : μ[(EE i).indicator (fun _=>(1:ℝ))|fil 0]≤ᵐ[μ]fun _=>B := by
    fin_cases i;exact hpc;exact hpg;exact hpn
  let G:=(⋃i,EE i)ᶜ
  have hG : MeasurableSet G:=(MeasurableSet.iUnion hEE).compl
  have hu:=conditional_finite_union_bound (fil 0) μ EE hEE B hpE
  have hcomp:=@Paper002.conditional_complement Ω (fil 0) mΩ μ _ (fil.le 0) (⋃i,EE i) (MeasurableSet.iUnion hEE)
  refine ⟨G,hG,?_ ,?_⟩
  · filter_upwards [hu,hcomp] with ω hu hc
    change (μ[G.indicator (fun _=>(1:ℝ))|fil 0]) ω=1-(μ[(⋃i,EE i).indicator (fun _=>(1:ℝ))|fil 0]) ω at hc
    rw [hc]
    simpa only [Fintype.card_fin,Nat.cast_ofNat,B] using sub_le_sub_left hu 1
  · intro ω hω n
    have hc : ω∉Ec:=fun h=>hω (mem_iUnion.mpr ⟨0,h⟩)
    have hg' : ω∉Eg:=fun h=>hω (mem_iUnion.mpr ⟨1,h⟩)
    have hn' : ω∉En:=fun h=>hω (mem_iUnion.mpr ⟨2,h⟩)
    refine ⟨le_of_not_gt (fun h=>hc ⟨n,h⟩),?_ ,?_⟩
    · exact actual_gram_lower_from_centered_norm Q (fun j=>z j ω) κ R hκ hQlo n
        (le_of_not_gt (fun h=>hg' ⟨n,h⟩))
    · have hh : |∑j∈range n,(w j ω^2-variance)|≤(n:ℝ)+R:=le_of_not_gt (fun h=>hn' ⟨n,h⟩)
      have hs : (∑j∈range n,(w j ω^2-variance))=(∑j∈range n,w j ω^2)-(n:ℝ)*variance := by
        rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
      rw [hs] at hh
      have hb : (∑j∈range n,w j ω^2)≤(variance+1)*n+R:=by linarith [le_abs_self ((∑j∈range n,w j ω^2)-(n:ℝ)*variance)]
      have h1:=mul_le_mul_of_nonneg_right (le_max_left (variance+1) 1) (Nat.cast_nonneg n : (0:ℝ)≤n)
      have h2:=mul_le_mul_of_nonneg_right (le_max_right (variance+1) 1) (show 0≤R by linarith)
      dsimp only [Cnoise]
      nlinarith

end GramCov.StableEstimates
