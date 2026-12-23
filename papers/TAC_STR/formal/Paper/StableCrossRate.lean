import Paper.StableCrossBorelCantelli
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment Asymptotics
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

theorem dyadic_max_bound_all_prefixes (f : ℕ→ℝ) (γ : ℝ) (hγ : 0<γ)
    (hdyadic : ∀ᶠk : ℕ in atTop,Doob.runMax (fun n (_ : Unit)=>f n) (2^k) ()≤(2:ℝ)^((k:ℝ)*γ)) :
    ∀ᶠN : ℕ in atTop,∀t≤N,f t≤(2:ℝ)^γ*(N:ℝ)^γ := by
  obtain ⟨k0,hk0⟩:=eventually_atTop.mp hdyadic
  filter_upwards [eventually_ge_atTop (2^k0)] with N hN t ht
  have hN0 : N≠0:=Nat.ne_of_gt ((Nat.pow_pos (by norm_num : 0<2)).trans_le hN)
  let k:=Nat.log 2 N+1
  have hk : k0≤k:=by
    have hh:=Nat.le_log_of_pow_le (by norm_num : 1<2) hN
    dsimp only [k]
    omega
  have hNpow : N≤2^k:=(Nat.lt_pow_succ_log_self (by norm_num : 1<2) N).le
  have hpowN : ((2^k : ℕ):ℝ)≤2*(N:ℝ) := by
    have hh:=Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hN0)
    dsimp only [k]
    rw [pow_succ']
    exact_mod_cast hh
  have hmax:=hk0 k hk
  calc
    f t≤Doob.runMax (fun n (_ : Unit)=>f n) (2^k) () :=
      le_sup' _ (mem_range.mpr (Nat.lt_succ_of_le (ht.trans hNpow)))
    _≤(2:ℝ)^((k:ℝ)*γ):=hmax
    _=(((2^k : ℕ):ℝ))^γ:=by rw [Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)];norm_cast
    _≤(2*(N:ℝ))^γ:=Real.rpow_le_rpow (by positivity) hpowN hγ.le
    _=(2:ℝ)^γ*(N:ℝ)^γ:=Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)

-- main.tex424: a.e. actual all-prefix rate, independent of the source Gram tail proof.
theorem stable_cross_almost_sure_prefix_rate {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (fil : Filtration ℕ mΩ)
    {b d : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (w : ℕ→Ω→ℝ) (v : ℕ→Ω→GramCov.RLS.Vec d) (variance Y a : ℝ)
    (hv0 : 0≤variance) (ha : 0<a) (hw : ∀j,StronglyMeasurable[fil (j+1)] (w j))
    (hL2 : ∀j,MemLp (w j) 2 μ)
    (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|fil j]=ᵐ[μ]fun _=>variance)
    (hv : ∀j i,StronglyMeasurable[fil 0] (fun ω=>v j ω i))
    (hY : ∀j ω,‖WithLp.toLp 2 (v j ω)‖≤Y) :
    ∀ᵐω∂μ,∀ᶠN : ℕ in atTop,∀t≤N,
      ‖matrixEuclidean (∑j∈range t,vecMulVec (GramCov.linearNoiseRun F c w j ω) (v j ω))‖≤
        (2:ℝ)^(1/2+a)*(N:ℝ)^(1/2+a) := by
  let X:=fun t ω=>‖matrixEuclidean (∑j∈range t,vecMulVec (GramCov.linearNoiseRun F c w j ω) (v j ω))‖
  let K:=4*variance*(∑'i : ℕ,‖WithLp.toLp 2 ((F^i)*ᵥc)‖)^2*Y^2
  have hd:=dyadic_maximal_eventually_bound (fil 0) μ (fil.le 0) X
    (fun t=>actual_cross_norm_measurable F c w v
      (fun j=>(hw j).mono (fil.le (j+1))) (fun j i=>(hv j i).mono (fil.le 0)) t)
    K (1/2+a) (by dsimp [K];positivity) (by linarith)
    (bounded_reference_cross_linear_maximal_moment μ fil F c hF w v variance Y hv0 hw hL2 hmean hvar hv hY)
  filter_upwards [hd] with ω hd
  exact dyadic_max_bound_all_prefixes (fun t=>X t ω) (1/2+a) (by linarith) hd

theorem stable_cross_almost_sure_bigO {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (fil : Filtration ℕ mΩ)
    {b d : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (w : ℕ→Ω→ℝ) (v : ℕ→Ω→GramCov.RLS.Vec d) (variance Y a : ℝ)
    (hv0 : 0≤variance) (ha : 0<a) (hw : ∀j,StronglyMeasurable[fil (j+1)] (w j))
    (hL2 : ∀j,MemLp (w j) 2 μ)
    (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|fil j]=ᵐ[μ]fun _=>variance)
    (hv : ∀j i,StronglyMeasurable[fil 0] (fun ω=>v j ω i))
    (hY : ∀j ω,‖WithLp.toLp 2 (v j ω)‖≤Y) :
    ∀ᵐω∂μ, (fun N=>Doob.runMax (fun t (_ : Unit)=>‖matrixEuclidean
      (∑j∈range t,vecMulVec (GramCov.linearNoiseRun F c w j ω) (v j ω))‖) N ())=O[atTop]
        (fun N : ℕ=>(N:ℝ)^(1/2+a)) := by
  have hp:=stable_cross_almost_sure_prefix_rate μ fil F c hF w v variance Y a hv0 ha hw hL2 hmean hvar hv hY
  filter_upwards [hp] with ω hp
  apply Asymptotics.IsBigO.of_bound ((2:ℝ)^(1/2+a))
  filter_upwards [hp] with N hN
  rw [Real.norm_eq_abs,abs_of_nonneg (Doob.runMax_nonneg (fun _ _=>norm_nonneg _) N ()),
    Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
  apply Finset.sup'_le
  intro t ht
  exact hN t (Nat.le_of_lt_succ (mem_range.mp ht))

end GramCov.StableEstimates
