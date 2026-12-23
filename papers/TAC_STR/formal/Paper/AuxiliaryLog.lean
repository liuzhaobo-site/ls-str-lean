import Paper.DriftLower
import Paper.BlockMoment
import Paper.EnergyApplication

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.AuxiliaryScore

theorem dyadic_time_monotone (N : ℕ) : Monotone (GramCov.BlockLower.dyadicTime N) := by
  intro i j hij
  exact Nat.mul_le_mul_right N (Nat.pow_le_pow_right (by decide) hij)

def dyadicFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] (fil : Filtration ℕ mΩ) (N : ℕ) :
    Filtration ℕ mΩ where
  seq j := fil (GramCov.BlockLower.dyadicTime N j)
  mono' := fun _ _ hij => fil.mono (dyadic_time_monotone N hij)
  le' j := fil.le _

theorem dyadic_filtration_initial_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (fil : Filtration ℕ mΩ) (N : ℕ) : fil 0 ≤ dyadicFiltration fil N 0 :=
  fil.mono (Nat.zero_le _)

theorem fixed_base_block_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (fil : Filtration ℕ mΩ) {d : ℕ} (β : ℕ → Ω → GramCov.RLS.Vec d)
    (hβ : ∀ t,Measurable[fil t] (β t)) (N j : ℕ) :
    Measurable[dyadicFiltration fil N (j+1)]
      (fun ω => GramCov.BlockLower.blockMass (fun t => ‖WithLp.toLp 2 (β t ω)‖^2) N j) := by
  letI : MeasurableSpace Ω := fil (GramCov.BlockLower.dyadicTime N (j+1))
  apply Finset.measurable_sum
  intro t ht
  have ht' := (Finset.mem_Ico.mp ht).2
  have htN : t≤GramCov.BlockLower.dyadicTime N (j+1) := by omega
  exact (euclidean_norm_measurable (β t) ((hβ t).mono (fil.mono htN) le_rfl)).pow_const 2

theorem original_variance_positive_square {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[fil (j+1)] (w j))
    (v : ℝ) (hv : 0<v) (hvar : ∀ j,μ[(fun ω => w j ω*w j ω)|fil j]=ᵐ[μ] fun _ => v) (j : ℕ) :
    positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (w j ω^2))≤ᵐ[μ]
      fun _ => ENNReal.ofReal v := by
  have hLp := innovation_memLp_of_positive_variance μ fil w v hv (fun j => (hw j).stronglyMeasurable) hvar
  have he := positive_moment_ofReal (fil j) μ (fil.le j) (fun ω => w j ω^2)
    (((hw j).mono (fil.le (j+1)) le_rfl).pow_const 2) (hLp j).integrable_sq
    (ae_of_all μ fun ω => sq_nonneg _)
  have heq : μ[(fun ω => w j ω^2)|fil j]=ᵐ[μ] fun _ => v := by simpa only [pow_two] using hvar j
  filter_upwards [he,heq] with ω he heq
  rw [he,heq]


theorem auxiliary_fixed_base_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (m d : ℕ) (hm : 0<m) (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (b : ℕ) (hreach : ∀ x : GramCov.RLS.Vec m,(∀ a<b,x ⬝ᵥ ((F^a) *ᵥ c)=0) → x=0)
    (hs : ∀ r,Summable (fun j => |((F^j) *ᵥ c) r|))
    (p v K R η B : ℝ) (hp : 2<p) (hp4 : p≤4) (hv : 0<v) (hK : 0≤K)
    (hR : 0≤R) (hη : 0<η) (hB : 0≤B) :
    ∃ c0 R0 : ℝ,0<c0 ∧ 0≤R0 ∧
      ∀ (fil : Filtration ℕ mΩ) (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1)
      (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[fil (j+1)] (w j))
      (hmean : ∀ j,μ[w j|fil j]=ᵐ[μ] fun _ => 0)
      (hvar : ∀ j,μ[(fun ω => w j ω*w j ω)|fil j]=ᵐ[μ] fun _ => v)
      (hhigh : ∀ j,positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (|w j ω|^p))≤ᵐ[μ]
        fun _ => ENNReal.ofReal K)
      (r : ℕ → Ω → GramCov.RLS.Vec d) (hr : ∀ j,Measurable[fil 0] (r j))
      (hrbound : ∀ j ω,‖WithLp.toLp 2 (r j ω)‖≤R)
      (N : ℕ) (hN : 0<N) (hb : 4*b≤N)
      (M : Ω → GramCov.RLS.Mat d) (hMm : Measurable[fil 0] M) (hM : ∀ ω,(M ω).PosDef)
      (hLower : ∀ ω x,‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ (M ω *ᵥ x))
      (hUpper : ∀ ω x,x ⬝ᵥ (M ω *ᵥ x)≤(N : ℝ)*‖WithLp.toLp 2 x‖^2)
      (H : Ω → ℝ) (hH : Measurable[fil 0] H) (hHpos : ∀ ω,0<H ω)
      (hNH : ∀ ω,(N : ℝ)≤B*H ω),
      μ[({ω | ∃ T : ℕ,(∑ t ∈ Finset.range T,
        ‖WithLp.toLp 2 (projectedAuxiliaryScore E F c M w r t ω)‖^2)<
          c0*Real.log (1+(T : ℝ)/H ω)-R0}).indicator (fun _ => (1 : ℝ))|fil 0]≤ᵐ[μ]
        fun _ => η := by
  obtain ⟨cs,hcs,hdrift⟩ := GramCov.AuxiliaryDrift.source_auxiliary_block_drift m d hm F c b hreach v R hv hR
  let CB := (((m : ℝ)^(p/2-1)*m)*(2^p*(maximalConstant p v K+
    (2*taylorConstant p*((1+2*taylorConstant p)^(p-2)+1)) *
    (K*K*(∑ r, ∑' j, |((F^j) *ᵥ c) r|)^p)*2^(p/2))))*2^(p/2)
  have hk := maximal_constant_pos hp hv.le hK
  have ht := taylor_constant_pos p hp
  have hsum : 0≤∑ r, ∑' j, |((F^j) *ᵥ c) r| :=
    Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => abs_nonneg _
  have hCB : 0≤CB := by dsimp only [CB]; positivity
  obtain ⟨R0,hR0,hprob⟩ := GramCov.BlockLower.actual_dyadic_energy_high_probability μ (p/2) CB cs η B
    (by linarith) (by linarith) hCB hcs hη hB
  refine ⟨(cs/2)/Real.log 2,R0,div_pos (div_pos hcs (by norm_num)) (Real.log_pos (by norm_num)),hR0,?_⟩
  intro fil E hE w hw hmean hvar hhigh r hr hrbound N hN hb M hMm hM hLower hUpper H hH hHpos hNH
  let e := fun t ω => ‖WithLp.toLp 2 (projectedAuxiliaryScore E F c M w r t ω)‖^2
  have hsecond := original_variance_positive_square μ fil w hw v hv hvar
  have hbeta (t : ℕ) := projected_auxiliary_score_measurable fil E F c M hMm r hr w hw t
  have hmom (j : ℕ) : positiveConditionalMoment (fil 0) μ
      (fun ω => ENNReal.ofReal (|GramCov.BlockLower.blockMass (fun t => e t ω) N j|^(p/2)))≤ᵐ[μ]
        fun _ => ENNReal.ofReal CB :=
    source_auxiliary_dyadic_block_power_moment μ fil E hE F c hs M hMm hM (fun _ => 1)
      (by intro; norm_num) (by intro ω x; simpa only [one_mul] using hLower ω x)
      r hr w hw hmean p v K hp hv.le hK hsecond hhigh N j hN
  have hd (j : ℕ) : (fun _ => cs)≤ᵐ[μ]
      μ[(fun ω => GramCov.BlockLower.blockMass (fun t => e t ω) N j)|dyadicFiltration fil N j] := by
    have hNN := GramCov.BlockLower.dyadic_time_initial_le N j
    have hNj := GramCov.BlockLower.dyadic_time_positive N j hN
    have hncast : (N : ℝ)≤GramCov.BlockLower.dyadicTime N j := by exact_mod_cast hNN
    have h := hdrift Ω μ fil E hE w (fun j => (hw j).stronglyMeasurable) hmean hvar r
      (fun j i => (measurable_pi_apply i).comp (hr j)) hrbound (GramCov.BlockLower.dyadicTime N j)
      hNj (hb.trans hNN) M
      (fun i j => (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hMm)) hM hLower
      (fun ω x => (hUpper ω x).trans (mul_le_mul_of_nonneg_right hncast (sq_nonneg _)))
    simpa only [GramCov.BlockLower.blockMass,GramCov.BlockLower.dyadic_time_succ,dyadicFiltration,e] using h
  exact hprob (dyadicFiltration fil N) (fil 0) (dyadic_filtration_initial_le fil N) e (fun _ => N) H
    (fun t => (euclidean_norm_measurable _ ((hbeta t).mono (fil.le t) le_rfl)).pow_const 2)
    (fun _ _ => sq_nonneg _) hH (fun _ => hN) hHpos hNH
    (fun j => fixed_base_block_measurable fil _ hbeta N j) hmom hd

end GramCov.AuxiliaryScore
