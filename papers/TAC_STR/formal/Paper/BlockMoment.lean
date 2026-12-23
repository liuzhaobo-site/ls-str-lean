import Paper.AuxiliaryMoment
import Paper.DyadicEnergy

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.AuxiliaryScore

theorem finite_positive_sum_power_moment {Ω ι : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (I : Finset ι) (X : ι → Ω → ℝ) (hX : ∀ i,Measurable (X i)) (hX0 : ∀ i ω,0≤X i ω)
    (q D : ℝ) (hq : 1≤q)
    (hb : ∀ i ∈ I,positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (X i ω^q)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal D) :
    positiveConditionalMoment m μ (fun ω => ENNReal.ofReal ((∑ i ∈ I,X i ω)^q)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal (D*(I.card : ℝ)^q) := by
  classical
  let U : ι → Ω → ℝ≥0∞ := fun i ω => ENNReal.ofReal (X i ω^q)
  have hU (i : ι) : Measurable (U i) := ((hX i).pow_const q).ennreal_ofReal
  let A := (I.card : ℝ)
  have hA : 0≤A := Nat.cast_nonneg _
  let C := ENNReal.ofReal (A^(q-1))
  have hpoint : (fun ω => ENNReal.ofReal ((∑ i ∈ I,X i ω)^q)) ≤ᵐ[μ]
      fun ω => C*∑ i ∈ I,U i ω := ae_of_all μ fun ω => by
    have he := finite_weighted_power I (fun _ => 1) (fun i => X i ω) q hq
    simp only [one_mul,abs_one,Finset.sum_const,nsmul_eq_mul,mul_one,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => hX0 i ω),abs_of_nonneg (hX0 _ ω)] at he
    apply (ENNReal.ofReal_le_ofReal he).trans_eq
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hA _),ENNReal.ofReal_sum_of_nonneg]
    intro i _
    exact Real.rpow_nonneg (hX0 i ω) _
  have hmono := positive_moment_mono m μ hm _ _
    ((Finset.measurable_sum _ fun i _ => hX i).pow_const q).ennreal_ofReal
    (measurable_const.mul (Finset.measurable_sum _ fun i _ => hU i)) hpoint
  have hsum := positive_moment_finset_sum I m μ hm U hU
  have hpull := positive_moment_pullout m μ hm (fun ω => ∑ i ∈ I,U i ω) (fun _ => C)
    (Finset.measurable_sum _ fun i _ => hU i) measurable_const
  filter_upwards [hmono,hsum,hpull,I.eventually_all.mpr hb] with ω hm hs ht hb
  rw [ht,hs] at hm
  apply hm.trans
  apply (mul_le_mul_left' (Finset.sum_le_sum fun i hi => hb i hi) C).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul,←ENNReal.ofReal_natCast I.card,
    ←ENNReal.ofReal_mul (Nat.cast_nonneg _),←ENNReal.ofReal_mul (Real.rpow_nonneg hA _)]
  congr 1
  have hp : A^(q-1)*A=A^q := by
    calc
      _ = A^(q-1)*A^(1 : ℝ) := by rw [Real.rpow_one]
      _ = A^(q-1+1) := (Real.rpow_add' hA (by linarith : q-1+1≠0)).symm
      _ = _ := by congr 1; ring
  change A^(q-1)*(A*D)=D*A^q
  rw [←hp]
  ring

theorem dyadic_half_block_cardinality (N : ℕ) (hN : 0<N) :
    ((Finset.Ico ((3*N+1)/2) (2*N+1)).card : ℝ)≤2*(N : ℝ) := by
  rw [Nat.card_Ico]
  exact_mod_cast (show 2*N+1-(3*N+1)/2≤2*N by omega)

theorem dyadic_half_block_time_lower (N t : ℕ)
    (ht : t ∈ Finset.Ico ((3*N+1)/2) (2*N+1)) : N≤t := by
  have h := (Finset.mem_Ico.mp ht).1
  omega


theorem dyadic_block_power_from_pointwise {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    {d : ℕ} (β : ℕ → Ω → GramCov.RLS.Vec d) (hβ : ∀ t,Measurable (β t))
    (L : Ω → ℝ) (hL : ∀ ω,0≤L ω) (p C : ℝ) (hp : 2<p) (hC : 0≤C)
    (hpoint : ∀ t,positiveConditionalMoment m μ
      (fun ω => ENNReal.ofReal (‖WithLp.toLp 2 (β t ω)‖^p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (C*(L ω+(t : ℝ))^(-(p/2))))
    (N : ℕ) (hN : 0<N) :
    positiveConditionalMoment m μ (fun ω => ENNReal.ofReal
      ((∑ t ∈ Finset.Ico ((3*N+1)/2) (2*N+1),‖WithLp.toLp 2 (β t ω)‖^2)^(p/2))) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal (C*2^(p/2)) := by
  let I := Finset.Ico ((3*N+1)/2) (2*N+1)
  let X := fun t ω => ‖WithLp.toLp 2 (β t ω)‖^2
  let D := C*(N : ℝ)^(-(p/2))
  have hNpos : (0 : ℝ)<N := by exact_mod_cast hN
  have hX (t : ℕ) : Measurable (X t) := (euclidean_norm_measurable (β t) (hβ t)).pow_const 2
  have htime (t : ℕ) (hti : t ∈ I) :
      positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (X t ω^(p/2))) ≤ᵐ[μ]
        fun _ => ENNReal.ofReal D := by
    have hnt := dyadic_half_block_time_lower N t hti
    have hnt' : (N : ℝ)≤t := by exact_mod_cast hnt
    have h := hpoint t
    have hid (ω : Ω) : X t ω^(p/2)=‖WithLp.toLp 2 (β t ω)‖^p := by
      dsimp only [X]
      rw [square_half_power,abs_of_nonneg (norm_nonneg _)]
    simp_rw [hid]
    filter_upwards [h] with ω he
    apply he.trans
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hNpos (by linarith [hL ω]) (by linarith : -(p/2)≤0)) hC
  have hpure := finite_positive_sum_power_moment m μ hm I X hX (fun _ _ => sq_nonneg _)
    (p/2) D (by linarith) htime
  filter_upwards [hpure] with ω he
  apply he.trans
  apply ENNReal.ofReal_le_ofReal
  have hcard := dyadic_half_block_cardinality N hN
  have hb := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg I.card) hcard (by linarith : 0≤p/2))
    (mul_nonneg hC (Real.rpow_nonneg hNpos.le (-(p/2))))
  have hid : (N : ℝ)^(-(p/2))*(N : ℝ)^(p/2)=1 := by
    rw [←Real.rpow_add hNpos,neg_add_cancel,Real.rpow_zero]
  have hf : D*(2*(N : ℝ))^(p/2)=C*2^(p/2) := by
    rw [Real.mul_rpow (by norm_num) hNpos.le]
    dsimp only [D]
    calc
      _ = (C*2^(p/2))*((N : ℝ)^(-(p/2))*(N : ℝ)^(p/2)) := by ring
      _ = _ := by rw [hid,mul_one]
  exact hb.trans_eq hf


theorem source_auxiliary_dyadic_block_power_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1)
    (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (hs : ∀ r, Summable (fun j => |((F^j) *ᵥ c) r|))
    (M : Ω → GramCov.RLS.Mat d) (hMm : Measurable[fil 0] M) (hM : ∀ ω,(M ω).PosDef)
    (L : Ω → ℝ) (hL : ∀ ω,0<L ω)
    (hlower : ∀ ω x,L ω*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ (M ω *ᵥ x))
    (r : ℕ → Ω → GramCov.RLS.Vec d) (hr : ∀ j,Measurable[fil 0] (r j))
    (w : ℕ → Ω → ℝ) (hw : ∀ j, Measurable[fil (j+1)] (w j))
    (hmean : ∀ j, μ[w j | fil j] =ᵐ[μ] fun _ => 0)
    (p v K : ℝ) (hp : 2<p) (hv : 0≤v) (hK : 0≤K)
    (hsecond : ∀ j, positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (w j ω^2)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal v)
    (hhigh : ∀ j, positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (|w j ω|^p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal K) (N j : ℕ) (hN : 0<N) :
    positiveConditionalMoment (fil 0) μ
      (fun ω => ENNReal.ofReal (|GramCov.BlockLower.blockMass
        (fun t => ‖WithLp.toLp 2 (projectedAuxiliaryScore E F c M w r t ω)‖^2) N j|^(p/2))) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal ((((m : ℝ)^(p/2-1)*m)*(2^p*(maximalConstant p v K+
        (2*taylorConstant p*((1+2*taylorConstant p)^(p-2)+1)) *
        (K*K*(∑ r, ∑' j, |((F^j) *ᵥ c) r|)^p)*2^(p/2))))*2^(p/2)) := by
  let C := ((m : ℝ)^(p/2-1)*m)*(2^p*(maximalConstant p v K+
    (2*taylorConstant p*((1+2*taylorConstant p)^(p-2)+1)) *
    (K*K*(∑ r, ∑' j, |((F^j) *ᵥ c) r|)^p)*2^(p/2)))
  have hk := maximal_constant_pos hp hv hK
  have ht := taylor_constant_pos p hp
  have hsum : 0≤∑ r, ∑' j, |((F^j) *ᵥ c) r| :=
    Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => abs_nonneg _
  have hC : 0≤C := by dsimp only [C]; positivity
  have hpoint (t : ℕ) := source_auxiliary_score_power_moment μ fil E hE F c hs M hMm hM L hL hlower
    r hr w hw hmean p v K hp hv hK hsecond hhigh t
  have hm := dyadic_block_power_from_pointwise (fil 0) μ (fil.le 0)
    (projectedAuxiliaryScore E F c M w r)
    (fun t => (projected_auxiliary_score_measurable fil E F c M hMm r hr w hw t).mono (fil.le t) le_rfl)
    L (fun ω => (hL ω).le) p C hp hC hpoint
    (GramCov.BlockLower.dyadicTime N j) (GramCov.BlockLower.dyadic_time_positive N j hN)
  have hmass (ω : Ω) : |GramCov.BlockLower.blockMass
      (fun t => ‖WithLp.toLp 2 (projectedAuxiliaryScore E F c M w r t ω)‖^2) N j|=
      ∑ t ∈ Finset.Ico ((3*GramCov.BlockLower.dyadicTime N j+1)/2)
        (2*GramCov.BlockLower.dyadicTime N j+1),‖WithLp.toLp 2 (projectedAuxiliaryScore E F c M w r t ω)‖^2 := by
    rw [GramCov.BlockLower.blockMass,GramCov.BlockLower.dyadic_time_succ,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp_rw [hmass]
  exact hm

end GramCov.AuxiliaryScore
