import Paper.MatrixMaxScore
import Paper.MatrixMaxLayerMatrices
import Paper.MatrixMaxLayers
import Paper.MartingaleLinear
import LegacyPaper002.ConditionalUnion

set_option autoImplicit false
namespace GramCov
open Real Matrix RLS MeasureTheory ProbabilityTheory Filter Set
open scoped MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology ENNReal

theorem matrixmax_posdef_of_lower {d : ℕ} (B I : Mat d) (hB : B.PosDef)
    (c : ℝ) (hc : 0<c) (hBI : c • B≤I) : I.PosDef := by
  have h := (hB.smul hc).add_posSemidef (Matrix.le_iff.mp hBI)
  convert h using 1
  abel

theorem matrixmax_physical_stop_test_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (S : Ω → WithTop ℕ)
    (hS : ∀ n,MeasurableSet[F n] {ω | S ω≤(n:WithTop ℕ)}) (t : ℕ) :
    MeasurableSet {ω | (t:WithTop ℕ)≤S ω} := by
  cases t with
  | zero =>
    change MeasurableSet {ω | (0:WithTop ℕ)≤S ω}
    have he : {ω | (0:WithTop ℕ)≤S ω}=Set.univ := by ext ω;simp
    rw [he];exact MeasurableSet.univ
  | succ n =>
    have he : {ω | ((n+1:ℕ):WithTop ℕ)≤S ω}={ω | S ω≤(n:WithTop ℕ)}ᶜ := by
      ext ω
      simp only [Set.mem_setOf_eq,Set.mem_compl_iff,not_le]
      constructor
      · intro h
        exact (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)).trans_le h
      · exact Paper002.Moment.FirStoppedScore.next_le_stopping (S ω) n
    rw [he]
    exact (F.le n _ (hS n)).compl

theorem matrixmax_actual_layer_log_bound {Ω : Type*} {d : ℕ}
    (B : ℕ → Ω → Mat d) (hB : ∀ t ω,(B t ω).PosDef)
    (hmono : ∀ ω,Monotone (fun t => B t ω)) (L C : ℝ) (hL : 0<L) (hC : 0≤C)
    (hLbound : ∀ ω,L • (1:Mat d)≤B 0 ω)
    (hupper : ∀ t ω,B t ω≤B 0 ω+(C*(t:ℝ)) • (1:Mat d))
    (t k : ℕ) (ω : Ω) (hlower : (2:ℝ)^k≤matrixmaxDetRatio B t ω) :
    (k:ℝ)*Real.log 2≤(d:ℝ)*Real.log (1+C*(t:ℝ)/L) := by
  have hgrowth := matrixmax_det_growth_bound (B 0 ω) (B t ω) (hB 0 ω) (hB t ω)
    (hmono ω (Nat.zero_le t)) L C (t:ℝ) hL hC (Nat.cast_nonneg t) (hLbound ω) (hupper t ω)
  have hp : (2:ℝ)^k≤(1+C*(t:ℝ)/L)^d := hlower.trans hgrowth
  have hlog := Real.log_le_log (by positivity : 0<(2:ℝ)^k) hp
  simpa only [Real.log_pow] using hlog

theorem matrixmax_actual_layer_tail_constants (d : ℕ) (hd : 0<d) (L H C cS cB s Cs ε : ℝ)
    (hL : 1≤L) (hH : L≤H) (hC : 0≤C) (hcS : 0<cS) (hcB : 0<cB)
    (hs : 2<s) (hCs : 0≤Cs) (hε : 0<ε) :
    ∃ k₀ : ℕ,
      (k₀:ℝ)≤((d:ℝ)/Real.log 2)*(Real.log (max 1 C)+Real.log (1+H/L))+1 ∧
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
        (F : Filtration ℕ mΩ) (B : ℕ → Ω → Mat d)
        (hBm : ∀ t,Measurable[F 0] (B t)) (hB : ∀ t ω,(B t ω).PosDef)
        (hmono : ∀ ω,Monotone (fun t => B t ω))
        (hLbound : ∀ ω,L • (1:Mat d)≤B 0 ω)
        (hupper : ∀ t ω,B t ω≤B 0 ω+(C*(t:ℝ)) • (1:Mat d))
        (hlower : ∀ (t : ℕ) ω,(cB*(L+Real.log (1+(t:ℝ)/H))) • (1:Mat d)≤B t ω)
        (I : ℕ → Ω → Mat d) (hIm : ∀ t,Measurable (I t))
        (G : Set Ω) (hG : MeasurableSet G) (S : Ω → WithTop ℕ)
        (hS : ∀ (n : ℕ),MeasurableSet {ω | (n:WithTop ℕ)≤S ω})
        (hBI : ∀ (t : ℕ) ω,(t:WithTop ℕ)≤S ω → ω∈G → cS • B t ω≤I t ω)
        (v : ℕ → Ω → Vec d) (hv : ∀ j,Measurable[F j] (v j))
        (hRet : ∀ j,Measurable[F j] (Paper002.Moment.FirStoppedScore.retained S v j))
        (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w (j+1))) (K : ℝ) (hK : 0≤K)
        (hbudget : ∀ t ω,(∑ j ∈ Finset.range t,
          vecMulVec (Paper002.Moment.FirStoppedScore.retained S v j ω)
            (Paper002.Moment.FirStoppedScore.retained S v j ω))≤K • B t ω)
        (hmean : ∀ j,μ[w (j+1)|F j]=ᵐ[μ] fun _ => 0)
        (hhigh : ∀ j,Paper002.positiveConditionalMoment (F j) μ
          (fun ω => ENNReal.ofReal (|w (j+1) ω|^s))≤ᵐ[μ] fun _ => ENNReal.ofReal Cs)
        (T k : ℕ),
        μ[({ω | ∃ t : ℕ,t≤T ∧ (t:WithTop ℕ)≤S ω ∧
          (2:ℝ)^k≤matrixmaxDetRatio B t ω ∧ matrixmaxDetRatio B t ω<(2:ℝ)^(k+1) ∧
          ω∈G ∧ ε≤‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ Paper002.Moment.predictableSum v w t ω)‖}).indicator
          (fun _ => (1:ℝ)) | F 0]≤ᵐ[μ]
          fun _ => (Paper002.Moment.vectorConstant d s (1+Cs) Cs*(d:ℝ)^(s/2))*(2*K)^(s/2)/
            (ε*cS*Real.sqrt (cB*min 1 (Real.log 2/(d:ℝ))*(L+((k-k₀:ℕ):ℝ))))^s := by
  classical
  have hLp : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hHp : 0<H := hLp.trans_le hH
  have hdp : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨k₀,hk₀,hclock⟩ := matrixmax_layer_cutoff (d:ℝ) C H L hdp hC hHp hLp
  refine ⟨k₀,hk₀,?_⟩
  intro Ω mΩ μ inst F B hBm hB hmono hLbound hupper hlower I hIm G hG S hS hBI v hv hRet w hw K hK hbudget hmean hhigh T k
  let β := matrixmaxDetRatio B
  let start : Ω → ℕ := matrixmaxLayerStart β T k
  let finish : Ω → ℕ := matrixmaxLayerEnd β T k
  have hβ : ∀ t,Measurable[F 0] (β t) := @matrixmax_det_ratio_measurable Ω (F 0) d B hBm
  have htimes := @matrixmax_layer_times_measurable Ω (F 0) β hβ T k
  let A : Ω → Mat d := fun ω => B (start ω) ω
  have hAm : Measurable[F 0] A := Paper002.Moment.measurable_natural_selection (mΩ := F 0) B hBm start htimes.1
  have hA (ω : Ω) : (A ω).PosDef := hB (start ω) ω
  let r := Paper002.Moment.FirStoppedScore.retained S v
  have hr (j : ℕ) : Measurable[F j] (r j) := hRet j
  let E : ℕ → Set Ω := fun t => {ω | (2:ℝ)^k≤β t ω ∧ β t ω<(2:ℝ)^(k+1) ∧ (t:WithTop ℕ)≤S ω}
  have hE (t : ℕ) : MeasurableSet (E t) :=
    (measurableSet_le measurable_const ((hβ t).mono (F.le 0) le_rfl)).inter
      ((measurableSet_lt ((hβ t).mono (F.le 0) le_rfl) measurable_const).inter
        (hS t))
  let J : ℕ → Ω → Mat d := fun t ω => if ω∈G ∧ (t:WithTop ℕ)≤S ω then I t ω else cS • B t ω
  have hJm (t : ℕ) : Measurable (J t) :=
    (hIm t).ite (hG.inter (hS t))
      (((hBm t).mono (F.le 0) le_rfl).const_smul cS)
  have hJ (t : ℕ) (ω : Ω) : (J t ω).PosDef := by
    dsimp only [J]
    split_ifs with h
    · exact matrixmax_posdef_of_lower (B t ω) (I t ω) (hB t ω) cS hcS (hBI t ω h.2 h.1)
    · exact (hB t ω).smul hcS
  let ell : ℝ := cB*min 1 (Real.log 2/(d:ℝ))*(L+((k-k₀:ℕ):ℝ))
  have ha : 0<min 1 (Real.log 2/(d:ℝ)) := lt_min zero_lt_one (div_pos (Real.log_pos (by norm_num)) hdp)
  have hell : 0<ell := by dsimp only [ell];positivity
  have hbud (ω : Ω) : (∑ j ∈ Finset.range (finish ω),vecMulVec (r j ω) (r j ω))≤(2*K) • A ω :=
    matrixmax_layer_gram_budget B hB hmono r K hK hbudget T k ω
  have hAB (t : ℕ) (ω : Ω) (ht : t≤finish ω) (hEt : ω∈E t) (_ : ω∈G) : A ω≤B t ω := by
    have htT : t≤T := ht.trans (matrixmax_layer_times_bounds β T k ω).2
    have hwindow := matrixmax_layer_window β T k t ω htT hEt.1 hEt.2.1
    exact hmono ω hwindow.1
  have hBJ (t : ℕ) (ω : Ω) (_ : t≤finish ω) (hEt : ω∈E t) (hGt : ω∈G) : cS • B t ω≤J t ω := by
    rw [show J t ω=I t ω by exact if_pos ⟨hGt,hEt.2.2⟩]
    exact hBI t ω hEt.2.2 hGt
  have hBell (t : ℕ) (ω : Ω) (_ : t≤finish ω) (hEt : ω∈E t) (_ : ω∈G) : ell • (1:Mat d)≤B t ω := by
    have hlevel := matrixmax_actual_layer_log_bound B hB hmono L C hLp hC hLbound hupper t k ω hEt.1
    have hc := hclock (t:ℝ) k (Nat.cast_nonneg t) hlevel
    have hscale : ell≤cB*(L+Real.log (1+(t:ℝ)/H)) := by
      dsimp only [ell]
      nlinarith [mul_le_mul_of_nonneg_left hc hcB.le]
    apply le_trans _ (hlower t ω)
    apply Matrix.le_iff.mpr
    have hp := (Matrix.PosSemidef.one : (1:Mat d).PosSemidef).smul (sub_nonneg.mpr hscale)
    simpa only [sub_smul] using hp
  have htail := matrixmax_actual_layer_score_tail μ F A hAm hA B J hJm hB hJ E hE G hG r hr w hw
    finish htimes.2 (2*K) s Cs cS ell ε (by positivity) hs hCs hcS hell hε hbud hAB hBJ hBell hmean hhigh
  have hEq : {ω | ∃ t : ℕ,t≤T ∧ (t:WithTop ℕ)≤S ω ∧
      (2:ℝ)^k≤β t ω ∧ β t ω<(2:ℝ)^(k+1) ∧ ω∈G ∧
      ε≤‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ Paper002.Moment.predictableSum v w t ω)‖}=
    {ω | ∃ t : ℕ,t≤finish ω ∧ ω∈E t ∧ ω∈G ∧
      ε≤‖WithLp.toLp 2 ((J t ω)⁻¹ *ᵥ Paper002.Moment.predictableSum r w t ω)‖} := by
    ext ω
    constructor
    · rintro ⟨t,ht,hSt,hlo,hhi,hGt,hnorm⟩
      have hwindow := matrixmax_layer_window β T k t ω ht hlo hhi
      refine ⟨t,hwindow.2.1,⟨hlo,hhi,hSt⟩,hGt,?_⟩
      have hJeq : J t ω=I t ω := if_pos ⟨hGt,hSt⟩
      rw [hJeq,show Paper002.Moment.predictableSum r w t ω=Paper002.Moment.predictableSum v w t ω from
        Paper002.Moment.FirStoppedScore.retained_score_before S v w t ω hSt]
      exact hnorm
    · rintro ⟨t,ht,hEt,hGt,hnorm⟩
      have htT : t≤T := ht.trans (matrixmax_layer_times_bounds β T k ω).2
      refine ⟨t,htT,hEt.2.2,hEt.1,hEt.2.1,hGt,?_⟩
      have hJeq : J t ω=I t ω := if_pos ⟨hGt,hEt.2.2⟩
      rw [hJeq,show Paper002.Moment.predictableSum r w t ω=Paper002.Moment.predictableSum v w t ω from
        Paper002.Moment.FirStoppedScore.retained_score_before S v w t ω hEt.2.2] at hnorm
      exact hnorm
  rw [← hEq] at htail
  exact htail

end GramCov


set_option autoImplicit false
namespace GramCov
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology ENNReal ProbabilityTheory

theorem matrixmax_layer_probability_factor (A K s ε cS cB a Z : ℝ)
    (hK : 0≤K) (hε : 0<ε) (hcS : 0<cS) (hcB : 0<cB) (ha : 0<a) (hZ : 0<Z) :
    A*(2*K)^(s/2)/(ε*cS*Real.sqrt (cB*a*Z))^s=
      (A*2^(s/2)/((ε*cS)^s*(cB*a)^(s/2)))*K^(s/2)*Z^(-(s/2)) := by
  have hden : (ε*cS*Real.sqrt (cB*a*Z))^s=(ε*cS)^s*(cB*a)^(s/2)*Z^(s/2) := by
    rw [Real.mul_rpow (mul_pos hε hcS).le (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity : 0≤cB*a*Z)]
    rw [show (1/(2:ℝ))*s=s/2 by ring,Real.mul_rpow (mul_pos hcB ha).le hZ.le,mul_assoc]
  rw [hden,Real.mul_rpow (by norm_num : (0:ℝ)≤2) hK,Real.rpow_neg hZ.le]
  field_simp

theorem matrixmax_layer_count_bound (D C H L : ℝ) (hD : 0<D)
    (hH : 0<H) (hL : 0<L) (k₀ : ℕ)
    (hk₀ : (k₀:ℝ)≤(D/Real.log 2)*(Real.log (max 1 C)+Real.log (1+H/L))+1) :
    (k₀:ℝ)≤((D/Real.log 2)*(Real.log (max 1 C)+1)+1)*(1+Real.log (1+H/L)) := by
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlogC : 0≤Real.log (max 1 C) := Real.log_nonneg (le_max_left _ _)
  have hlogH : 0≤Real.log (1+H/L) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hD0 : 0≤D/Real.log 2 := (div_pos hD hlog2).le
  nlinarith [mul_nonneg (mul_nonneg hD0 hlogC) hlogH]

theorem matrixmax_conditional_power_layer_union {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (E : ℕ → Set Ω) (hE : ∀ k,MeasurableSet (E k)) (L q C : ℝ)
    (hL : 1≤L) (hq : 1<q) (hC : 0≤C) (k₀ : ℕ)
    (hbound : ∀ k,μ[(E k).indicator (fun _ => (1:ℝ)) | m]≤ᵐ[μ]
      fun _ => C*(L+((k-k₀:ℕ):ℝ))^(-q)) :
    μ[(⋃ k,E k).indicator (fun _ => (1:ℝ)) | m]≤ᵐ[μ]
      fun _ => C*((k₀:ℝ)*L^(-q)+(1+1/(q-1))*L^(1-q)) := by
  have hLp : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hsum := (matrixmax_offset_power_tsum L q hLp hq k₀).1
  have hrate := matrixmax_offset_power_rate L q hL hq k₀
  have hprefix (N : ℕ) (ω : Ω) :
      (∑ k ∈ Finset.range N,C*(L+((k-k₀:ℕ):ℝ))^(-q))≤
        C*((k₀:ℝ)*L^(-q)+(1+1/(q-1))*L^(1-q)) := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hC
    exact (hsum.sum_le_tsum (Finset.range N) (fun k _ => Real.rpow_nonneg (by positivity) _)).trans hrate
  exact Paper002.Moment.conditional_union_bound m μ hm E hE
    (fun k _ => C*(L+((k-k₀:ℕ):ℝ))^(-q))
    (fun _ => C*((k₀:ℝ)*L^(-q)+(1+1/(q-1))*L^(1-q)))
    (fun _ => integrable_const _) (integrable_const _) stronglyMeasurable_const hbound hprefix

theorem matrixmax_conditional_increasing_union {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (E : ℕ → Set Ω) (hE : ∀ n,MeasurableSet (E n)) (hmono : Monotone E)
    (B : ℝ) (hB : 0≤B)
    (hbound : ∀ n,μ[(E n).indicator (fun _ => (1:ℝ)) | m]≤ᵐ[μ] fun _ => B) :
    μ[(⋃ n,E n).indicator (fun _ => (1:ℝ)) | m]≤ᵐ[μ] fun _ => B := by
  classical
  let X : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal ((E n).indicator (fun _ => (1:ℝ)) ω)
  have hX (n : ℕ) : Measurable (X n) := (measurable_const.indicator (hE n)).ennreal_ofReal
  have hXM : Monotone X := by
    intro n k hnk ω
    apply ENNReal.ofReal_le_ofReal
    by_cases hω : ω∈E n
    · rw [Set.indicator_of_mem hω,Set.indicator_of_mem (hmono hnk hω)]
    · rw [Set.indicator_of_notMem hω]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hxb (n : ℕ) : Paper002.positiveConditionalMoment m μ (X n)≤ᵐ[μ] fun _ => ENNReal.ofReal B := by
    have he := Paper002.Moment.positive_conditional_ofReal (μ := μ) m hm ((E n).indicator (fun _ => (1:ℝ)))
      (measurable_const.indicator (hE n)) (fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
      ((integrable_const (1:ℝ)).indicator (hE n))
    filter_upwards [he,hbound n] with ω he hb
    exact he.le.trans (ENNReal.ofReal_le_ofReal hb)
  have hb := GramCov.LinearMartingale.positive_moment_iSup_bound m μ hm X hX hXM (fun _ => ENNReal.ofReal B) measurable_const hxb
  have heq : (fun ω => ⨆ n : ℕ,X n ω)=fun ω => ENNReal.ofReal ((⋃ n,E n).indicator (fun _ => (1:ℝ)) ω) := by
    funext ω
    by_cases hu : ω∈⋃ n,E n
    · rw [Set.indicator_of_mem hu,ENNReal.ofReal_one]
      apply le_antisymm
      · apply iSup_le
        intro n
        by_cases hω : ω∈E n <;> simp [X,hω]
      · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hu
        exact le_iSup_of_le n (by simp [X,hn])
    · have hall (n : ℕ) : ω∉E n := fun h => hu (Set.mem_iUnion.mpr ⟨n,h⟩)
      simp [X,hall,hu]
  rw [heq] at hb
  exact Paper002.Moment.positive_moment_real_bound (μ := μ) m hm ((⋃ n,E n).indicator (fun _ => (1:ℝ)))
    (fun _ => B) (measurable_const.indicator (MeasurableSet.iUnion hE))
    (fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    ((integrable_const (1:ℝ)).indicator (MeasurableSet.iUnion hE)) (fun _ => hB) hb

end GramCov
namespace GramCov
open Real Matrix RLS MeasureTheory ProbabilityTheory Filter Set
open scoped MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology ENNReal

theorem source_matrixmax_constants (d : ℕ) (hd : 0<d) (C cS cB s Cs ε : ℝ)
    (hC : 0≤C) (hcS : 0<cS) (hcB : 0<cB) (hs : 2<s) (hCs : 0≤Cs) (hε : 0<ε) :
    ∃ Q : ℝ,0<Q ∧ ∀ L H : ℝ,1≤L → L≤H →
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
        (F : Filtration ℕ mΩ) (B : ℕ → Ω → Mat d)
        (hBm : ∀ t,Measurable[F 0] (B t)) (hmono : ∀ ω,Monotone (fun t => B t ω))
        (hLbound : ∀ ω,L • (1:Mat d)≤B 0 ω)
        (hupper : ∀ t ω,B t ω≤B 0 ω+(C*(t:ℝ)) • (1:Mat d))
        (hlower : ∀ (t : ℕ) ω,(cB*(L+Real.log (1+(t:ℝ)/H))) • (1:Mat d)≤B t ω)
        (I : ℕ → Ω → Mat d) (hIm : ∀ t,Measurable (I t))
        (G : Set Ω) (hG : MeasurableSet G) (S : Ω → WithTop ℕ)
        (hS : ∀ (n : ℕ),MeasurableSet {ω | (n:WithTop ℕ)≤S ω})
        (hBI : ∀ (t : ℕ) ω,(t:WithTop ℕ)≤S ω → ω∈G → cS • B t ω≤I t ω)
        (v : ℕ → Ω → Vec d) (hv : ∀ j,Measurable[F j] (v j))
        (hRet : ∀ j,Measurable[F j] (Paper002.Moment.FirStoppedScore.retained S v j))
        (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w (j+1))) (K : ℝ) (hK : 0≤K)
        (hbudget : ∀ t ω,(∑ j ∈ Finset.range t,
          vecMulVec (Paper002.Moment.FirStoppedScore.retained S v j ω)
            (Paper002.Moment.FirStoppedScore.retained S v j ω))≤K • B t ω)
        (hmean : ∀ j,μ[w (j+1)|F j]=ᵐ[μ] fun _ => 0)
        (hhigh : ∀ j,Paper002.positiveConditionalMoment (F j) μ
          (fun ω => ENNReal.ofReal (|w (j+1) ω|^s))≤ᵐ[μ] fun _ => ENNReal.ofReal Cs),
        μ[({ω | ∃ t : ℕ,(t:WithTop ℕ)≤S ω ∧ ω∈G ∧
          ε≤‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ Paper002.Moment.predictableSum v w t ω)‖}).indicator
          (fun _ => (1:ℝ)) | F 0]≤ᵐ[μ]
          fun _ => Q*K^(s/2)*(L^(1-s/2)+(1+Real.log (1+H/L))*L^(-(s/2))) := by
  classical
  let q : ℝ := s/2
  let a : ℝ := min 1 (Real.log 2/(d:ℝ))
  let V : ℝ := Paper002.Moment.vectorConstant d s (1+Cs) Cs*(d:ℝ)^q
  let A₀ : ℝ := ((d:ℝ)/Real.log 2)*(Real.log (max 1 C)+1)+1
  let D₀ : ℝ := 1+1/(q-1)
  let Z : ℝ := V*2^q/((ε*cS)^s*(cB*a)^q)
  let Q : ℝ := Z*(A₀+D₀)
  have hq : 1<q := by dsimp only [q];linarith
  have hdp : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0<a := lt_min zero_lt_one (div_pos hlog2 hdp)
  have hV : 0<V := by
    have hm := Paper002.Moment.maximal_constant_pos hs (show 0≤1+Cs by positivity) hCs
    dsimp only [V,Paper002.Moment.vectorConstant]
    positivity
  have hA₀ : 0<A₀ := by
    have hl := Real.log_nonneg (le_max_left (1:ℝ) C)
    dsimp only [A₀]
    positivity
  have hD₀ : 0<D₀ := by
    have hq1 : 0<q-1 := by linarith
    dsimp only [D₀]
    positivity
  have hZ : 0<Z := by dsimp only [Z];positivity
  have hQ : 0<Q := mul_pos hZ (add_pos hA₀ hD₀)
  refine ⟨Q,hQ,?_⟩
  intro L H hL hH Ω mΩ μ inst F B hBm hmono hLbound hupper hlower I hIm G hG S hS hBI v hv hRet w hw K hK hbudget hmean hhigh
  have hLp : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hHp : 0<H := hLp.trans_le hH
  have hB (t : ℕ) (ω : Ω) : (B t ω).PosDef :=
    matrixmax_posdef_of_lower (1:Mat d) (B t ω) Matrix.PosDef.one L hLp
      ((hLbound ω).trans (hmono ω (Nat.zero_le t)))
  obtain ⟨k₀,hk₀,hLayer⟩ := matrixmax_actual_layer_tail_constants d hd L H C cS cB s Cs ε hL hH hC hcS hcB hs hCs hε
  let β := matrixmaxDetRatio B
  have hβ (t : ℕ) : Measurable (β t) :=
    (matrixmax_det_ratio_measurable B (fun t => (hBm t).mono (F.le 0) le_rfl) t)
  let N := Paper002.Moment.predictableSum v w
  have hNm (t : ℕ) : Measurable (N t) := by
    have h := Finset.measurable_sum (Finset.range t) (fun j _ =>
      ((hw j).mono (F.le (j+1)) le_rfl).smul ((hv j).mono (F.le j) le_rfl))
    simpa only [N,Paper002.Moment.predictableSum,Finset.sum_apply] using h
  have hnorm (t : ℕ) := Paper002.Moment.euclidean_norm_measurable _
    (Paper002.measurable_matrix_mulVec d (fun ω => (I t ω)⁻¹) (N t)
      ((Paper002.measurable_matrix_inverse d).comp (hIm t)) (hNm t))
  let E : ℕ → ℕ → Set Ω := fun T k => {ω | ∃ t : ℕ,t≤T ∧ (t:WithTop ℕ)≤S ω ∧
    (2:ℝ)^k≤β t ω ∧ β t ω<(2:ℝ)^(k+1) ∧ ω∈G ∧ ε≤‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ N t ω)‖}
  let U : ℕ → Set Ω := fun T => {ω | ∃ t : ℕ,t≤T ∧ (t:WithTop ℕ)≤S ω ∧ ω∈G ∧
    ε≤‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ N t ω)‖}
  have hE (T k : ℕ) : MeasurableSet (E T k) := by
    simp only [E,Set.setOf_exists,Set.setOf_and]
    exact MeasurableSet.iUnion (fun t => (MeasurableSet.const (t≤T)).inter ((hS t).inter
      ((measurableSet_le measurable_const (hβ t)).inter
        ((measurableSet_lt (hβ t) measurable_const).inter (hG.inter (measurableSet_le measurable_const (hnorm t)))))))
  have hU (T : ℕ) : MeasurableSet (U T) := by
    simp only [U,Set.setOf_exists,Set.setOf_and]
    exact MeasurableSet.iUnion (fun t => (MeasurableSet.const (t≤T)).inter
      ((hS t).inter (hG.inter (measurableSet_le measurable_const (hnorm t)))))
  have hbound (T k : ℕ) : μ[(E T k).indicator (fun _ => (1:ℝ)) | F 0]≤ᵐ[μ]
      fun _ => (Z*K^q)*(L+((k-k₀:ℕ):ℝ))^(-q) := by
    have h := hLayer μ F B hBm hB hmono hLbound hupper hlower I hIm G hG S hS hBI v hv hRet w hw K hK hbudget hmean hhigh T k
    filter_upwards [h] with ω hω
    apply hω.trans_eq
    exact matrixmax_layer_probability_factor V K s ε cS cB a (L+((k-k₀:ℕ):ℝ))
      hK hε hcS hcB ha (by positivity)
  have hEq (T : ℕ) : U T=⋃ k,E T k := by
    ext ω
    constructor
    · rintro ⟨t,ht,hSt,hGt,hnorm⟩
      have hβ1 : 1≤β t ω := by
        have hm := matrixmax_det_ratio_mono B hB hmono ω (Nat.zero_le t)
        change β 0 ω≤β t ω at hm
        have hz : β 0 ω=1 := matrixmax_det_ratio_initial B hB ω
        rw [hz] at hm
        exact hm
      obtain ⟨k,hlo,hhi⟩ := exists_nat_pow_near hβ1 (by norm_num : (1:ℝ)<2)
      exact Set.mem_iUnion.mpr ⟨k,t,ht,hSt,hlo,hhi,hGt,hnorm⟩
    · intro h
      obtain ⟨k,t,ht,hSt,hlo,hhi,hGt,hnorm⟩ := Set.mem_iUnion.mp h
      exact ⟨t,ht,hSt,hGt,hnorm⟩
  have hlogH : 0≤Real.log (1+H/L) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hCount : (k₀:ℝ)≤A₀*(1+Real.log (1+H/L)) :=
    matrixmax_layer_count_bound (d:ℝ) C H L hdp hHp hLp k₀ hk₀
  have hweight : (k₀:ℝ)*L^(-q)+D₀*L^(1-q)≤
      (A₀+D₀)*(L^(1-q)+(1+Real.log (1+H/L))*L^(-q)) := by
    have hh := mul_le_mul_of_nonneg_right hCount (Real.rpow_nonneg hLp.le (-q))
    have h1 := mul_nonneg hA₀.le (Real.rpow_nonneg hLp.le (1-q))
    have h2 := mul_nonneg hD₀.le (mul_nonneg (by positivity : 0≤1+Real.log (1+H/L))
      (Real.rpow_nonneg hLp.le (-q)))
    nlinarith
  have hfinite (T : ℕ) : μ[(U T).indicator (fun _ => (1:ℝ)) | F 0]≤ᵐ[μ]
      fun _ => Q*K^q*(L^(1-q)+(1+Real.log (1+H/L))*L^(-q)) := by
    have hu := matrixmax_conditional_power_layer_union (F 0) μ (F.le 0) (E T) (hE T)
      L q (Z*K^q) hL hq (mul_nonneg hZ.le (Real.rpow_nonneg hK q)) k₀ (hbound T)
    rw [← hEq T] at hu
    filter_upwards [hu] with ω hω
    apply hω.trans
    have hh := mul_le_mul_of_nonneg_left hweight (mul_nonneg hZ.le (Real.rpow_nonneg hK q))
    dsimp only [Q,D₀]
    dsimp only [D₀] at hh
    nlinarith only [hh]
  have hmonoU : Monotone U := by
    intro T R hTR ω
    rintro ⟨t,ht,hSt,hGt,hnorm⟩
    exact ⟨t,ht.trans hTR,hSt,hGt,hnorm⟩
  have hconst : 0≤Q*K^q*(L^(1-q)+(1+Real.log (1+H/L))*L^(-q)) := by positivity
  have hfull := matrixmax_conditional_increasing_union (F 0) μ (F.le 0) U hU hmonoU _ hconst hfinite
  have hfullEq : {ω | ∃ t : ℕ,(t:WithTop ℕ)≤S ω ∧ ω∈G ∧
      ε≤‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ N t ω)‖}=⋃ T,U T := by
    ext ω
    constructor
    · rintro ⟨t,hSt,hGt,hnorm⟩
      exact Set.mem_iUnion.mpr ⟨t,t,le_rfl,hSt,hGt,hnorm⟩
    · intro h
      obtain ⟨T,t,ht,hSt,hGt,hnorm⟩ := Set.mem_iUnion.mp h
      exact ⟨t,hSt,hGt,hnorm⟩
  rw [← hfullEq] at hfull
  exact hfull

end GramCov

namespace GramCov
open Real Matrix RLS MeasureTheory ProbabilityTheory Filter Set
open scoped MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology ENNReal

theorem source_matrixmax_all_dimensions (d : ℕ) (C cS cB s Cs ε : ℝ)
    (hC : 0≤C) (hcS : 0<cS) (hcB : 0<cB) (hs : 2<s) (hCs : 0≤Cs) (hε : 0<ε) :
    ∃ Q : ℝ,0<Q ∧ ∀ L H : ℝ,1≤L → L≤H →
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
        (F : Filtration ℕ mΩ) (B : ℕ → Ω → Mat d)
        (hBm : ∀ t,Measurable[F 0] (B t)) (hmono : ∀ ω,Monotone (fun t => B t ω))
        (hLbound : ∀ ω,L • (1:Mat d)≤B 0 ω)
        (hupper : ∀ t ω,B t ω≤B 0 ω+(C*(t:ℝ)) • (1:Mat d))
        (hlower : ∀ (t : ℕ) ω,(cB*(L+Real.log (1+(t:ℝ)/H))) • (1:Mat d)≤B t ω)
        (I : ℕ → Ω → Mat d) (hIm : ∀ t,Measurable (I t))
        (G : Set Ω) (hG : MeasurableSet G) (S : Ω → WithTop ℕ)
        (hS : ∀ (n : ℕ),MeasurableSet {ω | (n:WithTop ℕ)≤S ω})
        (hBI : ∀ (t : ℕ) ω,(t:WithTop ℕ)≤S ω → ω∈G → cS • B t ω≤I t ω)
        (v : ℕ → Ω → Vec d) (hv : ∀ j,Measurable[F j] (v j))
        (hRet : ∀ j,Measurable[F j] (Paper002.Moment.FirStoppedScore.retained S v j))
        (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w (j+1))) (K : ℝ) (hK : 0≤K)
        (hbudget : ∀ t ω,(∑ j ∈ Finset.range t,
          vecMulVec (Paper002.Moment.FirStoppedScore.retained S v j ω)
            (Paper002.Moment.FirStoppedScore.retained S v j ω))≤K • B t ω)
        (hmean : ∀ j,μ[w (j+1)|F j]=ᵐ[μ] fun _ => 0)
        (hhigh : ∀ j,Paper002.positiveConditionalMoment (F j) μ
          (fun ω => ENNReal.ofReal (|w (j+1) ω|^s))≤ᵐ[μ] fun _ => ENNReal.ofReal Cs),
        μ[({ω | ∃ t : ℕ,(t:WithTop ℕ)≤S ω ∧ ω∈G ∧
          ε≤‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ Paper002.Moment.predictableSum v w t ω)‖}).indicator
          (fun _ => (1:ℝ)) | F 0]≤ᵐ[μ]
          fun _ => Q*K^(s/2)*(L^(1-s/2)+(1+Real.log (1+H/L))*L^(-(s/2)))  := by
  by_cases hd : d=0
  · subst d
    refine ⟨1,zero_lt_one,?_⟩
    intro L H hL hH Ω mΩ μ inst F B hBm hmono hLbound hupper hlower I hIm G hG S hS hBI v hv hRet w hw K hK hbudget hmean hhigh
    have hzero (t : ℕ) (ω : Ω) :
        ‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ Paper002.Moment.predictableSum v w t ω)‖=0 := by
      have hz : (I t ω)⁻¹ *ᵥ Paper002.Moment.predictableSum v w t ω=(0:Vec 0) := Subsingleton.elim _ _
      rw [hz,WithLp.toLp_zero,norm_zero]
    have hEmpty : {ω | ∃ t : ℕ,(t:WithTop ℕ)≤S ω ∧ ω∈G ∧
        ε≤‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ Paper002.Moment.predictableSum v w t ω)‖}=∅ := by
      ext ω
      simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      rintro ⟨t,ht,hGt,hnorm⟩
      rw [hzero] at hnorm
      linarith
    rw [hEmpty,Set.indicator_empty]
    change μ[(0 : Ω → ℝ) | F 0]≤ᵐ[μ] _
    rw [condExp_zero]
    have hLp : 0≤L := by linarith
    have hlogH : 0≤Real.log (1+H/L) := Real.log_nonneg
      (le_add_of_nonneg_right (div_nonneg (by linarith) hLp))
    exact ae_of_all μ (fun ω => by simp only [Pi.zero_apply];positivity)
  · exact source_matrixmax_constants d (Nat.pos_of_ne_zero hd) C cS cB s Cs ε hC hcS hcB hs hCs hε

theorem source_matrixmax_strict_tail (d : ℕ) (C cS cB s Cs ε : ℝ)
    (hC : 0≤C) (hcS : 0<cS) (hcB : 0<cB) (hs : 2<s) (hCs : 0≤Cs) (hε : 0<ε) :
    ∃ Q : ℝ,0<Q ∧ ∀ L H : ℝ,1≤L → L≤H →
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
        (F : Filtration ℕ mΩ) (B : ℕ → Ω → Mat d)
        (hBm : ∀ t,Measurable[F 0] (B t)) (hmono : ∀ ω,Monotone (fun t => B t ω))
        (hLbound : ∀ ω,L • (1:Mat d)≤B 0 ω)
        (hupper : ∀ t ω,B t ω≤B 0 ω+(C*(t:ℝ)) • (1:Mat d))
        (hlower : ∀ (t : ℕ) ω,(cB*(L+Real.log (1+(t:ℝ)/H))) • (1:Mat d)≤B t ω)
        (I : ℕ → Ω → Mat d) (hIm : ∀ t,Measurable (I t))
        (G : Set Ω) (hG : MeasurableSet G) (S : Ω → WithTop ℕ)
        (hS : ∀ (n : ℕ),MeasurableSet {ω | (n:WithTop ℕ)≤S ω})
        (hBI : ∀ (t : ℕ) ω,(t:WithTop ℕ)≤S ω → ω∈G → cS • B t ω≤I t ω)
        (v : ℕ → Ω → Vec d) (hv : ∀ j,Measurable[F j] (v j))
        (hRet : ∀ j,Measurable[F j] (Paper002.Moment.FirStoppedScore.retained S v j))
        (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w (j+1))) (K : ℝ) (hK : 0≤K)
        (hbudget : ∀ t ω,(∑ j ∈ Finset.range t,
          vecMulVec (Paper002.Moment.FirStoppedScore.retained S v j ω)
            (Paper002.Moment.FirStoppedScore.retained S v j ω))≤K • B t ω)
        (hmean : ∀ j,μ[w (j+1)|F j]=ᵐ[μ] fun _ => 0)
        (hhigh : ∀ j,Paper002.positiveConditionalMoment (F j) μ
          (fun ω => ENNReal.ofReal (|w (j+1) ω|^s))≤ᵐ[μ] fun _ => ENNReal.ofReal Cs),
        μ[({ω | ∃ t : ℕ,(t:WithTop ℕ)≤S ω ∧ ω∈G ∧
          ε<‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ Paper002.Moment.predictableSum v w t ω)‖}).indicator
          (fun _ => (1:ℝ)) | F 0]≤ᵐ[μ]
          fun _ => Q*K^(s/2)*(L^(1-s/2)+(1+Real.log (1+H/L))*L^(-(s/2)))  := by
  classical
  obtain ⟨Q,hQ,hbound⟩ := source_matrixmax_all_dimensions d C cS cB s Cs ε hC hcS hcB hs hCs hε
  refine ⟨Q,hQ,?_⟩
  intro L H hL hH Ω mΩ μ inst F B hBm hmono hLbound hupper hlower I hIm G hG S hS hBI v hv hRet w hw K hK hbudget hmean hhigh
  have hb := hbound L H hL hH μ F B hBm hmono hLbound hupper hlower I hIm G hG S hS hBI v hv hRet w hw K hK hbudget hmean hhigh
  let N := Paper002.Moment.predictableSum v w
  have hNm (t : ℕ) : Measurable (N t) := by
    have h := Finset.measurable_sum (Finset.range t) (fun j _ =>
      ((hw j).mono (F.le (j+1)) le_rfl).smul ((hv j).mono (F.le j) le_rfl))
    simpa only [N,Paper002.Moment.predictableSum,Finset.sum_apply] using h
  have hnorm (t : ℕ) := Paper002.Moment.euclidean_norm_measurable _
    (Paper002.measurable_matrix_mulVec d (fun ω => (I t ω)⁻¹) (N t)
      ((Paper002.measurable_matrix_inverse d).comp (hIm t)) (hNm t))
  let E : Set Ω := {ω | ∃ t : ℕ,(t:WithTop ℕ)≤S ω ∧ ω∈G ∧
    ε<‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ N t ω)‖}
  let T : Set Ω := {ω | ∃ t : ℕ,(t:WithTop ℕ)≤S ω ∧ ω∈G ∧
    ε≤‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ N t ω)‖}
  have hE : MeasurableSet E := by
    simp only [E,Set.setOf_exists,Set.setOf_and]
    exact MeasurableSet.iUnion (fun t => (hS t).inter
      (hG.inter (measurableSet_lt measurable_const (hnorm t))))
  have hT : MeasurableSet T := by
    simp only [T,Set.setOf_exists,Set.setOf_and]
    exact MeasurableSet.iUnion (fun t => (hS t).inter
      (hG.inter (measurableSet_le measurable_const (hnorm t))))
  have hsub : E⊆T := by
    rintro ω ⟨t,ht,hGt,hnorm⟩
    exact ⟨t,ht,hGt,hnorm.le⟩
  have hind : E.indicator (fun _ => (1:ℝ))≤T.indicator (fun _ => (1:ℝ)) := by
    intro ω
    by_cases hω : ω∈E
    · rw [Set.indicator_of_mem hω,Set.indicator_of_mem (hsub hω)]
    · rw [Set.indicator_of_notMem hω]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hmonoCE := condExp_mono (μ := μ) (m := F 0)
    ((integrable_const (1:ℝ)).indicator hE) ((integrable_const (1:ℝ)).indicator hT) (ae_of_all μ hind)
  exact hmonoCE.trans hb

end GramCov
