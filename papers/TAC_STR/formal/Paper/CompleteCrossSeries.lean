import Paper.CrossApplication
set_option autoImplicit false
namespace GramCov.ScoreComparison
open Matrix RLS Real MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators MatrixOrder ProbabilityTheory

theorem conditional_series_domination_complete {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (f b : ℕ → Ω → ℝ) (hf : ∀n,Integrable (f n) μ) (hfn : ∀n,0≤ᵐ[μ]f n)
    (hb : ∀n,Integrable (b n) μ) (hbn : ∀n,0≤ᵐ[μ]b n)
    (hbs : ∀ᵐω∂μ,Summable (fun n=>b n ω))
    (hbi : Integrable (fun ω=>∑'n,b n ω) μ)
    (hce : ∀n,μ[f n|m]≤ᵐ[μ]b n) :
    (∀ᵐω∂μ,Summable (fun n=>f n ω)) ∧
    Integrable (fun ω=>∑'n,f n ω) μ ∧
    μ[(fun ω=>∑'n,f n ω)|m]≤ᵐ[μ]fun ω=>∑'n,b n ω := by
  have hsb:=nonnegative_series_integrals_summable μ b hb hbn hbs hbi
  have hsf:Summable (fun n=>∫ω,f n ω ∂μ):=by
    apply Summable.of_nonneg_of_le (fun n=>integral_nonneg_of_ae (hfn n)) _ hsb
    intro n
    rw [←integral_condExp hm]
    exact integral_mono_ae integrable_condExp (hb n) (hce n)
  have he (n : ℕ):(∫ω,‖f n ω‖ ∂μ)=∫ω,f n ω ∂μ:=by
    apply integral_congr_ae
    filter_upwards [hfn n] with ω hω
    exact Real.norm_of_nonneg hω
  have hh:=summable_integral_norm_series μ f hf (by simpa only [he] using hsf)
  exact ⟨hh.1,conditional_series_domination m μ hm f b hf hfn hb hbn hbs hbi hce⟩

theorem conditional_random_cross_series_complete {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (L H D : Ω → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hL : ∀ ω, 1 ≤ L ω) (hH : ∀ ω, L ω ≤ H ω) (hD : ∀ ω, 0 ≤ D ω)
    (hLm : StronglyMeasurable[m] L) (hHm : StronglyMeasurable[m] H)
    (hDm : StronglyMeasurable[m] D)
    (hentry : Integrable (fun ω => (D ω + 1) / L ω) μ)
    (f : ℕ → Ω → ℝ) (hf : ∀ n, Integrable (f n) μ) (hn : ∀ n, 0 ≤ᵐ[μ] f n)
    (hce : ∀ n, μ[f n | m] ≤ᵐ[μ]
      fun ω => K * ((D ω + Real.log (1 + (n : ℝ) / H ω)) / (L ω + n)^2)) :
    (∀ᵐ ω ∂μ,Summable (fun n=>f n ω)) ∧
    Integrable (fun ω => ∑' n, f n ω) μ ∧
    μ[fun ω => ∑' n, f n ω | m] ≤ᵐ[μ] fun ω => 2 * K * (D ω + 1) / L ω := by
  let b := fun n : ℕ => fun ω =>
    K * ((D ω + Real.log (1 + (n : ℝ) / H ω)) / (L ω + n)^2)
  have hb (n : ℕ) : StronglyMeasurable[m] (b n) := by
    letI : MeasurableSpace Ω := m
    exact (((hDm.measurable.add ((measurable_const.add
      (measurable_const.div hHm.measurable)).log)).div
      ((hLm.measurable.add measurable_const).pow_const 2)).const_mul K).stronglyMeasurable
  have hbn (n : ℕ) (ω : Ω) : 0 ≤ b n ω := by
    have hHp : 0 < H ω := lt_of_lt_of_le (by linarith [hL ω] : 0 < L ω) (hH ω)
    exact mul_nonneg hK (div_nonneg
      (add_nonneg (hD ω) (Real.log_nonneg (le_add_of_nonneg_right (by positivity))))
      (sq_nonneg _))
  have hbs (ω : Ω) : Summable (fun n => b n ω) :=
    (cross_series_bound (L ω) (H ω) (D ω) (hL ω) (hH ω) (hD ω)).1.mul_left K
  have hbound (ω : Ω) : (∑' n, b n ω) ≤ 2 * K * (D ω + 1) / L ω := by
    rw [show (fun n => b n ω) = fun n : ℕ =>
      K * ((D ω + Real.log (1 + (n : ℝ) / H ω)) / (L ω + n)^2) by rfl, tsum_mul_left]
    have hh := mul_le_mul_of_nonneg_left
      (cross_series_bound (L ω) (H ω) (D ω) (hL ω) (hH ω) (hD ω)).2 hK
    convert hh using 1 <;> ring
  have hsm : AEStronglyMeasurable (fun ω => ∑' n, b n ω) μ := by
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (fun N => (Finset.stronglyMeasurable_fun_sum (Finset.range N)
        (fun n _ => (hb n).mono hm)).aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun ω => (hbs ω).hasSum.tendsto_sum_nat)
  have hi : Integrable (fun ω => 2 * K * (D ω + 1) / L ω) μ := by
    simpa only [mul_div_assoc] using hentry.const_mul (2 * K)
  have hbi : Integrable (fun ω => ∑' n, b n ω) μ := by
    apply hi.mono' hsm
    filter_upwards with ω
    rw [Real.norm_of_nonneg (tsum_nonneg (fun n => hbn n ω))]
    exact hbound ω
  have hbn' (n : ℕ) : 0 ≤ᵐ[μ] b n := Filter.Eventually.of_forall (hbn n)
  have hbi' (n : ℕ) : Integrable (b n) μ := by
    apply hbi.mono' ((hb n).mono hm).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_of_nonneg (hbn n ω)]
    exact (hbs ω).le_tsum n (fun j _ => hbn j ω)
  have hh := conditional_series_domination_complete m μ hm f b hf hn hbi' hbn'
    (Filter.Eventually.of_forall hbs) hbi hce
  exact ⟨hh.1,hh.2.1, hh.2.2.trans (Filter.Eventually.of_forall hbound)⟩

theorem random_stopped_energy_series_complete {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (L H D : Ω → ℝ) (K κ Z : ℝ) (hK : 0≤K) (hκ : 0≤κ) (hZ : 0≤Z)
    (hL : ∀ω,1≤L ω) (hH : ∀ω,L ω≤H ω) (hD : ∀ω,0≤D ω) (hDZ : ∀ω,D ω≤Z*L ω)
    (hLm : Measurable[ℱ 0] L) (hHm : Measurable[ℱ 0] H) (hDm : Measurable[ℱ 0] D)
    (keep : ℕ → Ω → Prop) (hkeep : ∀n,MeasurableSet {ω|keep n ω})
    (u a : ℕ → Ω → ℝ) (hu : ∀n,AEStronglyMeasurable (u n) μ)
    (hun : ∀n,0≤ᵐ[μ]u n) (ha : ∀n,Integrable (a n) μ) (han : ∀n,0≤ᵐ[μ]a n)
    (hce : ∀n,μ[a n|ℱ 0]≤ᵐ[μ]fun _=>κ)
    (hbound : ∀n,∀ᵐω∂μ,keep n ω→u n ω≤
      K*((D ω+Real.log (1+(n:ℝ)/H ω))/(L ω+n)^2)*a n ω) :
    let f:=fun n=>{ω|keep n ω}.indicator (u n)
    (∀ᵐω∂μ,Summable (fun n=>f n ω)) ∧
    Integrable (fun ω=>∑'n,f n ω) μ ∧
    μ[(fun ω=>∑'n,f n ω)|ℱ 0]≤ᵐ[μ]fun ω=>2*(K*κ)*(D ω+1)/L ω := by
  classical
  dsimp only
  let f:=fun n=>{ω|keep n ω}.indicator (u n)
  let b:=fun (n : ℕ) ω=>K*((D ω+Real.log (1+(n:ℝ)/H ω))/(L ω+n)^2)
  have hbm (n : ℕ):StronglyMeasurable[ℱ 0] (b n):=by
    letI : MeasurableSpace Ω:=ℱ 0
    dsimp only [b]
    exact (by fun_prop : Measurable (b n)).stronglyMeasurable
  have hbn (n : ℕ) (ω : Ω):0≤b n ω:=by
    have hh:0<H ω:=by linarith [hL ω,hH ω]
    have hl:0≤Real.log (1+(n:ℝ)/H ω):=Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hd:=hD ω
    dsimp only [b]
    positivity
  have hbb (n : ℕ) (ω : Ω):‖b n ω‖≤K*(Z+n):=by
    rw [Real.norm_of_nonneg (hbn n ω)]
    exact mul_le_mul_of_nonneg_left (logarithmic_ratio_uniform (L ω) (H ω) (D ω) Z n
      (hL ω) (hH ω) hZ (hDZ ω)) hK
  have hbi (n : ℕ):Integrable (fun ω=>b n ω*a n ω) μ:=
    (ha n).bdd_mul ((hbm n).mono (ℱ.le 0)).aestronglyMeasurable ⟨K*(Z+n),hbb n⟩
  have hfn (n : ℕ):0≤ᵐ[μ]f n:=by
    filter_upwards [hun n] with ω hω
    by_cases hh:keep n ω
    · simpa [f,hh] using hω
    · simp [f,hh]
  have hdom (n : ℕ):f n≤ᵐ[μ]fun ω=>b n ω*a n ω:=by
    filter_upwards [hbound n,han n] with ω hb hn
    by_cases hh:keep n ω
    · simpa [f,hh,b] using hb hh
    · simpa [f,hh] using mul_nonneg (hbn n ω) hn
  have hfi (n : ℕ):Integrable (f n) μ:=(hbi n).mono' ((hu n).indicator (hkeep n)) (by
    filter_upwards [hfn n,hdom n] with ω hn hd
    rwa [Real.norm_of_nonneg hn])
  have hi:Integrable (fun ω=>(D ω+1)/L ω) μ:=by
    have hm:Measurable (fun ω=>(D ω+1)/L ω):=by
      have hm0:Measurable[ℱ 0] (fun ω=>(D ω+1)/L ω):=by
        letI : MeasurableSpace Ω:=ℱ 0
        fun_prop
      exact hm0.mono (ℱ.le 0) le_rfl
    apply (MemLp.of_bound (p:=1) hm.stronglyMeasurable.aestronglyMeasurable (Z+1) _).integrable (by norm_num)
    filter_upwards with ω
    have hh:0<L ω:=by linarith [hL ω]
    rw [Real.norm_of_nonneg (div_nonneg (by linarith [hD ω]) hh.le)]
    apply (div_le_iff₀ hh).mpr
    nlinarith [hL ω,hDZ ω]
  apply conditional_random_cross_series_complete (ℱ 0) μ (ℱ.le 0) L H D (K*κ) (mul_nonneg hK hκ)
    hL hH hD hLm.stronglyMeasurable hHm.stronglyMeasurable hDm.stronglyMeasurable hi f hfi hfn
  intro n
  have hm:=condExp_mono (m:=ℱ 0) (hfi n) (hbi n) (hdom n)
  have hp:=condExp_stronglyMeasurable_mul_of_bound (ℱ.le 0) (hbm n) (ha n)
    (K*(Z+n)) (Eventually.of_forall (hbb n))
  filter_upwards [hm,hp,hce n] with ω hm hp hc
  change μ[(fun ω=>b n ω*a n ω)|ℱ 0] ω=b n ω*μ[a n|ℱ 0] ω at hp
  rw [hp] at hm
  have hh:=hm.trans (mul_le_mul_of_nonneg_left hc (hbn n ω))
  convert hh using 1 <;> dsimp only [b] <;> ring

theorem actual_reference_cross_series_complete {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (v : ℝ) (hv : 0<v)
    (hw : ∀j,StronglyMeasurable[ℱ (j+1)] (w j))
    (hmean : ∀j,μ[w j|ℱ j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|ℱ j]=ᵐ[μ]fun _=>v)
    {a b d : ℕ} (F : Mat b) (c : Vec b) (hc : ∀i,Summable (fun j=>|((F^j) *ᵥc) i|))
    (r : ℕ → Ω → Vec d) (hr : ∀j i,StronglyMeasurable[ℱ 0] (fun ω=>r j ω i))
    (Q K Cstop Z : ℝ) (hQ : 0≤Q) (hK : 0≤K) (hCstop : 0≤Cstop) (hZ : 0≤Z)
    (hrQ : ∀j ω,‖WithLp.toLp 2 (r j ω)‖≤Q)
    (L H D : Ω → ℝ) (hL : ∀ω,1≤L ω) (hH : ∀ω,L ω≤H ω)
    (hD : ∀ω,0≤D ω) (hDZ : ∀ω,D ω≤Z*L ω)
    (hLm : Measurable[ℱ 0] L) (hHm : Measurable[ℱ 0] H) (hDm : Measurable[ℱ 0] D)
    (R : ℕ → Ω → Matrix (Fin a) (Fin d) ℝ)
    (P : ℕ → Ω → Matrix (Fin a) (Fin b) ℝ)
    (hRm : ∀t i j,StronglyMeasurable[ℱ 0] (fun ω=>R t ω i j))
    (hR : ∀t ω,∀x : Vec d,‖WithLp.toLp 2 (R t ω *ᵥx)‖^2≤
      K^2/(L ω+t)^2*‖WithLp.toLp 2 x‖^2)
    (hP : ∀t ω,∀x : Vec b,‖WithLp.toLp 2 (P t ω *ᵥx)‖^2≤
      K^2/(L ω+t)^2*‖WithLp.toLp 2 x‖^2)
    (e : ℕ → Ω → Vec d) (β : ℕ → Ω → Vec b)
    (keep : ℕ → Ω → Prop) (hkeep : ∀t,MeasurableSet {ω|keep t ω})
    (henergy : ∀t ω,keep t ω→e t ω ⬝ᵥ(referenceGram (fun j : Fin t=>r j.val ω) *ᵥe t ω)≤
      Cstop*(D ω+Real.log (1+(t:ℝ)/H ω)))
    (hbeta : ∀t ω,keep t ω→‖WithLp.toLp 2 (β t ω)‖^2≤
      Cstop*(D ω+Real.log (1+(t:ℝ)/H ω))/(L ω+t))
    (hu : ∀t,AEStronglyMeasurable (fun ω=>
      ‖WithLp.toLp 2 (P t ω *ᵥ(referenceCross (fun j : Fin t=>linearNoiseRun F c w j.val ω)
        (fun j=>r j.val ω) *ᵥe t ω))‖^2+
      ‖WithLp.toLp 2 (R t ω *ᵥ((referenceCross (fun j : Fin t=>linearNoiseRun F c w j.val ω)
        (fun j=>r j.val ω))ᵀ *ᵥβ t ω))‖^2) μ) :
    let u:=fun t ω=>‖WithLp.toLp 2 (P t ω *ᵥ(referenceCross (fun j : Fin t=>linearNoiseRun F c w j.val ω)
        (fun j=>r j.val ω) *ᵥe t ω))‖^2+
      ‖WithLp.toLp 2 (R t ω *ᵥ((referenceCross (fun j : Fin t=>linearNoiseRun F c w j.val ω)
        (fun j=>r j.val ω))ᵀ *ᵥβ t ω))‖^2
    let f:=fun t=>{ω|keep t ω}.indicator (u t)
    let κ:=v*∑i,(∑'j,|((F^j) *ᵥc) i|)^2
    (∀ᵐω∂μ,Summable (fun t=>f t ω)) ∧
    Integrable (fun ω=>∑'t,f t ω) μ ∧
    μ[(fun ω=>∑'t,f t ω)|ℱ 0]≤ᵐ[μ]fun ω=>
      2*Cstop*(κ*K^2*((d:ℝ)+Q^2))*(D ω+1)/L ω := by
  classical
  let C:=fun t ω=>referenceCross (fun j : Fin t=>linearNoiseRun F c w j.val ω) (fun j=>r j.val ω)
  let G:=fun t ω=>referenceGram (fun j : Fin t=>r j.val ω)
  let κ:=v*∑i,(∑'j,|((F^j) *ᵥc) i|)^2
  let γ:=fun t ω=>Matrix.trace (C t ω*gramInverse (G t ω)
    (reference_gram_positive (fun j : Fin t=>r j.val ω)).1*(C t ω)ᵀ)
  let f:=fun t ω=>∑i,∑j,(R t ω*(C t ω)ᵀ) i j^2
  let A:=fun t ω=>K^2*γ t ω+(L ω+t)*f t ω
  let u:=fun t ω=>‖WithLp.toLp 2 (P t ω *ᵥ(C t ω *ᵥe t ω))‖^2+
    ‖WithLp.toLp 2 (R t ω *ᵥ((C t ω)ᵀ *ᵥβ t ω))‖^2
  have hκ:0≤κ:=by dsimp only [κ];positivity
  have hb (t : ℕ):=actual_reference_cross_bounds μ ℱ w v hv hw hmean hvar F c hc r hr
    Q K hQ hK hrQ L hL R hRm hR t
  have hscaled (t : ℕ):Integrable (fun ω=>(L ω+t)*f t ω) μ ∧
      μ[(fun ω=>(L ω+t)*f t ω)|ℱ 0]≤ᵐ[μ]fun _=>κ*K^2*Q^2:=by
    have hrb (j : ℕ) (i : Fin d):∀ω,‖r j ω i‖≤Q:=fun ω=>
      (AuxiliaryDrift.euclidean_coordinate_norm_le (r j ω) i).trans (hrQ j ω)
    have hwb:=innovation_memLp_of_positive_variance μ ℱ w v hv hw hvar
    have hz (j : Fin t) (i : Fin b):MemLp (fun ω=>linearNoiseRun F c w j.val ω i) 2 μ:=by
      have hh:=AuxiliaryCovariance.linear_noise_projection_memLp μ F c (Pi.single i 1) w hwb j.val
      simpa only [single_one_dotProduct] using hh
    have hCm (i : Fin b) (j : Fin d):MemLp (fun ω=>C t ω i j) 2 μ:=
      reference_cross_entry_memLp (ℱ 0) μ (ℱ.le 0) _ _ hz (fun j i=>hr j.val i)
        (fun j i=>⟨Q,hrb j.val i⟩) i j
    exact scaled_frobenius_conditional μ ℱ (R t) (C t) (hRm t) hCm L hLm hL K (κ*K^2*Q^2) hK t (hR t) (hb t).2.2.2
  have hAi (t : ℕ):Integrable (A t) μ:=((hb t).1.const_mul (K^2)).add (hscaled t).1
  have hAn (t : ℕ):0≤ᵐ[μ]A t:=by
    filter_upwards with ω
    exact add_nonneg (mul_nonneg (sq_nonneg _) (gram_dual_energy_nonnegative (G t ω)
      (reference_gram_positive (fun j : Fin t=>r j.val ω)) (C t ω)))
      (mul_nonneg ((by linarith [hL ω] : 0≤L ω).trans (le_add_of_nonneg_right (Nat.cast_nonneg t))) (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>sq_nonneg _))))
  have hAce (t : ℕ):μ[A t|ℱ 0]≤ᵐ[μ]fun _=>κ*K^2*((d:ℝ)+Q^2):=by
    have hadd:=condExp_add ((hb t).1.const_mul (K^2)) (hscaled t).1 (ℱ 0)
    have hmul:=condExp_smul (μ:=μ) (m:=ℱ 0) (K^2) (γ t)
    filter_upwards [hadd,hmul,(hb t).2.1,(hscaled t).2] with ω ha hm hγ hf
    change μ[A t|ℱ 0] ω=μ[(fun ω=>K^2*γ t ω)|ℱ 0] ω+
      μ[(fun ω=>(L ω+t)*f t ω)|ℱ 0] ω at ha
    change μ[(fun ω=>K^2*γ t ω)|ℱ 0] ω=K^2*μ[γ t|ℱ 0] ω at hm
    rw [ha,hm]
    have hg:=mul_le_mul_of_nonneg_left hγ (sq_nonneg K)
    nlinarith
  have hh:=random_stopped_energy_series_complete μ ℱ L H D Cstop (κ*K^2*((d:ℝ)+Q^2)) Z hCstop
    (by positivity) hZ hL hH hD hDZ hLm hHm hDm keep hkeep u A hu
    (fun t=>Eventually.of_forall (fun ω=>add_nonneg (sq_nonneg _) (sq_nonneg _))) hAi hAn hAce ?_
  · simpa only [C,G,κ,u,mul_assoc] using hh
  intro t
  filter_upwards with ω ht
  have hcG:=reference_cross_projection (fun j : Fin t=>linearNoiseRun F c w j.val ω) (fun j=>r j.val ω)
  have hhh:=cross_energy_comparison (G t ω) (reference_gram_positive _) (C t ω) hcG
    (P t ω) (R t ω) (e t ω) (β t ω) (K^2/(L ω+t)^2)
    (Cstop*(D ω+Real.log (1+(t:ℝ)/H ω)))
    (Cstop*(D ω+Real.log (1+(t:ℝ)/H ω))/(L ω+t)) (by positivity)
    (fun y=>by simpa only [←Paper002.coordinate_square_euclidean] using hP t ω y)
    (henergy t ω ht) (by simpa only [←Paper002.coordinate_square_euclidean] using hbeta t ω ht)
  have hx:0<L ω+t:=lt_of_lt_of_le (by linarith [hL ω]:0<L ω) (le_add_of_nonneg_right (Nat.cast_nonneg t))
  convert hhh using 1 <;> dsimp only [u,A,γ,f] <;>
    (try simp only [←Paper002.coordinate_square_euclidean,Paper002.coordinateSquare,←Matrix.mulVec_mulVec]) <;>
    field_simp [ne_of_gt hx] <;> ring

end GramCov.ScoreComparison
