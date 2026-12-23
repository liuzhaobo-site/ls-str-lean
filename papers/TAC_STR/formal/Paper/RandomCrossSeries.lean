import Paper.RetainedPerturbation
import Paper.CrossEnergy
set_option autoImplicit false
namespace GramCov.ScoreComparison
open Matrix RLS Real MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators MatrixOrder ProbabilityTheory

theorem random_stopped_energy_series {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
  apply conditional_random_cross_series (ℱ 0) μ (ℱ.le 0) L H D (K*κ) (mul_nonneg hK hκ)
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

theorem conditional_random_threshold {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (J L D : Ω → ℝ) (C ε : ℝ) (hε : 0<ε) (hL : ∀ω,1≤L ω)
    (hLm : Measurable[ℱ 0] L) (hJ : Integrable J μ) (hJn : 0≤ᵐ[μ]J)
    (hce : μ[J|ℱ 0]≤ᵐ[μ]fun ω=>C*(D ω+1)/L ω)
    (E : Set Ω) (hE : MeasurableSet E)
    (hsub : ∀ᵐω∂μ,ω∈E→ε*L ω≤J ω) :
    μ[E.indicator (fun _=>(1:ℝ))|ℱ 0]≤ᵐ[μ]
      fun ω=>C*(D ω+1)/(ε*(L ω)^2) := by
  let a:=fun ω=>1/(ε*L ω)
  have ha:StronglyMeasurable[ℱ 0] a:=by
    letI : MeasurableSpace Ω:=ℱ 0
    exact (by dsimp only [a];fun_prop : Measurable a).stronglyMeasurable
  have hap (ω : Ω):0≤a ω:=by dsimp only [a];have h:=hL ω;positivity
  have hab (ω : Ω):‖a ω‖≤1/ε:=by
    rw [Real.norm_of_nonneg (hap ω)]
    apply one_div_le_one_div_of_le hε
    nlinarith [hL ω]
  have hi:Integrable (fun ω=>a ω*J ω) μ:=hJ.bdd_mul
    (ha.mono (ℱ.le 0)).aestronglyMeasurable ⟨1/ε,hab⟩
  have hdom:E.indicator (fun _=>(1:ℝ))≤ᵐ[μ]fun ω=>a ω*J ω:=by
    filter_upwards [hJn,hsub] with ω hn hs
    by_cases hh:ω∈E
    · rw [Set.indicator_of_mem hh]
      have hx:0<ε*L ω:=mul_pos hε (by linarith [hL ω])
      exact (show 1=a ω*(ε*L ω) by dsimp only [a];field_simp [ne_of_gt hε,ne_of_gt (by linarith [hL ω]:0<L ω)]).trans_le
        (mul_le_mul_of_nonneg_left (hs hh) (hap ω))
    · rw [Set.indicator_of_notMem hh]
      exact mul_nonneg (hap ω) hn
  have hm:=condExp_mono (m:=ℱ 0) ((integrable_const (1:ℝ)).indicator hE) hi hdom
  have hp:=condExp_stronglyMeasurable_mul_of_bound (ℱ.le 0) ha hJ (1/ε) (Eventually.of_forall hab)
  filter_upwards [hm,hp,hce] with ω hm hp hc
  change μ[(fun ω=>a ω*J ω)|ℱ 0] ω=a ω*μ[J|ℱ 0] ω at hp
  rw [hp] at hm
  have hh:=hm.trans (mul_le_mul_of_nonneg_left hc (hap ω))
  convert hh using 1 <;> dsimp only [a] <;> field_simp <;> ring

end GramCov.ScoreComparison
