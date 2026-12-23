import Paper.StableLocalization
import LegacyPaper002.ConditionalUnion
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Data.Nat.Log
set_option autoImplicit false
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

-- Deterministic dyadic cover does not assume any martingale structure of the filtered process.
theorem dyadic_linear_crossing_cover {Ω : Type*} (X : ℕ→Ω→ℝ) (N : ℕ) (hN : 1≤N)
    (η R : ℝ) (hη : 0<η) (hR : 0≤R) :
    {ω|∃t : ℕ,η*t+R<X t ω}⊆
      {ω|R<Doob.runMax X N ω}∪
        ⋃k : ℕ,{ω|η*((2:ℝ)^k*N)<Doob.runMax X (2^(k+1)*N) ω} := by
  rintro ω ⟨t,ht⟩
  by_cases htN : t≤N
  · left
    exact (lt_of_le_of_lt (le_add_of_nonneg_left (mul_nonneg hη.le (Nat.cast_nonneg t))) ht).trans_le
      (le_sup' (fun j=>X j ω) (mem_range.mpr (Nat.lt_succ_of_le htN)))
  · right
    have hex : ∃k : ℕ,t≤2^k*N := ⟨t,by
      exact t.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (by omega))⟩
    let k:=Nat.find hex
    have hk : t≤2^k*N:=Nat.find_spec hex
    have hk0 : k≠0:=by intro he;rw [he,pow_zero,one_mul] at hk;exact htN hk
    obtain ⟨j,hkj⟩:=Nat.exists_eq_succ_of_ne_zero hk0
    have hk' : t≤2^(j+1)*N:=by simpa only [hkj] using hk
    have hj : 2^j*N<t := by
      apply Nat.lt_of_not_ge
      intro hle
      exact Nat.find_min hex (by change j<k;rw [hkj];exact Nat.lt_succ_self j) hle
    apply Set.mem_iUnion.mpr
    refine ⟨j,?_⟩
    have hjR : η*((2:ℝ)^j*N)<η*t+R := by
      have hjreal : ((2:ℝ)^j*N)<(t:ℝ):=by exact_mod_cast hj
      exact (mul_lt_mul_of_pos_left hjreal hη).trans_le (le_add_of_nonneg_right hR)
    exact (hjR.trans ht).trans_le
      (le_sup' (fun n=>X n ω) (mem_range.mpr (Nat.lt_succ_of_le hk')))

theorem conditional_max_square_tail {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (X : ℕ→Ω→ℝ) (hX : ∀t,Measurable (X t)) (K : ℝ) (hK : 0≤K)
    (hmax : ∀N,positiveConditionalMoment m μ
      (fun ω=>ENNReal.ofReal ((Doob.runMax X N ω)^2))≤ᵐ[μ]fun _=>ENNReal.ofReal (K*N))
    (N : ℕ) (A : ℝ) (hA : 0<A) :
    μ[({ω|A<Doob.runMax X N ω}).indicator (fun _=>(1:ℝ))|m]≤ᵐ[μ]
      fun _=>K*N/A^2 := by
  have hM : Measurable (Doob.runMax X N):=Finset.measurable_range_sup'' (fun t _=>hX t)
  apply GramCov.LinearMartingale.conditional_tail_of_subset m μ hm _ (hM.pow_const 2).ennreal_ofReal _
    (measurableSet_lt measurable_const hM) (A^2) (K*N) (sq_pos_of_pos hA) (by positivity) _ (hmax N)
  intro ω hω
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ hA.le hω.le 2

-- main.tex419–423: dyadic Markov bounds yield the original 1/R scale.
theorem conditional_linear_crossing_of_maximal_square {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (X : ℕ→Ω→ℝ) (hX : ∀t,Measurable (X t)) (K η : ℝ) (hK : 0≤K) (hη : 0<η)
    (hmax : ∀N,positiveConditionalMoment m μ
      (fun ω=>ENNReal.ofReal ((Doob.runMax X N ω)^2))≤ᵐ[μ]fun _=>ENNReal.ofReal (K*N))
    (R : ℝ) (hR : 1≤R) :
    μ[({ω|∃t : ℕ,η*t+R<X t ω}).indicator (fun _=>(1:ℝ))|m]≤ᵐ[μ]
      fun _=>((2+4/η^2)*K)/R := by
  classical
  let N:=Nat.ceil R
  have hR0 : 0<R:=lt_of_lt_of_le zero_lt_one hR
  have hRN : R≤(N:ℝ):=Nat.le_ceil R
  have hN : 1≤N := by exact_mod_cast (hR.trans hRN)
  have hN0 : 0<(N:ℝ):=lt_of_lt_of_le hR0 hRN
  have hNR : (N:ℝ)≤2*R := by
    have hc:=Nat.ceil_lt_add_one hR0.le
    change (N:ℝ)<R+1 at hc
    linarith
  let E : ℕ→Set Ω
    | 0=>{ω|R<Doob.runMax X N ω}
    | k+1=>{ω|η*((2:ℝ)^k*N)<Doob.runMax X (2^(k+1)*N) ω}
  let a : ℕ→ℝ
    | 0=>2*K/R
    | k+1=>(2*K/(η^2*R))*(1/2:ℝ)^k
  let B:=((2+4/η^2)*K)/R
  have hM (n : ℕ) : Measurable (Doob.runMax X n):=Finset.measurable_range_sup'' (fun t _=>hX t)
  have hE (k : ℕ) : MeasurableSet (E k) := by
    cases k <;> exact measurableSet_lt measurable_const (hM _)
  have hb (k : ℕ) : μ[(E k).indicator (fun _=>(1:ℝ))|m]≤ᵐ[μ]fun _=>a k := by
    cases k with
    | zero =>
      have hh:=conditional_max_square_tail m μ hm X hX K hK hmax N R hR0
      filter_upwards [hh] with ω hh
      refine hh.trans ?_
      change K*N/R^2≤2*K/R
      apply (div_le_iff₀ (sq_pos_of_pos hR0)).mpr
      have he : (2*K/R)*R^2=2*K*R:=by field_simp <;> ring
      rw [he]
      nlinarith [mul_le_mul_of_nonneg_left hNR hK]
    | succ k =>
      have hpow : 0<(2:ℝ)^k:=by positivity
      have hh:=conditional_max_square_tail m μ hm X hX K hK hmax (2^(k+1)*N)
        (η*((2:ℝ)^k*N)) (by positivity)
      filter_upwards [hh] with ω hh
      refine hh.trans ?_
      change K*(2^(k+1)*N : ℕ)/(η*((2:ℝ)^k*N))^2≤
        (2*K/(η^2*R))*(1/2:ℝ)^k
      have he : K*(2^(k+1)*N : ℕ)/(η*((2:ℝ)^k*N))^2=
          (2*K/(η^2*(N:ℝ)))*(1/2:ℝ)^k := by
        push_cast
        rw [pow_succ,div_pow,one_pow]
        field_simp
        <;> ring
      rw [he]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hRN (sq_nonneg η)
  have hsum : ∀(n : ℕ) (ω : Ω),∑k∈range n,a k≤B := by
    intro n ω
    cases n with
    | zero =>simp only [range_zero,sum_empty];dsimp [B];positivity
    | succ n =>
      rw [sum_range_succ',add_comm]
      change 2*K/R+(∑k∈range n,(2*K/(η^2*R))*(1/2:ℝ)^k)≤B
      rw [←mul_sum]
      have hg : (∑k∈range n,(1/2:ℝ)^k)≤2 := by
        have hh:=(summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
          (by norm_num : (1/2:ℝ)<1)).sum_le_tsum (range n) (fun k _=>by positivity)
        have he : (∑'k : ℕ,(1/2:ℝ)^k)=2:=by
          rw [tsum_geometric_of_abs_lt_one (by norm_num : |(1/2:ℝ)|<1)]
          norm_num
        simpa only [he] using hh
      have hh:=mul_le_mul_of_nonneg_left hg (by positivity : 0≤2*K/(η^2*R))
      dsimp only [B]
      have he : 2*K/R+(2*K/(η^2*R))*2=((2+4/η^2)*K)/R:=by field_simp <;> ring
      rw [←he]
      linarith
  have hu:=conditional_union_bound m μ hm E hE (fun k _=>a k) (fun _=>B)
    (fun _=>integrable_const _) (integrable_const _) stronglyMeasurable_const hb hsum
  have htarget : MeasurableSet {ω|∃t : ℕ,η*t+R<X t ω}:=by
    simp only [Set.setOf_exists]
    exact MeasurableSet.iUnion (fun t=>measurableSet_lt measurable_const (hX t))
  have hsub : {ω|∃t : ℕ,η*t+R<X t ω}⊆⋃k,E k := by
    intro ω hω
    have hc:=dyadic_linear_crossing_cover X N hN η R hη hR0.le hω
    rcases hc with hc|hc
    · exact Set.mem_iUnion.mpr ⟨0,hc⟩
    · obtain ⟨k,hk⟩:=Set.mem_iUnion.mp hc
      exact Set.mem_iUnion.mpr ⟨k+1,hk⟩
  have hmono:=condExp_mono (μ:=μ) (m:=m)
    ((integrable_const (1:ℝ)).indicator htarget)
    ((integrable_const (1:ℝ)).indicator (MeasurableSet.iUnion hE))
    (ae_of_all μ (fun ω=>Set.indicator_le_indicator_of_subset hsub (fun _=>zero_le_one) ω))
  exact hmono.trans hu

end GramCov.StableEstimates
