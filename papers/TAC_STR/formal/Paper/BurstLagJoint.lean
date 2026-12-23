import Paper.BurstLagEvents
import Paper.BurstLagQuadratic
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak GramCov.RecordMeasure FirStoppedScore GuoGlobal GramCov.PredictableClock
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- latex/main.tex:1006-1011. The same good event controls every future prefix and every finite lag pair.
theorem shifted_centered_noise_prefix_bound (w : ℕ → ℝ) (v ε R : ℝ) (hε : 0≤ε)
    (hb : ∀ t : ℕ,|∑ n∈Finset.range t,(w n^2-v)|≤ε*(t:ℝ)+R) (i t : ℕ) :
    |(∑ n∈Finset.range t,w (n+i)^2)-v*(t:ℝ)|≤ε*(t:ℝ)+(2*R+2*ε*(i:ℝ)) := by
  have hs : (∑ n∈Finset.range t,(w (n+i)^2-v))=
      (∑ n∈Finset.range (t+i),(w n^2-v))-(∑ n∈Finset.range i,(w n^2-v)):=by
    rw [Nat.add_comm t i,Finset.sum_range_add]
    simp only [Nat.add_comm i,add_sub_cancel_left]
  have hh:=(abs_sub _ _).trans (add_le_add (hb (t+i)) (hb i))
  rw [←hs,Nat.cast_add] at hh
  have he : (∑ n∈Finset.range t,(w (n+i)^2-v))=(∑ n∈Finset.range t,w (n+i)^2)-v*(t:ℝ):=by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm v]
  rw [he] at hh
  nlinarith only [hh]

theorem uniform_future_noise_lag_event (d : ℕ) (hd : 0<d) (v s K ε η : ℝ)
    (hv : 0<v) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hε : 0<ε) (hη : 0<η) :
    ∃ R : ℝ,0<R ∧ ∀ (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ),
      (∀ n,Measurable[F (n+1)] (w n)) →
      (∀ n,μ[(fun ω=>w n ω^2)|F n]=ᵐ[μ]fun _=>v) →
      (∀ n,μ[w n|F n]=ᵐ[μ]fun _=>0) →
      (∀ n,positiveConditionalMoment (F n) μ (fun ω=>ENNReal.ofReal (|w n ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K) →
      ∃ G : Set Ω,MeasurableSet G ∧
        ((fun _=>1-η)≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|F 0]) ∧
        ∀ ω∈G,∀ t : ℕ,(∑ n∈Finset.range t,w n ω^2)≤(v+ε)*(t:ℝ)+R ∧
          ∀ i j : Fin d,|((∑ n∈Finset.range t,w (n+i.val) ω*w (n+j.val) ω)-
            (if i=j then v*(t:ℝ) else 0))|≤ε*(t:ℝ)+R := by
  classical
  let ηc:=η/(2*(d:ℝ)^2)
  have hdc : 0<(d:ℝ):=by exact_mod_cast hd
  have hηc : 0<ηc:=by dsimp only [ηc];positivity
  obtain ⟨Rd,hRd,hdiag⟩:=uniform_centered_noise_prefix_good_probability (μ:=μ) v s K ε (η/2) hv hs hs4 hK hε (by positivity)
  obtain ⟨Rc,hRc,hcross⟩:=uniform_delayed_cross_good_probability (μ:=μ) v ε ηc hv hε hηc
  let R:=1+2*Rd+Rc+3*ε*(d:ℝ)
  have hR : 0<R:=by dsimp only [R];have hRc0:=zero_le_one.trans hRc;positivity
  refine ⟨R,hR,?_⟩
  intro F w hw hvar hmean hhigh
  let Ed:Set Ω:={ω | ∀ n : ℕ,|∑ j∈Finset.range n,(w j ω^2-v)|≤ε*(n:ℝ)+Rd}
  have hEd : MeasurableSet Ed:=by
    simp only [Ed,Set.setOf_forall]
    exact MeasurableSet.iInter fun n=>measurableSet_le (continuous_abs.measurable.comp (Finset.measurable_sum _ fun j hj=>
      ((hw j).mono (F.le (j+1)) le_rfl).pow_const 2 |>.sub_const v)) measurable_const
  let E:Fin d×Fin d→Set Ω:=fun ij=>if ij.1.val < ij.2.val then
    {ω | ∀ n : ℕ,|∑ m∈Finset.range n,w (m+ij.1.val) ω*w (m+ij.2.val) ω|≤ε*(n:ℝ)+(Rc+ε*(ij.2.val:ℝ))} else Set.univ
  have hE (ij : Fin d×Fin d) : MeasurableSet (E ij):=by
    dsimp only [E]
    split_ifs with hij
    · simp only [Set.setOf_forall]
      exact MeasurableSet.iInter fun n=>measurableSet_le (continuous_abs.measurable.comp (Finset.measurable_sum _ fun m hm=>
        ((hw (m+ij.1.val)).mono (F.le (m+ij.1.val+1)) le_rfl).mul ((hw (m+ij.2.val)).mono (F.le (m+ij.2.val+1)) le_rfl))) measurable_const
    · exact MeasurableSet.univ
  have hEp (ij : Fin d×Fin d) : (fun _=>1-ηc)≤ᵐ[μ]μ[(E ij).indicator (fun _=>(1:ℝ))|F 0]:=by
    dsimp only [E]
    split_ifs with hij
    · exact hcross F w hw hvar hmean _ _ hij
    · simp only [Set.indicator_univ,condExp_const (F.le 0)]
      exact ae_of_all μ fun _=>by linarith
  let Ec:Set Ω:={ω | ∀ ij : Fin d×Fin d,ω∈E ij}
  have hEc : MeasurableSet Ec:=by
    simp only [Ec,Set.setOf_forall,Set.setOf_mem_eq]
    exact MeasurableSet.iInter hE
  have hEcP : (fun _=>1-η/2)≤ᵐ[μ]μ[Ec.indicator (fun _=>(1:ℝ))|F 0]:=by
    have hp:=conditional_finset_intersection_lower μ (F 0) (F.le 0) E hE (fun _=>ηc) Finset.univ (fun ij hij=>hEp ij)
    have hηsum : (∑ _ij : Fin d×Fin d,ηc)=η/2:=by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
      dsimp only [ηc]
      push_cast
      field_simp
      <;> ring
    simpa only [Finset.mem_univ,forall_true_left,hηsum,Ec] using hp
  let G:=Ed∩Ec
  have hGP : (fun _=>1-η)≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|F 0]:=by
    have hp:=conditional_intersection_lower (F 0) μ (F.le 0) Ed Ec hEd hEc (η/2) (η/2)
      (hdiag F w hw hvar hhigh) hEcP
    simpa only [show η/2+η/2=η by ring,G] using hp
  refine ⟨G,hEd.inter hEc,hGP,?_⟩
  intro ω hω t
  have hdω:=hω.1
  have hcω:=hω.2
  have hRdiag : Rd≤R:=by
    dsimp only [R]
    have hRc0:=zero_le_one.trans hRc
    nlinarith only [hRd,hRc0,mul_nonneg hε.le hdc.le]
  constructor
  · have ht:= (le_abs_self _).trans (hdω t)
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at ht
    nlinarith only [ht,hRdiag]
  · intro i j
    have hi : (i.val:ℝ)≤(d:ℝ):=by exact_mod_cast i.isLt.le
    have hj : (j.val:ℝ)≤(d:ℝ):=by exact_mod_cast j.isLt.le
    have hRc0:=zero_le_one.trans hRc
    rcases lt_trichotomy i.val j.val with hij|hij|hij
    · have hc:=hcω (i,j)
      dsimp only [E] at hc
      rw [if_pos hij] at hc
      have ht:=hc t
      have hne : i≠j:=by intro h;subst j;omega
      simp only [if_neg hne,sub_zero]
      dsimp only [R]
      nlinarith only [ht,mul_le_mul_of_nonneg_left hj hε.le,hRd,hRc0,mul_nonneg hε.le hdc.le]
    · have heq : i=j:=Fin.ext hij
      subst j
      simp only [if_true,←pow_two]
      have ht:=shifted_centered_noise_prefix_bound (fun n=>w n ω) v ε Rd hε.le hdω i.val t
      dsimp only [R]
      nlinarith only [ht,mul_le_mul_of_nonneg_left hi hε.le,hRd,hRc0,mul_nonneg hε.le hdc.le]
    · have hc:=hcω (j,i)
      dsimp only [E] at hc
      rw [if_pos hij] at hc
      have ht:=hc t
      have hne : i≠j:=by intro h;subst j;omega
      simp only [if_neg hne,sub_zero]
      simp_rw [mul_comm] at ht
      dsimp only [R]
      nlinarith only [ht,mul_le_mul_of_nonneg_left hi hε.le,hRd,hRc0,mul_nonneg hε.le hdc.le]
end Paper002.Moment.BurstWindow
