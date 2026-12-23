import Paper.BurstLagMoments
import Paper.B2ResidueUnion
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak GramCov.RecordMeasure FirStoppedScore GuoGlobal GramCov.PredictableClock
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- latex/main.tex:1006-1011: retain the original conditioning time by inserting the initial zero differences.
theorem delayed_noise_cross_sum (w : ℕ → Ω → ℝ) (i j n : ℕ) (ω : Ω) :
    (∑ m∈Finset.range (n+j),delayedNoiseCross w i j m ω)=
      ∑ m∈Finset.range n,w (m+i) ω*w (m+j) ω := by
  rw [Nat.add_comm n j,Finset.sum_range_add]
  have hz : (∑ m∈Finset.range j,delayedNoiseCross w i j m ω)=0:=by
    apply Finset.sum_eq_zero
    intro m hm
    have hmj : ¬j≤m:=Nat.not_le.mpr (Finset.mem_range.mp hm)
    rw [delayedNoiseCross,if_neg hmj]
    rfl
  rw [hz,zero_add]
  apply Finset.sum_congr rfl
  intro m hm
  rw [delayedNoiseCross,if_pos (by omega)]
  congr 2 <;> omega

theorem uniform_delayed_cross_good_probability (v ε η : ℝ) (hv : 0<v) (hε : 0<ε) (hη : 0<η) :
    ∃ R : ℝ,1≤R ∧ ∀ (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ),
      (∀ n,Measurable[F (n+1)] (w n)) →
      (∀ n,μ[(fun ω=>w n ω^2)|F n]=ᵐ[μ]fun _=>v) →
      (∀ n,μ[w n|F n]=ᵐ[μ]fun _=>0) → ∀ i j : ℕ,i<j →
      (fun _=>1-η)≤ᵐ[μ]μ[({ω | ∀ n : ℕ,|∑ m∈Finset.range n,w (m+i) ω*w (m+j) ω|≤
        ε*(n:ℝ)+(R+ε*(j:ℝ))}.indicator (fun _=>(1:ℝ)))|F 0] := by
  obtain ⟨K,hK,hb⟩:=GramCov.LinearMartingale.linear_martingale_tail (μ:=μ) 2 (v^2) ε (by norm_num) le_rfl (sq_nonneg v) hε
  let R:=1+K/η
  have hR : 1≤R:=by dsimp only [R];have hd:=div_nonneg hK hη.le;linarith
  have hR0 : 0<R:=lt_of_lt_of_le zero_lt_one hR
  have hrate : K*R^(1-(2:ℝ))≤η:=by
    norm_num only [show 1-(2:ℝ)= -1 by norm_num,Real.rpow_neg_one]
    rw [←div_eq_mul_inv]
    apply (div_le_iff₀ hR0).mpr
    dsimp only [R]
    have he : η*(K/η)=K:=mul_div_cancel₀ K hη.ne'
    nlinarith only [he,hη]
  refine ⟨R,hR,?_⟩
  intro F w hw hvar hmean i j hij
  obtain ⟨hD,hI,hm,hp⟩:=delayed_noise_cross_properties F w v hv hw hvar hmean i j hij
  have hbad:=(hb F (delayedNoiseCross w i j) hD hI hm hp R hR).trans (ae_of_all μ fun _=>hrate)
  let E:Set Ω:={ω | ∃ n : ℕ,ε*(n:ℝ)+R< |∑ m∈Finset.range n,delayedNoiseCross w i j m ω|}
  have hE : MeasurableSet E:=by
    simp only [E,Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro n
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (Finset.measurable_sum _ fun m hm=>(hD m).mono (F.le (m+1)) le_rfl))
  have hgood:=conditional_good_of_bad (F 0) μ (F.le 0) E hE η hbad
  let G:Set Ω:={ω | ∀ n : ℕ,|∑ m∈Finset.range n,w (m+i) ω*w (m+j) ω|≤ε*(n:ℝ)+(R+ε*(j:ℝ))}
  have hG : MeasurableSet G:=by
    simp only [G,Set.setOf_forall]
    apply MeasurableSet.iInter
    intro n
    exact measurableSet_le (continuous_abs.measurable.comp (Finset.measurable_sum _ fun m hm=>
      ((hw (m+i)).mono (F.le (m+i+1)) le_rfl).mul ((hw (m+j)).mono (F.le (m+j+1)) le_rfl))) measurable_const
  have hsub : Eᶜ⊆G:=by
    intro ω hω n
    have hω':∀m : ℕ,|∑ l∈Finset.range m,delayedNoiseCross w i j l ω|≤ε*(m:ℝ)+R:=by simpa only [E,Set.mem_compl_iff,Set.mem_setOf_eq,not_exists,not_lt] using hω
    have hh:=hω' (n+j)
    rw [delayed_noise_cross_sum,Nat.cast_add] at hh
    nlinarith only [hh]
  have hmono:=condExp_mono (m:=F 0) ((integrable_const (1:ℝ)).indicator hE.compl) ((integrable_const (1:ℝ)).indicator hG)
    (ae_of_all μ fun ω=>by
      by_cases hh:ω∈Eᶜ
      · simp only [Set.indicator_of_mem hh,Set.indicator_of_mem (hsub hh)]
        exact le_rfl
      · rw [Set.indicator_of_notMem hh];exact Set.indicator_nonneg (fun _ _=>zero_le_one) ω)
  exact hgood.trans hmono

theorem uniform_centered_noise_prefix_good_probability (v s K ε η : ℝ)
    (hv : 0<v) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hε : 0<ε) (hη : 0<η) :
    ∃ R : ℝ,0≤R ∧ ∀ (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ),
      (∀ n,Measurable[F (n+1)] (w n)) →
      (∀ n,μ[(fun ω=>w n ω^2)|F n]=ᵐ[μ]fun _=>v) →
      (∀ n,positiveConditionalMoment (F n) μ (fun ω=>ENNReal.ofReal (|w n ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K) →
      (fun _=>1-η)≤ᵐ[μ]μ[({ω | ∀ n : ℕ,|∑ j∈Finset.range n,(w j ω^2-v)|≤ε*(n:ℝ)+R}.indicator (fun _=>(1:ℝ)))|F 0] := by
  obtain ⟨R,hR,hb⟩:=ls_centered_noise_high_probability μ v s K ε η hv hs hs4 hK hε hη
  refine ⟨2*R,by positivity,?_⟩
  intro F w hw hvar hhigh
  have hh:=hb F (fun (_ : ℕ) (_ : Ω)=>(1:ℝ)) w (fun n=>measurable_const) (fun n ω=>zero_le_one) hw hvar hhigh
  have he (ω : Ω) (n : ℕ) : (∑ j∈Finset.range n,(1:ℝ)/(1+1)*(w j ω^2-v))=
      (∑ j∈Finset.range n,(w j ω^2-v))/2:=by rw [Finset.sum_div];apply Finset.sum_congr rfl;intro j hj;ring
  have hE : {ω | ∀ n : ℕ,|∑ j∈Finset.range n,(1:ℝ)/(1+1)*(w j ω^2-v)|≤ε*(∑ j∈Finset.range n,(1:ℝ)/(1+1))+R}=
      {ω | ∀ n : ℕ,|∑ j∈Finset.range n,(w j ω^2-v)|≤ε*(n:ℝ)+2*R}:=by
    ext ω
    simp only [Set.mem_setOf_eq,he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    constructor <;> intro h n <;> have hn:=h n <;> nlinarith only [hn]
  simpa only [hE] using hh
end Paper002.Moment.BurstWindow
