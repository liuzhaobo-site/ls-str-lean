import LegacyPaper002.EndpointFinal
import Paper.LSProbability

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GenuineNoise GuoGlobal GuoEndpoint

theorem conditional_good_event_markov {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m≤mΩ)
    (X : Ω → ℝ) (hX : Measurable[mΩ] X) (hXi : Integrable X μ)
    (hX0 : ∀ ω,0≤X ω) (B C : ℝ) (hB : 0<B)
    (hbound : μ[X|m]≤ᵐ[μ] fun _ => C) :
    (fun _ => 1-C/B)≤ᵐ[μ] μ[({ω | X ω≤B}.indicator (fun _ => (1:ℝ)))|m] := by
  letI : MeasurableSpace Ω := mΩ
  let G := {ω | X ω≤B}
  have hG : MeasurableSet G := measurableSet_le hX measurable_const
  have hI : Integrable (G.indicator (fun _ => (1:ℝ))) μ := (integrable_const _).indicator hG
  have hp : (fun ω => B-X ω)≤ᵐ[μ] B • G.indicator (fun _ => (1:ℝ)) :=
    Filter.Eventually.of_forall fun ω => by
      by_cases hω : ω∈G
      · rw [Pi.smul_apply,Set.indicator_of_mem hω,smul_eq_mul,mul_one]
        linarith [hX0 ω]
      · rw [Pi.smul_apply,Set.indicator_of_notMem hω,smul_eq_mul,mul_zero]
        have hn : B<X ω := lt_of_not_ge hω
        linarith
  have hc := condExp_mono (m:=m) ((integrable_const B).sub hXi) (hI.smul B) hp
  filter_upwards [hc,condExp_sub (integrable_const B) hXi m,
    condExp_smul B (G.indicator (fun _ => (1:ℝ))) m,hbound] with ω hc hs hm' hb
  rw [hs,hm',condExp_const hm] at hc
  change B-μ[X|m] ω≤B*μ[G.indicator (fun _ => (1:ℝ))|m] ω at hc
  apply (mul_le_mul_left hB).mp
  have heq : B*(1-C/B)=B-C := by field_simp
  rw [heq]
  linarith

theorem conditional_window_square_sum {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hi : ∀ j,Integrable (fun ω => w j ω^2) μ) (v : ℝ)
    (hv : ∀ j,μ[(fun ω => w j ω^2)|F j]=ᵐ[μ] fun _ => v) (n d : ℕ) :
    μ[(fun ω => ∑ j∈Finset.range d,w (n+j) ω^2)|F n]=ᵐ[μ] fun _ => (d:ℝ)*v := by
  have hterm (j : ℕ) : μ[(fun ω => w (n+j) ω^2)|F n]=ᵐ[μ] fun _ => v := by
    have ht := condExp_condExp_of_le (μ:=μ) (f:=fun ω => w (n+j) ω^2)
      (F.mono (Nat.le_add_right n j)) (F.le (n+j))
    have he := condExp_congr_ae (m:=F n) (hv (n+j))
    exact ht.symm.trans (he.trans (Filter.EventuallyEq.of_eq (condExp_const (F.le n) v)))
  have hs := condExp_finset_sum (μ:=μ) (s:=Finset.range d) (fun j _ => hi (n+j)) (F n)
  have hfun : (∑ j∈Finset.range d,(fun ω => w (n+j) ω^2))=(fun ω => ∑ j∈Finset.range d,w (n+j) ω^2) := by
    funext ω
    exact Finset.sum_apply ω (Finset.range d) _
  rw [hfun] at hs
  have hall : ∀ᵐ ω ∂μ,∀ j,μ[(fun ω => w (n+j) ω^2)|F n] ω=v := ae_all_iff.mpr hterm
  filter_upwards [hs,hall] with ω hs hall
  rw [hs]
  simp only [Finset.sum_apply,hall,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem source_burst_noise_event {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hw : ∀ j,Measurable[F (j+1)] (w j)) (σ : ℝ) (hσ : 0<σ^2)
    (hvar : ∀ j,positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal (w j ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2)) (n d : ℕ) (hd : 0<d) :
    MeasurableSet[F (n+d)] {ω | (∑ j∈Finset.range d,w (n+j) ω^2)≤4*(d:ℝ)*σ^2} ∧
    (fun _ => (3:ℝ)/4)≤ᵐ[μ]
      μ[({ω | (∑ j∈Finset.range d,w (n+j) ω^2)≤4*(d:ℝ)*σ^2}.indicator
        (fun _ => (1:ℝ)))|F n] := by
  have hwg (j : ℕ) : Measurable (w j) := (hw j).mono (F.le (j+1)) le_rfl
  have hi (j : ℕ) := genuine_variance_integrable μ F (w j) (hwg j) j σ (hvar j)
  have hv (j : ℕ) : μ[(fun ω => w j ω^2)|F j]=ᵐ[μ] fun _ => σ^2 :=
    positive_constant_to_condExp (F j) μ (F.le j) _ ((hwg j).pow_const 2) (hi j).2
      (ae_of_all μ fun _ => sq_nonneg _) (σ^2) (sq_nonneg _) (hvar j)
  have hsum : Measurable[F (n+d)] (fun ω => ∑ j∈Finset.range d,w (n+j) ω^2) :=
    Finset.measurable_fun_sum (Finset.range d) fun j hj =>
      ((hw (n+j)).mono (F.mono (by have hh := Finset.mem_range.mp hj;omega)) le_rfl).pow_const 2
  have hB : 0<4*(d:ℝ)*σ^2 := mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hd)) hσ
  have hp := conditional_good_event_markov μ (F n) (F.le n) _
    (hsum.mono (F.le (n+d)) le_rfl) (integrable_finset_sum (Finset.range d) fun j _ => (hi (n+j)).2)
    (fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _) (4*(d:ℝ)*σ^2) ((d:ℝ)*σ^2) hB
    (conditional_window_square_sum μ F w (fun j => (hi j).2) (σ^2) hv n d).le
  have hσ0 : σ≠0 := by intro hz;rw [hz] at hσ;norm_num at hσ
  have heq : 1-(d:ℝ)*σ^2/(4*(d:ℝ)*σ^2)=(3:ℝ)/4 := by
    field_simp [hσ0,ne_of_gt (Nat.cast_pos.mpr hd : (0:ℝ)<(d:ℝ))]
    ring
  exact ⟨measurableSet_le hsum measurable_const,by simpa only [heq] using hp⟩


theorem source_burst_noise_versions {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hw : ∀ j,Measurable[F (j+1)] (w j)) (σ : ℝ) (hσ : 0<σ^2)
    (hvar : ∀ j,positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal (w j ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2)) (d : ℕ) (hd : 0<d) :
    ∀ᵐ ω ∂μ,∀ n,(3:ℝ)/4≤
      μ[({x | (∑ j∈Finset.range d,w (n+j) x^2)≤4*(d:ℝ)*σ^2}.indicator
        (fun _ => (1:ℝ)))|F n] ω := by
  exact ae_all_iff.mpr fun n => (source_burst_noise_event μ F w hw σ hσ hvar n d hd).2

theorem closed_energy_step_upper (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (hA₀ : s₀.1.2.PosDef) (r w : ℕ → ℝ) (n : ℕ)
    (hgain : closedGain p q (closedRun p q truth s₀ r w n)≠0) :
    energy (closedRun p q truth s₀ r w (n+1)).1.2 ((closedRun p q truth s₀ r w (n+1)).1.1-truth)≤
      energy (closedRun p q truth s₀ r w n).1.2 ((closedRun p q truth s₀ r w n).1.1-truth)+w n^2 := by
  have hh := closed_energy_identity p q truth s₀ hA₀ r w n hgain
  have hd := denominator_positive (closedRun p q truth s₀ r w n).1.2
    (closedTrajectory p q truth s₀ r w n) (closed_information_positive p q truth s₀ hA₀ r w n)
  have hn := div_nonneg (sq_nonneg (closedResidual p q truth s₀ r w n+w n)) hd.le
  linarith

theorem closed_energy_window_bound (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (hA₀ : s₀.1.2.PosDef) (r w : ℕ → ℝ)
    (hgain : ∀ n,closedGain p q (closedRun p q truth s₀ r w n)≠0) (n k : ℕ) :
    energy (closedRun p q truth s₀ r w (n+k)).1.2 ((closedRun p q truth s₀ r w (n+k)).1.1-truth)≤
      energy (closedRun p q truth s₀ r w n).1.2 ((closedRun p q truth s₀ r w n).1.1-truth)+
        ∑ j∈Finset.range k,w (n+j)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := closed_energy_step_upper p q truth s₀ hA₀ r w (n+k) (hgain (n+k))
    simpa only [Finset.sum_range_succ,Nat.add_assoc,add_assoc] using hh.trans (add_le_add_right ih (w (n+k)^2))

theorem closed_energy_on_burst_event (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (hA₀ : s₀.1.2.PosDef) (r w : ℕ → ℝ)
    (hgain : ∀ n,closedGain p q (closedRun p q truth s₀ r w n)≠0) (n d : ℕ) (σ : ℝ)
    (hnoise : (∑ j∈Finset.range d,w (n+j)^2)≤4*(d:ℝ)*σ^2) :
    ∀ k≤d,energy (closedRun p q truth s₀ r w (n+k)).1.2 ((closedRun p q truth s₀ r w (n+k)).1.1-truth)≤
      energy (closedRun p q truth s₀ r w n).1.2 ((closedRun p q truth s₀ r w n).1.1-truth)+4*(d:ℝ)*σ^2 := by
  intro k hk
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    (fun j _ _ => sq_nonneg (w (n+j)))
  exact (closed_energy_window_bound p q truth s₀ hA₀ r w hgain n k).trans
    (add_le_add_left (hsum.trans hnoise) _)

theorem selected_input_controls_later_gain (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (hA₀ : s₀.1.2.PosDef) (r w : ℕ → ℝ) (n N : ℕ) (hnN : n<N) :
    (closedInput p q (closedRun p q truth s₀ r w n) (r n))^2*
      (closedGain p q (closedRun p q truth s₀ r w N)-truth (Fin.natAdd p 0))^2≤
      2*(1+GuoBursts.physicalHistorySquare p q (closedRun p q truth s₀ r w n)*matrixAbsSum s₀.1.2⁻¹)*
        energy (closedRun p q truth s₀ r w N).1.2 ((closedRun p q truth s₀ r w N).1.1-truth) := by
  let run := fun j => closedRun p q truth s₀ r w j
  let φ := closedTrajectory p q truth s₀ r w
  let e := (run N).1.1-truth
  let V := energy (run N).1.2 e
  let M := matrixAbsSum s₀.1.2⁻¹
  let u := closedInput p q (run n) (r n)
  have hM : 0≤M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hprior : energy s₀.1.2 e≤V := by
    dsimp only [V,run]
    simp only [closed_information,energy,information_quadratic]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have he : coordinateSquare e≤M*V := (coordinate_square_energy_bound s₀.1.2 hA₀ e).trans
    (mul_le_mul_of_nonneg_left hprior hM)
  have hpred : (φ n ⬝ᵥe)^2≤V := by
    have hh := fixed_endpoint_prediction_bound s₀.1.2 φ hA₀ N n e hnN
    simpa only [φ,←closed_information,V,run] using hh
  have hhist := GuoBursts.physical_history_square_nonneg p q (run n)
  have hdot : (closedRegressor p q (run n) 0 ⬝ᵥe)^2≤GuoBursts.physicalHistorySquare p q (run n)*(M*V) := by
    have hh := dot_product_abs_le_euclidean (closedRegressor p q (run n) 0) e
    have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs,mul_pow,←coordinate_square_euclidean,←coordinate_square_euclidean,
      GuoBursts.closed_regressor_square_decomposition] at hs
    simp only [zero_pow (by decide : (2:ℕ)≠0),add_zero] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left he hhist)
  have hprod : (u*e (Fin.natAdd p 0))^2≤2*((φ n ⬝ᵥe)^2+(closedRegressor p q (run n) 0 ⬝ᵥe)^2) := by
    change _≤2*((closedRegressor p q (run n) u ⬝ᵥe)^2+_)
    rw [closed_regressor_affine]
    nlinarith [sq_nonneg (u*e (Fin.natAdd p 0)+2*(closedRegressor p q (run n) 0 ⬝ᵥe))]
  change u^2*(e (Fin.natAdd p 0))^2≤2*(1+GuoBursts.physicalHistorySquare p q (run n)*M)*V
  rw [← mul_pow]
  nlinarith only [hprod,hpred,hdot]


theorem push_history_square_bound (v : ℕ → ℝ) (x : ℝ) (m : ℕ) :
    (∑ i : Fin m,(pushHistory x v i.val)^2)≤x^2+∑ i : Fin m,(v i.val)^2 := by
  cases m with
  | zero => simpa only [Fin.sum_univ_zero,add_zero] using sq_nonneg x
  | succ m =>
    have hpre : (∑ i : Fin m,(v i.val)^2)≤∑ i : Fin (m+1),(v i.val)^2 := by
      rw [Fin.sum_univ_castSucc]
      simpa only [Fin.coe_castSucc] using le_add_of_nonneg_right (sq_nonneg (v m))
    rw [Fin.sum_univ_succ]
    simpa only [Fin.val_zero,Fin.val_succ,pushHistory] using add_le_add_left hpre (x^2)

theorem closed_step_physical_history_bound (p q : ℕ) (truth : Vec (p+(q+1)))
    (s : ClosedState p q) (r w : ℝ) :
    GuoBursts.physicalHistorySquare p q (closedStep p q truth s r w)≤
      (1+2*coordinateSquare truth)*coordinateSquare (closedPhi p q s r)+2*w^2 := by
  let φ := closedPhi p q s r
  let u := closedInput p q s r
  let y := φ ⬝ᵥtruth+w
  have hy := push_history_square_bound s.2.1 y p
  have hu := push_history_square_bound s.2.2 u q
  have hrec : GuoBursts.physicalHistorySquare p q (closedStep p q truth s r w)≤
      y^2+coordinateSquare φ := by
    have hdec := GuoBursts.closed_regressor_square_decomposition p q s u
    change coordinateSquare φ=GuoBursts.physicalHistorySquare p q s+u^2 at hdec
    change (∑ i : Fin p,(pushHistory y s.2.1 i.val)^2)+(∑ i : Fin q,(pushHistory u s.2.2 i.val)^2)≤_
    dsimp only [GuoBursts.physicalHistorySquare] at hdec
    linarith only [hy,hu,hdec]
  have hc := dot_product_abs_le_euclidean φ truth
  have hs := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs,mul_pow,←coordinate_square_euclidean,←coordinate_square_euclidean] at hs
  have hysq : y^2≤2*coordinateSquare truth*coordinateSquare φ+2*w^2 := by
    dsimp [y]
    nlinarith only [hs,sq_nonneg (φ ⬝ᵥtruth-w)]
  change _≤(1+2*coordinateSquare truth)*coordinateSquare φ+2*w^2
  nlinarith only [hrec,hysq]

theorem closed_physical_history_prefix_bound (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ) :
    GuoBursts.physicalHistorySquare p q (closedRun p q truth s₀ r w (n+1))≤
      (1+2*coordinateSquare truth)*prefixSquareMax (closedTrajectory p q truth s₀ r w) (n+1)+2*w n^2 := by
  have hh := closed_step_physical_history_bound p q truth (closedRun p q truth s₀ r w n) (r n) (w n)
  have hc := coordinate_le_prefix_max (closedTrajectory p q truth s₀ r w) (n+1) n (Nat.lt_succ_self n)
  have hC : 0≤1+2*coordinateSquare truth := by
    have hq : 0≤coordinateSquare truth := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left hc hC) _)

theorem later_gain_on_burst_event (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (hA₀ : s₀.1.2.PosDef) (r w : ℕ → ℝ)
    (hgain : ∀ n,closedGain p q (closedRun p q truth s₀ r w n)≠0) (n d : ℕ) (σ : ℝ)
    (hnoise : (∑ j∈Finset.range d,w (n+j)^2)≤4*(d:ℝ)*σ^2) :
    ∀ k,1≤k → k≤d →
      (closedInput p q (closedRun p q truth s₀ r w n) (r n))^2*
        (closedGain p q (closedRun p q truth s₀ r w (n+k))-truth (Fin.natAdd p 0))^2≤
        2*(1+GuoBursts.physicalHistorySquare p q (closedRun p q truth s₀ r w n)*matrixAbsSum s₀.1.2⁻¹)*
          (energy (closedRun p q truth s₀ r w n).1.2 ((closedRun p q truth s₀ r w n).1.1-truth)+4*(d:ℝ)*σ^2) := by
  intro k hk hkd
  have hh := selected_input_controls_later_gain p q truth s₀ hA₀ r w n (n+k) (by omega)
  have hV := closed_energy_on_burst_event p q truth s₀ hA₀ r w hgain n d σ hnoise k hkd
  have hM : 0≤matrixAbsSum s₀.1.2⁻¹ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC : 0≤2*(1+GuoBursts.physicalHistorySquare p q (closedRun p q truth s₀ r w n)*matrixAbsSum s₀.1.2⁻¹) :=
    mul_nonneg (by norm_num) (by have hh := GuoBursts.physical_history_square_nonneg p q (closedRun p q truth s₀ r w n);positivity)
  exact hh.trans (mul_le_mul_of_nonneg_left hV hC)

end Paper002.Moment.BurstWindow
