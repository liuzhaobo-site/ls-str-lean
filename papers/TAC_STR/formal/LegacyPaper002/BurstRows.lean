import LegacyPaper002.BurstWindow

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GenuineNoise GuoGlobal GuoEndpoint

theorem closed_parameter_error_square_bound (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (hA₀ : s₀.1.2.PosDef) (r w : ℕ → ℝ) (N : ℕ) :
    coordinateSquare ((closedRun p q truth s₀ r w N).1.1-truth)≤matrixAbsSum s₀.1.2⁻¹*
      energy (closedRun p q truth s₀ r w N).1.2 ((closedRun p q truth s₀ r w N).1.1-truth) := by
  have hM : 0≤matrixAbsSum s₀.1.2⁻¹ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply (coordinate_square_energy_bound s₀.1.2 hA₀ _).trans
  apply mul_le_mul_of_nonneg_left _ hM
  simp only [energy,closed_information,information_quadratic]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem closed_estimate_square_bound (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (hA₀ : s₀.1.2.PosDef) (r w : ℕ → ℝ) (N : ℕ) :
    coordinateSquare (closedRun p q truth s₀ r w N).1.1≤
      2*matrixAbsSum s₀.1.2⁻¹*energy (closedRun p q truth s₀ r w N).1.2
        ((closedRun p q truth s₀ r w N).1.1-truth)+2*coordinateSquare truth := by
  let x := (closedRun p q truth s₀ r w N).1.1
  have hh := coordinate_square_sub_bound (x-truth) (-truth)
  have heq : (x-truth)-(-truth)=x := by ext i;simp
  have hneg : coordinateSquare (-truth)=coordinateSquare truth := by simp [coordinateSquare]
  rw [heq,hneg] at hh
  have hb := closed_parameter_error_square_bound p q truth s₀ hA₀ r w N
  dsimp only [x] at hh
  linarith

theorem burst_gain_closeness (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (hA₀ : s₀.1.2.PosDef) (r w : ℕ → ℝ)
    (hgain : ∀ n,closedGain p q (closedRun p q truth s₀ r w n)≠0) (n d : ℕ) (σ : ℝ)
    (hb : truth (Fin.natAdd p 0)≠0)
    (hU : 1≤(closedInput p q (closedRun p q truth s₀ r w n) (r n))^2)
    (hnoise : (∑ j∈Finset.range d,w (n+j)^2)≤4*(d:ℝ)*σ^2)
    (hsmall : 2*(1+GuoBursts.physicalHistorySquare p q (closedRun p q truth s₀ r w n)*matrixAbsSum s₀.1.2⁻¹)*
      (energy (closedRun p q truth s₀ r w n).1.2 ((closedRun p q truth s₀ r w n).1.1-truth)+4*(d:ℝ)*σ^2)≤
      (truth (Fin.natAdd p 0)^2/16)*(closedInput p q (closedRun p q truth s₀ r w n) (r n))^2) :
    ∀ k,1≤k → k≤d →
      |closedGain p q (closedRun p q truth s₀ r w (n+k))-truth (Fin.natAdd p 0)| < |truth (Fin.natAdd p 0)|/2 := by
  intro k hk hkd
  have hh := (later_gain_on_burst_event p q truth s₀ hA₀ r w hgain n d σ hnoise k hk hkd).trans hsmall
  have hUpos : 0<(closedInput p q (closedRun p q truth s₀ r w n) (r n))^2 := lt_of_lt_of_le zero_lt_one hU
  have hsq : (closedGain p q (closedRun p q truth s₀ r w (n+k))-truth (Fin.natAdd p 0))^2≤truth (Fin.natAdd p 0)^2/16 := by
    apply (mul_le_mul_left hUpos).mp
    simpa only [mul_comm] using hh
  by_contra hbad
  have hp := pow_le_pow_left₀ (div_nonneg (abs_nonneg (truth (Fin.natAdd p 0))) (by norm_num)) (le_of_not_gt hbad) 2
  rw [sq_abs] at hp
  nlinarith [sq_abs (truth (Fin.natAdd p 0)),sq_pos_of_ne_zero hb]

theorem finite_window_row_bound (A B P D H C₀ : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hP : 0≤P) (hD : 0≤D) (hH : 0≤H) (hC₀ : 0≤C₀) (d : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (κ U : ℝ) (S V : ℕ → ℝ),1≤κ → 1≤U →
      S 0≤H*U → V 0≤C₀*U →
      (∀ j<d,S (j+1)≤P*V j+D) →
      (∀ j,1≤j → j<d → V j≤A*κ*S j+B) →
      (∀ j<d,V j≤C*U*κ^j) ∧ S d≤C*U*κ^(d-1) := by
  induction d with
  | zero =>
    refine ⟨H+C₀+1,by positivity,fun κ U S V hκ hU hS hV hstep hrow => ?_⟩
    refine ⟨fun j hj => (Nat.not_lt_zero j hj).elim,?_⟩
    simpa only [Nat.zero_sub,pow_zero,mul_one] using hS.trans (mul_le_mul_of_nonneg_right (by linarith : H≤H+C₀+1) (zero_le_one.trans hU))
  | succ d ih =>
    obtain ⟨C,hC,hCb⟩ := ih
    let J := C₀+A*C+B
    have hJ : 0≤J := by dsimp [J];positivity
    let Q := 1+C+J+P*J+D
    have hQ : 0<Q := by dsimp [Q];positivity
    refine ⟨Q,hQ,fun κ U S V hκ hU hS hV hstep hrow => ?_⟩
    have hκ0 : 0≤κ := zero_le_one.trans hκ
    have hU0 : 0≤U := zero_le_one.trans hU
    obtain ⟨hold,hstate⟩ := hCb κ U S V hκ hU hS hV
      (fun j hj => hstep j (Nat.lt_succ_of_lt hj)) (fun j hj hjd => hrow j hj (Nat.lt_succ_of_lt hjd))
    have hUd : 1≤U*κ^d := one_le_mul_of_one_le_of_one_le hU (one_le_pow₀ hκ)
    have hnew : V d≤J*U*κ^d := by
      by_cases hd : d=0
      · subst d
        simp only [pow_zero,mul_one]
        exact hV.trans (mul_le_mul_of_nonneg_right (by dsimp [J];nlinarith only [mul_nonneg hA hC.le,hB]) hU0)
      · have hd1 : 1≤d := Nat.one_le_iff_ne_zero.mpr hd
        have hp : κ*κ^(d-1)=κ^d := by rw [mul_comm,←pow_succ,Nat.sub_add_cancel hd1]
        have h1 := mul_le_mul_of_nonneg_left hstate (mul_nonneg hA hκ0)
        have heq : A*κ*(C*U*κ^(d-1))=(A*C)*U*κ^d := by rw [←hp];ring
        rw [heq] at h1
        have hBscale := mul_le_mul_of_nonneg_left hUd hB
        have hr := hrow d hd1 (Nat.lt_succ_self d)
        have hj : A*C+B≤J := by dsimp [J];linarith
        have hjm := mul_le_mul_of_nonneg_right hj (mul_nonneg hU0 (pow_nonneg hκ0 d))
        nlinarith only [hr,h1,hBscale,hjm]
    have hCQ : C≤Q := by dsimp [Q];nlinarith only [hJ,mul_nonneg hP hJ,hD]
    have hJQ : J≤Q := by dsimp [Q];nlinarith only [hC,mul_nonneg hP hJ,hD]
    have hPQ : P*J+D≤Q := by dsimp [Q];linarith only [hC,hJ]
    refine ⟨?_,?_⟩
    · intro j hj
      by_cases hjd : j<d
      · exact (hold j hjd).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCQ hU0) (pow_nonneg hκ0 j))
      · have hjeq : j=d := by omega
        subst j
        exact hnew.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJQ hU0) (pow_nonneg hκ0 d))
    · have hs := hstep d (Nat.lt_succ_self d)
      have hm := mul_le_mul_of_nonneg_left hnew hP
      have hDscale := mul_le_mul_of_nonneg_left hUd hD
      have hqm := mul_le_mul_of_nonneg_right hPQ (mul_nonneg hU0 (pow_nonneg hκ0 d))
      simp only [Nat.add_sub_cancel]
      nlinarith only [hs,hm,hDscale,hqm]


theorem actual_finite_burst_rows (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (hA₀ : s₀.1.2.PosDef) (r w : ℕ → ℝ)
    (hgain : ∀ n,closedGain p q (closedRun p q truth s₀ r w n)≠0)
    (hb : truth (Fin.natAdd p 0)≠0) (d : ℕ) (Y σ CV CH : ℝ)
    (hr : ∀ n,|r n|≤Y) (hCV : 0≤CV) (hCH : 0≤CH) :
    ∃ C : ℝ,0<C ∧ ∀ (n : ℕ) (κ : ℝ),1≤κ →
      1≤(closedInput p q (closedRun p q truth s₀ r w n) (r n))^2 →
      GuoBursts.physicalHistorySquare p q (closedRun p q truth s₀ r w n)≤
        CH*(closedInput p q (closedRun p q truth s₀ r w n) (r n))^2 →
      energy (closedRun p q truth s₀ r w n).1.2 ((closedRun p q truth s₀ r w n).1.1-truth)≤CV*κ →
      (∑ j∈Finset.range d,w (n+j)^2)≤4*(d:ℝ)*σ^2 →
      2*(1+GuoBursts.physicalHistorySquare p q (closedRun p q truth s₀ r w n)*matrixAbsSum s₀.1.2⁻¹)*
        (energy (closedRun p q truth s₀ r w n).1.2 ((closedRun p q truth s₀ r w n).1.1-truth)+4*(d:ℝ)*σ^2)≤
        (truth (Fin.natAdd p 0)^2/16)*(closedInput p q (closedRun p q truth s₀ r w n) (r n))^2 →
      (∀ j<d,coordinateSquare (closedTrajectory p q truth s₀ r w (n+j))≤
        C*(closedInput p q (closedRun p q truth s₀ r w n) (r n))^2*κ^j) ∧
      GuoBursts.physicalHistorySquare p q (closedRun p q truth s₀ r w (n+d))≤
        C*(closedInput p q (closedRun p q truth s₀ r w n) (r n))^2*κ^(d-1) := by
  let M := matrixAbsSum s₀.1.2⁻¹
  have hM : 0≤M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have htruth : 0≤coordinateSquare truth := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let P := 1+2*coordinateSquare truth
  have hP : 0≤P := by dsimp [P];positivity
  let D := 8*(d:ℝ)*σ^2
  have hD : 0≤D := by dsimp [D];positivity
  let Ct := 1+2*M*(CV+4*(d:ℝ)*σ^2)+2*coordinateSquare truth
  have hCt : 0<Ct := by dsimp [Ct];positivity
  let K := 8/truth (Fin.natAdd p 0)^2
  have hK : 0≤K := div_nonneg (by norm_num) (sq_nonneg _)
  let A := 1+K*Ct
  let B := K*Y^2
  have hA : 0≤A := by dsimp [A];positivity
  have hB : 0≤B := by dsimp [B];positivity
  obtain ⟨C,hC,hCb⟩ := finite_window_row_bound A B P D CH (CH+1) hA hB hP hD hCH (by linarith) d
  refine ⟨C,hC,fun n κ hκ hU hH0 hV0 hnoise hsmall => ?_⟩
  let U := (closedInput p q (closedRun p q truth s₀ r w n) (r n))^2
  let S := fun j => GuoBursts.physicalHistorySquare p q (closedRun p q truth s₀ r w (n+j))
  let V := fun j => coordinateSquare (closedTrajectory p q truth s₀ r w (n+j))
  have hκ0 : 0≤κ := zero_le_one.trans hκ
  have hnoisej (j : ℕ) (hj : j<d) : w (n+j)^2≤4*(d:ℝ)*σ^2 :=
    (Finset.single_le_sum (fun k _ => sq_nonneg (w (n+k))) (Finset.mem_range.mpr hj)).trans hnoise
  have hestimate (j : ℕ) (hj : j≤d) : coordinateSquare (closedRun p q truth s₀ r w (n+j)).1.1≤Ct*κ := by
    have hh := closed_estimate_square_bound p q truth s₀ hA₀ r w (n+j)
    have hV := closed_energy_on_burst_event p q truth s₀ hA₀ r w hgain n d σ hnoise j hj
    have hconst : 0≤4*(d:ℝ)*σ^2 := by positivity
    have hvb : energy (closedRun p q truth s₀ r w (n+j)).1.2
        ((closedRun p q truth s₀ r w (n+j)).1.1-truth)≤(CV+4*(d:ℝ)*σ^2)*κ := by
      have hm := mul_le_mul_of_nonneg_left hκ hconst
      nlinarith only [hV,hV0,hm]
    have hm := mul_le_mul_of_nonneg_left hvb (mul_nonneg (by norm_num : (0:ℝ)≤2) hM)
    have ht := mul_le_mul_of_nonneg_left hκ (mul_nonneg (by norm_num : (0:ℝ)≤2) htruth)
    dsimp only [Ct,M] at hm ht ⊢
    nlinarith only [hh,hm,ht,hκ]
  apply hCb κ U S V hκ hU hH0
  · have hdec := GuoBursts.closed_regressor_square_decomposition p q (closedRun p q truth s₀ r w n)
      (closedInput p q (closedRun p q truth s₀ r w n) (r n))
    change V 0=S 0+U at hdec
    change V 0≤(CH+1)*U
    change S 0≤CH*U at hH0
    nlinarith only [hdec,hH0]
  · intro j hj
    have hh := closed_step_physical_history_bound p q truth (closedRun p q truth s₀ r w (n+j)) (r (n+j)) (w (n+j))
    change S (j+1)≤P*V j+2*w (n+j)^2 at hh
    have hn := hnoisej j hj
    dsimp only [D]
    linarith only [hh,hn]
  · intro j hj hjd
    have hclose := burst_gain_closeness p q truth s₀ hA₀ r w hgain n d σ hb hU hnoise hsmall j hj hjd.le
    have hi := GuoBursts.ce_input_square_bound_off_bad p q (closedRun p q truth s₀ r w (n+j))
      (r (n+j)) (truth (Fin.natAdd p 0)) hb hclose
    have hdec := GuoBursts.closed_regressor_square_decomposition p q (closedRun p q truth s₀ r w (n+j))
      (closedInput p q (closedRun p q truth s₀ r w (n+j)) (r (n+j)))
    have hrefsq := pow_le_pow_left₀ (abs_nonneg _) (hr (n+j)) 2
    rw [sq_abs] at hrefsq
    have hSj : 0≤S j := GuoBursts.physical_history_square_nonneg p q _
    have hθ := mul_le_mul_of_nonneg_left (hestimate j hjd.le) hSj
    have hpre : r (n+j)^2+S j*coordinateSquare (closedRun p q truth s₀ r w (n+j)).1.1≤Y^2+S j*(Ct*κ) := by
      linarith only [hrefsq,hθ]
    have hm := mul_le_mul_of_nonneg_left hpre hK
    have hs := mul_le_mul_of_nonneg_left hκ hSj
    change V j=S j+_ at hdec
    change _≤K*(r (n+j)^2+S j*coordinateSquare (closedRun p q truth s₀ r w (n+j)).1.1) at hi
    dsimp only [A,B]
    nlinarith only [hdec,hi,hm,hs]

end Paper002.Moment.BurstWindow
