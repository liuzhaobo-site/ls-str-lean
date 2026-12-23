import Paper.CommonStability
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace GramCov.FrozenTracking
open Matrix Real Paper002 Paper002.Moment GramCov.GrowthState
open scoped BigOperators

abbrev FiniteHistory (p q : ℕ) := (Vec p)×(Vec (q+1))
noncomputable def stateWithHistory (p q : ℕ) (θ : Vec (p+(q+1))) (h : FiniteHistory p q) : ClosedState p q :=
  ((θ,1),(fun n=>if hn:n<p then h.1 ⟨n,hn⟩ else 0,
    fun n=>if hn:n<q+1 then h.2 ⟨n,hn⟩ else 0))

noncomputable def finiteHistoryStep (p q : ℕ) (truth θ : Vec (p+(q+1)))
    (h : FiniteHistory p q) (r w : ℝ) : FiniteHistory p q :=
  let s:=closedStep p q truth (stateWithHistory p q θ h) r w
  ((fun i=>s.2.1 i),(fun i=>s.2.2 i))

noncomputable def finiteInput (p q : ℕ) (θ : Vec (p+(q+1))) (h : FiniteHistory p q) (r : ℝ) : ℝ :=
  (r-(∑i : Fin p,h.1 i*θ (Fin.castAdd (q+1) i))-
    (∑j : Fin q,h.2 j.castSucc*θ (Fin.natAdd p j.succ)))/θ (Fin.natAdd p 0)

noncomputable def finitePhi (p q : ℕ) (θ : Vec (p+(q+1))) (h : FiniteHistory p q) (r : ℝ) : Vec (p+(q+1)) :=
  Fin.append h.1 (Fin.cons (finiteInput p q θ h r) (Fin.init h.2))

theorem finite_input_actual (p q : ℕ) (θ : Vec (p+(q+1))) (h : FiniteHistory p q) (r : ℝ) :
    closedInput p q (stateWithHistory p q θ h) r=finiteInput p q θ h r := by
  unfold closedInput
  rw [closed_regressor_dot]
  simp only [stateWithHistory,closedGain,finiteInput,Fin.is_lt,dif_pos,zero_mul,add_zero,sub_add_eq_sub_sub]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [dif_pos (by omega)]
  rfl

theorem finite_phi_actual (p q : ℕ) (θ : Vec (p+(q+1))) (h : FiniteHistory p q) (r : ℝ) :
    closedPhi p q (stateWithHistory p q θ h) r=finitePhi p q θ h r := by
  rw [closedPhi,closedRegressor,finite_input_actual]
  ext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp only [stateWithHistory,finitePhi,Fin.append_left,Fin.is_lt,dif_pos]
  · refine Fin.cases ?_ (fun k=>?_) j
    · simp [finitePhi]
    · simp only [finitePhi,stateWithHistory,Fin.init,Fin.append_right,Fin.cons_succ]
      rw [dif_pos (by omega)]
      rfl

theorem finite_step_actual (p q : ℕ) (truth θ : Vec (p+(q+1))) (h : FiniteHistory p q) (r w : ℝ) :
    finiteHistoryStep p q truth θ h r w=
      (historyNext h.1 (finitePhi p q θ h r ⬝ᵥtruth+w),
        Fin.cons (finiteInput p q θ h r) (Fin.init h.2)) := by
  have hh:=history_next_coordinates truth (stateWithHistory p q θ h) r w
  unfold finiteHistoryStep
  change ((fun i : Fin p=>(closedStep p q truth (stateWithHistory p q θ h) r w).2.1 i),
    (fun i : Fin (q+1)=>(closedStep p q truth (stateWithHistory p q θ h) r w).2.2 i))=_
  rw [hh.1,hh.2,finite_input_actual,finite_phi_actual]
  simp only [stateWithHistory,Fin.is_lt,dif_pos]

theorem finite_input_difference (p q : ℕ) (θ : Vec (p+(q+1))) (h f : FiniteHistory p q) (r : ℝ) :
    finiteInput p q θ h r-finiteInput p q θ f r=finiteInput p q θ (h-f) 0 := by
  simp only [finiteInput,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  ring

theorem finite_phi_difference (p q : ℕ) (θ : Vec (p+(q+1))) (h f : FiniteHistory p q) (r : ℝ) :
    finitePhi p q θ h r-finitePhi p q θ f r=finitePhi p q θ (h-f) 0 := by
  ext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp [finitePhi]
  · refine Fin.cases ?_ (fun k=>?_) j
    · simpa only [finitePhi,Fin.append_right,Fin.cons_zero,Pi.sub_apply] using finite_input_difference p q θ h f r
    · simp [finitePhi,Fin.init]

theorem finite_step_difference (p q : ℕ) (truth θ : Vec (p+(q+1))) (h f : FiniteHistory p q) (r w : ℝ) :
    finiteHistoryStep p q truth θ h r w-finiteHistoryStep p q truth θ f r w=
      finiteHistoryStep p q truth θ (h-f) 0 0 := by
  rw [finite_step_actual,finite_step_actual,finite_step_actual]
  apply Prod.ext
  · ext i
    dsimp only [Prod.fst_sub,Pi.sub_apply,historyNext]
    split_ifs with hi
    · rw [add_zero]
      have hh:=congrArg (fun x : Vec (p+(q+1))=>x ⬝ᵥtruth) (finite_phi_difference p q θ h f r)
      dsimp only at hh
      rw [sub_dotProduct] at hh
      linarith
    · rfl
  · ext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa only [Prod.snd_sub,Pi.sub_apply,Fin.cons_zero] using finite_input_difference p q θ h f r
    · simp [Fin.init]

noncomputable def weightedHistorySeminorm (p : ℕ) : Seminorm ℝ (Vec p) :=
  Seminorm.of (fun x=>weightedHistory x)
    (by
      intro x y
      unfold weightedHistory
      calc _≤∑i : Fin p,(1/2:ℝ)^i.val*(|x i|+|y i|):=Finset.sum_le_sum (fun i hi=>
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity))
           _=_:=by simp only [mul_add,Finset.sum_add_distrib])
    (by
      intro a x
      unfold weightedHistory
      simp only [Pi.smul_apply,smul_eq_mul,abs_mul,Real.norm_eq_abs,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring)

noncomputable def historySeminorm (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (M : ℝ) (hM : 0≤M) : Seminorm ℝ (FiniteHistory p q) :=
  Seminorm.of (fun h=>companionNorm (trueInputCoefficients p q truth) hB h.2+M*weightedHistory h.1)
    (by
      intro h f
      have hc:=map_add_le_add (companionNorm (trueInputCoefficients p q truth) hB) h.2 f.2
      have hw:=map_add_le_add (weightedHistorySeminorm p) h.1 f.1
      change weightedHistory (h.1+f.1)≤weightedHistory h.1+weightedHistory f.1 at hw
      have hm:=mul_le_mul_of_nonneg_left hw hM
      convert add_le_add hc hm using 1 <;> ring)
    (by
      intro a h
      have hc:=map_smul_eq_mul (companionNorm (trueInputCoefficients p q truth) hB) a h.2
      have hw:=map_smul_eq_mul (weightedHistorySeminorm p) a h.1
      change weightedHistory (a • h.1)=‖a‖*weightedHistory h.1 at hw
      change companionNorm (trueInputCoefficients p q truth) hB (a • h.2)+M*weightedHistory (a • h.1)=_
      rw [hc,hw]
      ring)

theorem history_seminorm_energy (p q : ℕ) (truth θ : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (M : ℝ) (hM : 0≤M) (h : FiniteHistory p q) :
    (historySeminorm p q truth hB M hM h)^2=
      trueplantStateEnergy p q truth hB M (stateWithHistory p q θ h) := by
  simp only [historySeminorm,trueplantStateEnergy,plantStateSize,stateWithHistory,
    Fin.is_lt,dif_pos]
  rfl

theorem history_step_energy (p q : ℕ) (truth θ : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (M : ℝ) (hM : 0≤M) (h : FiniteHistory p q) (r w : ℝ) :
    (historySeminorm p q truth hB M hM (finiteHistoryStep p q truth θ h r w))^2=
      trueplantStateEnergy p q truth hB M (closedStep p q truth (stateWithHistory p q θ h) r w) := by
  rfl

theorem finite_phi_energy_bound (p q : ℕ) (truth θ : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (M : ℝ) (hM : 1≤M) (hM0 : 0≤M) (h : FiniteHistory p q) (r w : ℝ) :
    coordinateSquare (finitePhi p q θ h r)≤((2:ℝ)^p)^2*
      ((historySeminorm p q truth hB M hM0 h)^2+
        (historySeminorm p q truth hB M hM0 (finiteHistoryStep p q truth θ h r w))^2) := by
  have hb:=actual_regressor_two_energy_bound p q truth hB M hM (stateWithHistory p q θ h) r w
  rw [finite_phi_actual,←history_seminorm_energy p q truth θ hB M hM0 h,
    ←history_step_energy p q truth θ hB M hM0 h r w] at hb
  exact hb

theorem actual_history_common_contraction (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0) :
    ∃M δ ρ : ℝ,1≤M ∧ 0<δ ∧ 0<ρ ∧ ρ<1 ∧
      ∀hM : 0≤M,∀θ : Vec (p+(q+1)),θ (Fin.natAdd p 0)≠0→
      ‖WithLp.toLp 2 (θ-truth)‖≤δ→∀h : FiniteHistory p q,
      historySeminorm p q truth hB M hM (finiteHistoryStep p q truth θ h 0 0)≤
        ρ*historySeminorm p q truth hB M hM h := by
  obtain ⟨M,δ,C,κ,hM,hδ,hC,hκ,hκ1,hstep⟩:=GramCov.LocalEnergy.actual_common_stable_energy p q truth hB
  have hsqrt:Real.sqrt κ^2=κ:=Real.sq_sqrt hκ.le
  have hroot:0<Real.sqrt κ:=Real.sqrt_pos.2 hκ
  have hroot1:Real.sqrt κ<1:=by nlinarith
  refine ⟨M,δ,Real.sqrt κ,hM,hδ,hroot,hroot1,?_⟩
  intro hM0 θ hθ herror h
  have hh:=hstep (stateWithHistory p q θ h) 0 0 hθ herror
  rw [←history_seminorm_energy p q truth θ hB M hM0 h,
    ←history_step_energy p q truth θ hB M hM0 h 0 0] at hh
  have hp:=apply_nonneg (historySeminorm p q truth hB M hM0) h
  have hn:=apply_nonneg (historySeminorm p q truth hB M hM0) (finiteHistoryStep p q truth θ h 0 0)
  norm_num at hh
  exact (sq_le_sq₀ hn (mul_nonneg hroot.le hp)).mp (by rw [mul_pow,hsqrt];exact hh)

end GramCov.FrozenTracking
