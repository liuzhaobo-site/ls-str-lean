import Paper.HistoryModel

set_option autoImplicit false
open Real Matrix Paper002 Paper002.Moment GramCov.GrowthState
open scoped BigOperators
namespace GramCov.FrozenTracking

noncomputable def historyRun (p q : ℕ) (truth : Vec (p+(q+1)))
    (θ : ℕ → Vec (p+(q+1))) (h₀ : FiniteHistory p q) (r w : ℕ → ℝ) : ℕ → FiniteHistory p q
  | 0 => h₀
  | n+1 => finiteHistoryStep p q truth (θ n) (historyRun p q truth θ h₀ r w n) (r n) (w n)

noncomputable def frozenHistory (p q : ℕ) (truth θ : Vec (p+(q+1))) (r w : ℕ → ℝ) (n : ℕ) :
    FiniteHistory p q:=historyRun p q truth (fun _=>θ) 0 r w n

noncomputable def trackingError (p q : ℕ) (truth : Vec (p+(q+1))) (θ : ℕ → Vec (p+(q+1)))
    (h₀ : FiniteHistory p q) (r w : ℕ → ℝ) (n : ℕ) : FiniteHistory p q:=
  historyRun p q truth θ h₀ r w n-frozenHistory p q truth (θ n) r w n

noncomputable def frozenChange (p q : ℕ) (truth : Vec (p+(q+1))) (θ : ℕ → Vec (p+(q+1)))
    (r w : ℕ → ℝ) (n : ℕ) : FiniteHistory p q:=
  frozenHistory p q truth (θ n) r w (n+1)-frozenHistory p q truth (θ (n+1)) r w (n+1)

theorem frozen_history_step (p q : ℕ) (truth θ : Vec (p+(q+1))) (r w : ℕ → ℝ) (n : ℕ) :
    frozenHistory p q truth θ r w (n+1)=finiteHistoryStep p q truth θ (frozenHistory p q truth θ r w n) (r n) (w n):=rfl

theorem tracking_error_initial (p q : ℕ) (truth : Vec (p+(q+1))) (θ : ℕ → Vec (p+(q+1)))
    (h₀ : FiniteHistory p q) (r w : ℕ → ℝ) :trackingError p q truth θ h₀ r w 0=h₀:=by
  simp only [trackingError,historyRun,frozenHistory,sub_zero]

theorem tracking_error_step (p q : ℕ) (truth : Vec (p+(q+1))) (θ : ℕ → Vec (p+(q+1)))
    (h₀ : FiniteHistory p q) (r w : ℕ → ℝ) (n : ℕ) :
    trackingError p q truth θ h₀ r w (n+1)=
      finiteHistoryStep p q truth (θ n) (trackingError p q truth θ h₀ r w n) 0 0+
        frozenChange p q truth θ r w n := by
  rw [trackingError,historyRun]
  dsimp only [frozenChange,trackingError]
  rw [←finite_step_difference p q truth (θ n) _ _ (r n) (w n)]
  simp only [frozen_history_step]
  abel

theorem scalar_tracking_total (E f : ℕ → ℝ) (ρ : ℝ) (hρ : 0<ρ) (hρ1 : ρ<1)
    (hE : ∀ n,0≤E n) (hf : ∀ n,0≤f n) (T : ℕ)
    (hstep : ∀ j<T-1,E (j+1)≤ρ*E j+(1-ρ)⁻¹*f j) :
    (∑ j ∈ Finset.range T,E j)≤E 0/(1-ρ)+(∑ j ∈ Finset.range (T-1),f j)/(1-ρ)^2 := by
  have hd : 0<1-ρ:=sub_pos.mpr hρ1
  cases T with
  | zero => simpa only [Finset.sum_range_zero,Nat.zero_sub,zero_div,add_zero] using div_nonneg (hE 0) hd.le
  | succ n =>
    have he:=GramCov.LocalEnergy.finite_energy_telescope E f ρ (1-ρ)⁻¹ n (by simpa only [Nat.add_sub_cancel] using hstep)
    have hn:=mul_nonneg hρ.le (hE n)
    have hs : (1-ρ)*(∑ j ∈ Finset.range (n+1),E j)≤E 0+(1-ρ)⁻¹*∑ j ∈ Finset.range n,f j := by
      rw [Finset.sum_range_succ]
      nlinarith only [he,hn]
    rw [Nat.add_sub_cancel]
    apply (mul_le_mul_iff_right₀ hd).mp
    have hid : (1-ρ)*(E 0/(1-ρ)+(∑ j ∈ Finset.range n,f j)/(1-ρ)^2)=
        E 0+(1-ρ)⁻¹*∑ j ∈ Finset.range n,f j := by field_simp [hd.ne'] <;> ring
    rw [hid]
    nlinarith only [hs]

theorem actual_tracking_history_energy (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0) :
    ∃M δ ρ : ℝ,1≤M ∧ 0<δ ∧ 0<ρ ∧ ρ<1 ∧ ∀hM : 0≤M,
      ∀(θ : ℕ → Vec (p+(q+1))) (h₀ : FiniteHistory p q) (r w : ℕ → ℝ) (T : ℕ),
      (∀j<T-1,θ j (Fin.natAdd p 0)≠0)→
      (∀j<T-1,‖WithLp.toLp 2 (θ j-truth)‖≤δ)→
      (∑ j ∈ Finset.range T,(historySeminorm p q truth hB M hM (trackingError p q truth θ h₀ r w j))^2)≤
        (historySeminorm p q truth hB M hM h₀)^2/(1-ρ)+
        (∑ j ∈ Finset.range (T-1),(historySeminorm p q truth hB M hM (frozenChange p q truth θ r w j))^2)/(1-ρ)^2 := by
  obtain ⟨M,δ,ρ,hM,hδ,hρ,hρ1,hcon⟩:=actual_history_common_contraction p q truth hB
  refine ⟨M,δ,ρ,hM,hδ,hρ,hρ1,?_⟩
  intro hM0 θ h₀ r w T hgain herr
  let S:=historySeminorm p q truth hB M hM0
  have he : ∀j<T-1,(S (trackingError p q truth θ h₀ r w (j+1)))^2≤
      ρ*(S (trackingError p q truth θ h₀ r w j))^2+
      (1-ρ)⁻¹*(S (frozenChange p q truth θ r w j))^2 := by
    intro j hj
    have hs : S (trackingError p q truth θ h₀ r w (j+1))≤
        ρ*S (trackingError p q truth θ h₀ r w j)+S (frozenChange p q truth θ r w j) := by
      rw [tracking_error_step]
      exact (map_add_le_add S _ _).trans (add_le_add_right (hcon hM0 (θ j) (hgain j hj) (herr j hj) _) _)
    have hb:=scalar_contraction_square ρ 1 (S (trackingError p q truth θ h₀ r w j))
      (S (trackingError p q truth θ h₀ r w (j+1))) (S (frozenChange p q truth θ r w j))
      hρ hρ1 zero_lt_one (apply_nonneg S _) (apply_nonneg S _) (apply_nonneg S _)
      (by simpa only [one_mul] using hs)
    simpa only [one_pow,one_div] using hb
  have hb:=scalar_tracking_total (fun j=>(S (trackingError p q truth θ h₀ r w j))^2)
    (fun j=>(S (frozenChange p q truth θ r w j))^2) ρ hρ hρ1
    (fun j=>sq_nonneg _) (fun j=>sq_nonneg _) T he
  simpa only [tracking_error_initial] using hb

theorem actual_regressor_tracking_difference (p q : ℕ) (truth : Vec (p+(q+1)))
    (θ : ℕ → Vec (p+(q+1))) (h₀ : FiniteHistory p q) (r w : ℕ → ℝ) (n : ℕ) :
    finitePhi p q (θ n) (historyRun p q truth θ h₀ r w n) (r n)-
      finitePhi p q (θ n) (frozenHistory p q truth (θ n) r w n) (r n)=
      finitePhi p q (θ n) (trackingError p q truth θ h₀ r w n) 0 :=
  finite_phi_difference p q (θ n) _ _ (r n)

end GramCov.FrozenTracking
