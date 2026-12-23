import Paper.BurstPhysicalEndpoint
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Real Matrix Paper002 Paper002.Moment MeasureTheory
open scoped BigOperators
namespace GramCov.FrozenTracking
open GramCov.LocalEnergy GramCov.GrowthState Paper002.Moment.BurstWindow

theorem geometric_constant_forcing_bound (E f : ℕ → ℝ) (ρ C L : ℝ)
    (hρ : 0≤ρ) (hρ1 : ρ<1) (hC : 0≤C) (hL : 0≤L) (T : ℕ)
    (hstep : ∀j<T,E (j+1)≤ρ*E j+C*f j) (hf : ∀j<T,f j≤L) :
    E T≤ρ^T*E 0+C*L*(1-ρ)⁻¹ := by
  have hh:=geometric_scalar_energy E f ρ C hρ T hstep
  have hsum : (∑j∈Finset.range T,ρ^(T-(j+1))*f j)≤L*(1-ρ)⁻¹:=by
    have hs : HasSum (fun j : ℕ=>ρ^j) (1-ρ)⁻¹:=hasSum_geometric_of_abs_lt_one
      (by simpa only [abs_of_nonneg hρ] using hρ1)
    calc
      _≤L*(∑j∈Finset.range T,ρ^(T-(j+1))):=by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hf j (Finset.mem_range.mp hj)) (pow_nonneg hρ _)
      _=L*(∑j∈Finset.range T,ρ^j):=by
        congr 1
        convert Finset.sum_range_reflect (fun j : ℕ=>ρ^j) T using 2 <;> congr 1 <;> omega
      _≤L*(1-ρ)⁻¹:=mul_le_mul_of_nonneg_left
        (hs.summable.sum_le_tsum _ (fun j hj=>pow_nonneg hρ j) |>.trans_eq hs.tsum_eq) hL
  have hm:=mul_le_mul_of_nonneg_left hsum hC
  nlinarith only [hh,hm]

-- latex/main.tex:1034-1055. Actual physical regressors have geometric initial decay under the same strict stable prefix.
theorem source_transition_regressor_point_energy (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0) :
    ∃ δ C ρ : ℝ,0<δ ∧ 0<C ∧ 0<ρ ∧ ρ<1 ∧
      ∀(s₀ : ClosedState p q) (r w : ℕ → ℝ) (T : ℕ) (H L : ℝ),0≤H → 0≤L →
      GuoBursts.physicalHistorySquare p q s₀≤H →
      (∀j<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w j)≠0) →
      (∀j<T,‖WithLp.toLp 2 ((Paper002.closedRun p q truth s₀ r w j).1.1-truth)‖≤δ) →
      (∀j<T,(r j)^2+(w j)^2≤L) → ∀n<T,
      coordinateSquare (Paper002.closedTrajectory p q truth s₀ r w n)≤C*ρ^n*H+C*L := by
  obtain ⟨M,δ,C₀,ρ,hM,hδ,hC₀,hρ,hρ1,hstep⟩:=actual_common_stable_energy p q truth hB
  obtain ⟨Cinit,hCinit,hinit⟩:=observed_initial_state_energy_bound p q truth hB M hM
  let B:=((2:ℝ)^p)^2
  let Acoef:=B*(1+ρ)*Cinit
  let Bcoef:=B*((1+ρ)*C₀*(1-ρ)⁻¹+C₀)
  let C:=1+Acoef+Bcoef
  have hBpos : 0<B:=by dsimp [B];positivity
  have hinv : 0<(1-ρ)⁻¹:=inv_pos.mpr (by linarith)
  have hAa : 0≤Acoef:=by dsimp [Acoef];positivity
  have hBb : 0≤Bcoef:=by dsimp [Bcoef];positivity
  have hC : 0<C:=by dsimp [C];positivity
  refine ⟨δ,C,ρ,hδ,hC,hρ,hρ1,?_⟩
  intro s₀ r w T H L hH hL hphysical hgain hclose hforce n hn
  let run:=Paper002.closedRun p q truth (observedInitialState p q s₀) r w
  let E:=fun j=>trueplantStateEnergy p q truth hB M (run j)
  have hsame (j : ℕ):=observed_initial_run_same p q truth s₀ r w j
  have hrec : ∀j<T,E (j+1)≤ρ*E j+C₀*((r j)^2+(w j)^2):=by
    intro j hj
    exact hstep (run j) (r j) (w j)
      (by change (run j).1.1 (Fin.natAdd p 0)≠0;rw [(hsame j).1];exact hgain j hj)
      (by rw [(hsame j).1];exact hclose j hj)
  have he:=geometric_constant_forcing_bound E (fun j=>(r j)^2+(w j)^2) ρ C₀ L hρ.le hρ1 hC₀.le hL n
    (fun j hj=>hrec j (hj.trans hn)) (fun j hj=>hforce j (hj.trans hn))
  have hnorm : ‖WithLp.toLp 2 (physicalHistory p q s₀)‖^2=GuoBursts.physicalHistorySquare p q s₀:=by
    rw [←coordinate_square_euclidean]
    simp only [coordinateSquare,physicalHistory,GuoBursts.physicalHistorySquare,
      Fin.sum_univ_add,Fin.append_left,Fin.append_right]
  have hE0 : E 0≤Cinit*H:=by
    have hi:=hinit s₀
    rw [hnorm] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left hphysical hCinit)
  have hi:=mul_le_mul_of_nonneg_left hE0 (pow_nonneg hρ.le n)
  have hf:=mul_le_mul_of_nonneg_left (hforce n hn) hC₀.le
  have hs:=hrec n hn
  have hreg:=actual_regressor_two_energy_bound p q truth hB M hM (run n) (r n) (w n)
  change coordinateSquare (Paper002.closedTrajectory p q truth (observedInitialState p q s₀) r w n)≤B*(E n+E (n+1)) at hreg
  rw [observed_initial_trajectory] at hreg
  have hb:=mul_le_mul_of_nonneg_left (show E n+E (n+1)≤(1+ρ)*(ρ^n*(Cinit*H)+C₀*L*(1-ρ)⁻¹)+C₀*L by
    have ht:=mul_le_mul_of_nonneg_left (show E n≤ρ^n*(Cinit*H)+C₀*L*(1-ρ)⁻¹ by nlinarith only [he,hi])
      (show 0≤1+ρ by linarith)
    nlinarith only [ht,hs,hf]) hBpos.le
  have hAcoef : Acoef≤C:=by dsimp [C];linarith
  have hBcoef : Bcoef≤C:=by dsimp [C];linarith
  have hca:=mul_le_mul_of_nonneg_right hAcoef (mul_nonneg (pow_nonneg hρ.le n) hH)
  have hcb:=mul_le_mul_of_nonneg_right hBcoef hL
  dsimp only [Acoef,Bcoef] at hca hcb
  nlinarith only [hreg,hb,hca,hcb]

end GramCov.FrozenTracking
