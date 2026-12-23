import Paper.BurstWeakInputEndpoint
import Paper.BurstPhysicalEndpoint
import Paper.SourceRestartModel
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Real Matrix Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.FrozenTracking
open GramCov.LocalEnergy GramCov.GrowthState Paper002.Moment.BurstWindow

-- latex/main.tex:325-329,1034-1055. Actual physical history at N is retained; future forcing is required only before T.
theorem source_global_physical_endpoint (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0) :
    ∃δ C ρ : ℝ,0<δ ∧ 0<C ∧ 0<ρ ∧ ρ<1 ∧
      ∀(s₀ : ClosedState p q) (r w : ℕ → ℝ) (N T : ℕ) (H L : ℝ),0≤H → 0≤L →
      GuoBursts.physicalHistorySquare p q (Paper002.closedRun p q truth s₀ r w N)≤H^2 →
      (∀j<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w (N+j))≠0) →
      (∀j<T,‖WithLp.toLp 2 ((Paper002.closedRun p q truth s₀ r w (N+j)).1.1-truth)‖≤δ) →
      (∀j<T,(r (N+j))^2+(w (N+j))^2≤L^2) →
      ‖WithLp.toLp 2 (physicalHistory p q (Paper002.closedRun p q truth s₀ r w (N+T)))‖≤C*ρ^T*H+C*L := by
  obtain ⟨δ,Cp,ρp,hδ,hCp,hρp,hρp1,hphysical⟩:=source_physical_transition_endpoint p q truth hB
  let A:=Cp+Cp*(1-ρp)⁻¹
  have hinv : 0<(1-ρp)⁻¹:=inv_pos.mpr (by linarith)
  have hA : 0<A:=by dsimp [A];positivity
  have hCpA : Cp≤A:=by dsimp [A];nlinarith [mul_pos hCp hinv]
  have hCiA : Cp*(1-ρp)⁻¹≤A:=by dsimp [A];linarith
  refine ⟨δ,1+A,Real.sqrt ρp,hδ,by positivity,Real.sqrt_pos.mpr hρp,
    (Real.sqrt_lt hρp.le zero_le_one).mpr (by simpa using hρp1),?_⟩
  intro s₀ r w N T H L hH hL hinit hgain hclose hforce
  have hh:=hphysical (Paper002.closedRun p q truth s₀ r w N) (fun j=>r (N+j)) (fun j=>w (N+j)) T
    (fun j hj=>by simpa only [GramCov.Restart.source_closed_run_restart] using hgain j hj)
    (fun j hj=>by simpa only [GramCov.Restart.source_closed_run_restart] using hclose j hj)
  rw [GramCov.Restart.source_closed_run_restart] at hh
  have hs : (∑j∈Finset.range T,ρp^(T-(j+1))*((r (N+j))^2+(w (N+j))^2))≤L^2*(1-ρp)⁻¹:=by
    have hgeo : HasSum (fun j : ℕ=>ρp^j) (1-ρp)⁻¹:=hasSum_geometric_of_abs_lt_one
      (by simpa only [abs_of_nonneg hρp.le] using hρp1)
    calc
      _≤L^2*(∑j∈Finset.range T,ρp^(T-(j+1))):=by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hforce j (Finset.mem_range.mp hj)) (pow_nonneg hρp.le _)
      _=L^2*(∑j∈Finset.range T,ρp^j):=by
        congr 1
        convert Finset.sum_range_reflect (fun j : ℕ=>ρp^j) T using 2 <;> congr 1 <;> omega
      _≤L^2*(1-ρp)⁻¹:=mul_le_mul_of_nonneg_left
        (hgeo.summable.sum_le_tsum _ (fun j hj=>pow_nonneg hρp.le j) |>.trans_eq hgeo.tsum_eq) (sq_nonneg L)
  have hnorm (s : ClosedState p q) : ‖WithLp.toLp 2 (physicalHistory p q s)‖^2=GuoBursts.physicalHistorySquare p q s:=by
    have hh:=physical_history_closed_norm p q s
    exact hh
  have hi:=mul_le_mul_of_nonneg_left hinit (mul_nonneg hCp.le (pow_nonneg hρp.le T))
  have hf:=mul_le_mul_of_nonneg_left hs hCp.le
  have hscaleI:=mul_le_mul_of_nonneg_right hCpA (mul_nonneg (pow_nonneg hρp.le T) (sq_nonneg H))
  have hscaleF:=mul_le_mul_of_nonneg_right hCiA (sq_nonneg L)
  have hsq : ‖WithLp.toLp 2 (physicalHistory p q (Paper002.closedRun p q truth s₀ r w (N+T)))‖^2≤A*ρp^T*H^2+A*L^2:=by
    rw [hnorm]
    nlinarith only [hh,hi,hf,hscaleI,hscaleF]
  have hr:=absolute_geometric_from_square _ A ρp H L T hA.le hρp.le hH hL hsq
  simpa only [abs_of_nonneg (norm_nonneg _)] using hr

end GramCov.FrozenTracking
