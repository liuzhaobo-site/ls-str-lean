import Paper.CommonStability
import Paper.ObservedInitialState
import Paper.BurstVaryingEnergy
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real Matrix Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.FrozenTracking
open GramCov.LocalEnergy GramCov.GrowthState Paper002.Moment.BurstWindow

theorem geometric_scalar_energy (E f : ℕ → ℝ) (ρ C : ℝ) (hρ : 0≤ρ) (T : ℕ)
    (hstep : ∀j<T,E (j+1)≤ρ*E j+C*f j) :
    E T≤ρ^T*E 0+C*∑j∈Finset.range T,ρ^(T-(j+1))*f j := by
  induction T with
  | zero=>simp
  | succ T ih=>
    have hi:=ih (fun j hj=>hstep j (by omega))
    have hs:=hstep T (by omega)
    have hmul:=mul_le_mul_of_nonneg_left hi hρ
    have he : (∑j∈Finset.range (T+1),ρ^(T+1-(j+1))*f j)=
        ρ*(∑j∈Finset.range T,ρ^(T-(j+1))*f j)+f T := by
      rw [Finset.sum_range_succ,Finset.mul_sum]
      simp only [Nat.add_sub_add_right,Nat.sub_self,pow_zero,one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hjT:=Finset.mem_range.mp hj
      rw [show T-j=(T-(j+1))+1 by omega,pow_succ]
      ring
    rw [he,pow_succ]
    nlinarith only [hs,hmul]

-- latex/main.tex:1034-1038. Actual endpoint physical history has geometric initial decay; no expectation of the initial state is assumed.
theorem source_physical_transition_endpoint (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0) :
    ∃ δ C ρ : ℝ,0<δ ∧ 0<C ∧ 0<ρ ∧ ρ<1 ∧
      ∀(s₀ : ClosedState p q) (r w : ℕ → ℝ) (T : ℕ),
      (∀j<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w j)≠0) →
      (∀j<T,‖WithLp.toLp 2 ((Paper002.closedRun p q truth s₀ r w j).1.1-truth)‖≤δ) →
      GuoBursts.physicalHistorySquare p q (Paper002.closedRun p q truth s₀ r w T)≤
        C*ρ^T*GuoBursts.physicalHistorySquare p q s₀+
          C*∑j∈Finset.range T,ρ^(T-(j+1))*((r j)^2+(w j)^2) := by
  obtain ⟨M,δ,C₀,ρ,hM,hδ,hC₀,hρ,hρ1,hstep⟩:=actual_common_stable_energy p q truth hB
  obtain ⟨Cinit,hCinit,hinit⟩:=observed_initial_state_energy_bound p q truth hB M hM
  let B:=((2:ℝ)^p)^2
  let C:=1+B*Cinit+B*C₀
  have hBpos : 0<B:=by dsimp [B];positivity
  have hC : 0<C:=by dsimp [C];positivity
  refine ⟨δ,C,ρ,hδ,hC,hρ,hρ1,?_⟩
  intro s₀ r w T hgain hclose
  let run:=Paper002.closedRun p q truth (observedInitialState p q s₀) r w
  let E:=fun j=>trueplantStateEnergy p q truth hB M (run j)
  have hsame (j : ℕ):=observed_initial_run_same p q truth s₀ r w j
  have hrec : ∀j<T,E (j+1)≤ρ*E j+C₀*((r j)^2+(w j)^2):=by
    intro j hj
    exact hstep (run j) (r j) (w j)
      (by change (run j).1.1 (Fin.natAdd p 0)≠0;rw [(hsame j).1];exact hgain j hj)
      (by rw [(hsame j).1];exact hclose j hj)
  have he:=geometric_scalar_energy E (fun j=>(r j)^2+(w j)^2) ρ C₀ hρ.le T hrec
  have hp:=physical_history_state_bound (trueInputCoefficients p q truth) hB M hM
    (fun i : Fin p=>(run T).2.1 i) (fun i : Fin (q+1)=>(run T).2.2 i)
  have hphys (j : ℕ) : GuoBursts.physicalHistorySquare p q (run j)=
      GuoBursts.physicalHistorySquare p q (Paper002.closedRun p q truth s₀ r w j):=by
    simp only [GuoBursts.physicalHistorySquare]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi
    · rw [(hsame j).2.1 i i.isLt]
    · rw [(hsame j).2.2 i i.isLt]
  have hnorm (s : ClosedState p q) : ‖WithLp.toLp 2 (physicalHistory p q s)‖^2=
      GuoBursts.physicalHistorySquare p q s:=by
    rw [←coordinate_square_euclidean]
    simp only [coordinateSquare,physicalHistory,GuoBursts.physicalHistorySquare,
      Fin.sum_univ_add,Fin.append_left,Fin.append_right]
  have hlow : GuoBursts.physicalHistorySquare p q (run T)≤B*E T:=by
    simpa only [←hnorm,physicalHistory,trueplantStateEnergy,B,E] using hp
  have hini : E 0≤Cinit*GuoBursts.physicalHistorySquare p q s₀:=by
    simpa only [E,run,Paper002.closedRun,hnorm] using hinit s₀
  rw [hphys] at hlow
  have hs : 0≤∑j∈Finset.range T,ρ^(T-(j+1))*((r j)^2+(w j)^2):=by positivity
  have hi:=mul_le_mul_of_nonneg_left hini (pow_nonneg hρ.le T)
  have hbe:=mul_le_mul_of_nonneg_left he hBpos.le
  have hbi:=mul_le_mul_of_nonneg_left hi hBpos.le
  have hcoef₀ : B*Cinit≤C:=by dsimp [C];nlinarith [mul_nonneg hBpos.le hC₀.le]
  have hcoef₁ : B*C₀≤C:=by dsimp [C];nlinarith [mul_nonneg hBpos.le hCinit]
  have hc₀:=mul_le_mul_of_nonneg_right hcoef₀
    (mul_nonneg (pow_nonneg hρ.le T) (GuoBursts.physical_history_square_nonneg p q s₀))
  have hc₁:=mul_le_mul_of_nonneg_right hcoef₁ hs
  nlinarith only [hlow,hbe,hbi,hc₀,hc₁]

end GramCov.FrozenTracking
