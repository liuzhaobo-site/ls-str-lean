import Paper.SourceCanonicalBall
import Paper.SourceCoordinateRLS
import Paper.BurstTransitionPath
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix Polynomial Paper002 Paper002.Moment
open scoped BigOperators MatrixOrder
namespace GramCov.FrozenTracking
open GramCov.LocalEnergy GramCov.FrozenDerivative Paper002.Moment.BurstWindow

-- latex/main.tex:1003-1033. A single canonical ball guarantees both actual feedback and the physical stability ball.
theorem source_canonical_prefix_ball (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (hgain : truth (Fin.natAdd p 0)≠0) (δphysical : ℝ) (hδphysical : 0<δphysical) :
    ∃ δ : ℝ,0<δ ∧ ∀ estimate : Vec (p+(q+1)),
      ‖WithLp.toLp 2 (coordinateVector (canonicalError p q m k truth estimate Ac Bc S W hbij))‖<δ →
      estimate (Fin.natAdd p 0)≠0 ∧ ‖WithLp.toLp 2 (estimate-truth)‖≤δphysical := by
  let K:=‖GramCov.euclideanOperator (sourceCoordinateMatrix p q m k Ac Bc S W)‖
  let ε:=min δphysical (|truth (Fin.natAdd p 0)|/2)
  have hK : 0≤K:=norm_nonneg _
  have hε : 0<ε:=lt_min hδphysical (div_pos (abs_pos.mpr hgain) (by norm_num))
  let δ:=ε/(K+1)
  have hδ : 0<δ:=div_pos hε (by linarith)
  have hscale : K*δ<ε:=by
    have he : δ*(K+1)=ε:=div_mul_cancel₀ _ (by linarith)
    nlinarith only [he,hδ]
  refine ⟨δ,hδ,?_⟩
  intro estimate he
  have hb:=GramCov.Nonexit.source_canonical_error_physical_bound p q m k truth estimate Ac Bc S W hbij
  have hp : ‖WithLp.toLp 2 (estimate-truth)‖<ε:=
    hb.trans_lt ((mul_le_mul_of_nonneg_left he.le hK).trans_lt hscale)
  refine ⟨?_,hp.le.trans (min_le_left _ _)⟩
  intro hz
  have hi:=PiLp.norm_apply_le (WithLp.toLp 2 (estimate-truth)) (Fin.natAdd p 0)
  change |estimate (Fin.natAdd p 0)-truth (Fin.natAdd p 0)|≤_ at hi
  rw [hz,zero_sub,abs_neg] at hi
  have hc:=hp.trans_le (min_le_right _ _)
  linarith [abs_pos.mpr hgain]

theorem actual_closed_varying_regressor (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (j : ℕ) :
    finitePhi p q (Paper002.closedRun p q truth s₀ r w j).1.1
      (historyRun p q truth (fun n=>(Paper002.closedRun p q truth s₀ r w n).1.1)
        (closedHistory p q s₀) r w j) (r j)=Paper002.closedTrajectory p q truth s₀ r w j := by
  rw [←actual_closed_history_run,←closed_history_phi]
  rfl

theorem actual_coordinate_information_monotone (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : ClosedState p q) (hI : s₀.1.2.PosDef) (r w : ℕ → ℝ) (N : ℕ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    Γᵀ*s₀.1.2*Γ≤Γᵀ*(Paper002.closedRun p q truth s₀ r w N).1.2*Γ := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  have h0 : (Γᵀ*s₀.1.2*Γ).PosDef:=rectangular_congruence_positive Γ s₀.1.2 hI
    (source_coordinate_bijective p q m k Ac Bc S W hbij).1
  have hN:=source_closed_coordinate_positive p q m k truth Ac Bc S W hbij s₀ hI r w N
  apply Matrix.le_iff.mpr
  refine ⟨hN.isHermitian.sub h0.isHermitian,?_⟩
  intro x
  change 0≤x ⬝ᵥ((_-_)*ᵥx)
  rw [Matrix.sub_mulVec,dotProduct_sub,source_closed_coordinate_information,Paper002.information_quadratic]
  simpa only [add_sub_cancel_left] using (Finset.sum_nonneg (fun j (_ : j∈Finset.range N)=>sq_nonneg
    ((Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j) ⬝ᵥx)))

end GramCov.FrozenTracking
