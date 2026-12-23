import Paper.SourceComparisonApplication
import Paper.CoordinateMetric
import LegacyPaper002.FirNonexit
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Matrix Polynomial Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenTracking GramCov.FrozenDerivative GramCov.LocalEnergy
open scoped BigOperators
namespace GramCov.Nonexit

-- Actual source transformed normal equation: no stopped comparison or stochastic target is assumed.
theorem source_coordinate_normal_bound (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Paper002.ClosedState p q) (hI : s₀.1.2.PosDef) (r w : ℕ→ℝ) (L δ : ℝ) (hL : 0<L) (hδ : 0<δ)
    (hprior : ∀x : Vec (m+(k+1)),L*coordinateSquare x≤
      x ⬝ᵥ(((sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*s₀.1.2*sourceCoordinateMatrix p q m k Ac Bc S W)*ᵥx))
    (hentry : Paper002.energy s₀.1.2 (s₀.1.1-truth)/L≤δ^2/16) (N : ℕ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let run:=Paper002.closedRun p q truth s₀ r w
    let e:=canonicalError p q m k truth (run N).1.1 Ac Bc S W hbij
    let M:=Γᵀ*(run N).1.2*Γ
    let score:=∑j∈Finset.range N,w j • (Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j)
    ‖WithLp.toLp 2 (coordinateVector e)‖≤δ/4+‖WithLp.toLp 2 (M⁻¹*ᵥscore)‖ := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let M0:=Γᵀ*s₀.1.2*Γ
  let M:=Γᵀ*(Paper002.closedRun p q truth s₀ r w N).1.2*Γ
  let e0:=coordinateVector (canonicalError p q m k truth s₀.1.1 Ac Bc S W hbij)
  let e:=coordinateVector (canonicalError p q m k truth
    (Paper002.closedRun p q truth s₀ r w N).1.1 Ac Bc S W hbij)
  let phi:=fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j
  have hM0 : M0.PosDef:=rectangular_congruence_positive Γ s₀.1.2 hI
    (source_coordinate_bijective p q m k Ac Bc S W hbij).1
  have hM : M.PosDef:=source_closed_coordinate_positive p q m k truth Ac Bc S W hbij s₀ hI r w N
  have hmono (x : Vec (m+(k+1))) : x ⬝ᵥ(M0*ᵥx)≤x ⬝ᵥ(M*ᵥx):=by
    have hi:=source_closed_coordinate_information p q m k truth Ac Bc S W s₀ r w N
    change M=Paper002.information M0 phi N at hi
    rw [hi,Paper002.information_quadratic]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>sq_nonneg _)
  have he:=source_coordinate_energy_identity p q m k truth s₀.1.1 Ac Bc S W hbij s₀.1.2
  change e0 ⬝ᵥ(M0*ᵥe0)=Paper002.energy s₀.1.2 (s₀.1.1-truth) at he
  have hnormal:=GramCov.RecordMeasure.source_coordinate_normal_equation p q m k truth Ac Bc S W hbij s₀ hI r w N
  exact Paper002.Moment.FirStoppedScore.normal_equation_norm_bound M0 M e0 e _ L δ
    hM0 hM hL hδ hmono hprior (by rw [he];exact hentry) hnormal

theorem source_coordinate_ball_normal_bound (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Paper002.ClosedState p q) (hI : s₀.1.2.PosDef) (r w : ℕ→ℝ) (L δ : ℝ) (hL : 0<L) (hδ : 0<δ)
    (hprior : ∀x : Vec (m+(k+1)),L*coordinateSquare x≤
      x ⬝ᵥ(((sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*s₀.1.2*sourceCoordinateMatrix p q m k Ac Bc S W)*ᵥx))
    (hentry : Paper002.energy s₀.1.2 (s₀.1.1-truth)/L≤δ^2/16) (N : ℕ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let run:=Paper002.closedRun p q truth s₀ r w
    let e:=canonicalError p q m k truth (run N).1.1 Ac Bc S W hbij
    let M:=Γᵀ*(run N).1.2*Γ
    let score:=∑j∈Finset.range N,w j • (Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j)
    ‖e‖≤δ/4+‖WithLp.toLp 2 (M⁻¹*ᵥscore)‖ := by
  dsimp only
  have hh:=source_coordinate_normal_bound p q m k truth Ac Bc S W hbij s₀ hI r w L δ hL hδ hprior hentry N
  dsimp only at hh
  let e:=canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w N).1.1 Ac Bc S W hbij
  have he:=GramCov.FrozenTracking.coordinate_norm_square_domination e
  rw [coordinate_square_euclidean] at he
  have hn : ‖e‖≤‖WithLp.toLp 2 (coordinateVector e)‖:=by
    nlinarith [norm_nonneg e,norm_nonneg (WithLp.toLp 2 (coordinateVector e))]
  exact hn.trans hh

theorem source_parameter_exit_requires_score (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Paper002.ClosedState p q) (hI : s₀.1.2.PosDef) (r w : ℕ→ℝ) (L δ : ℝ) (hL : 0<L) (hδ : 0<δ)
    (hprior : ∀x : Vec (m+(k+1)),L*coordinateSquare x≤
      x ⬝ᵥ(((sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*s₀.1.2*sourceCoordinateMatrix p q m k Ac Bc S W)*ᵥx))
    (hentry : Paper002.energy s₀.1.2 (s₀.1.1-truth)/L≤δ^2/16) (N : ℕ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let run:=Paper002.closedRun p q truth s₀ r w
    let e:=canonicalError p q m k truth (run N).1.1 Ac Bc S W hbij
    let M:=Γᵀ*(run N).1.2*Γ
    let score:=∑j∈Finset.range N,w j • (Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j)
    δ≤‖e‖→δ/2<‖WithLp.toLp 2 (M⁻¹*ᵥscore)‖ := by
  dsimp only
  intro hexit
  have hb:=source_coordinate_ball_normal_bound p q m k truth Ac Bc S W hbij s₀ hI r w L δ hL hδ hprior hentry N
  dsimp only at hb
  linarith only [hexit,hb,hδ]

end GramCov.Nonexit
