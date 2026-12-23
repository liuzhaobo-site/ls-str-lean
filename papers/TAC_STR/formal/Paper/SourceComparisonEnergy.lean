import Paper.SourceComparisonBounds
import Paper.IdealEnergy
import Paper.StoppedPredictability

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators

/-- The terminal real parameter error tests the observed Gram matrix below the real RLS energy. -/
theorem source_actual_gram_energy_le (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Paper002.ClosedState p q) (hS : s₀.1.2.PosDef) (r w : ℕ → ℝ) (t : ℕ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let φ:=fun n=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w n
    let e:=coordinateVector (canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w t).1.1 Ac Bc S W hbij)
    e ⬝ᵥ(GramCov.referenceGram (fun j : Fin t=>φ j.val)*ᵥe)≤
      Paper002.energy (Paper002.closedRun p q truth s₀ r w t).1.2
        ((Paper002.closedRun p q truth s₀ r w t).1.1-truth) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let e:=coordinateVector (canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w t).1.1 Ac Bc S W hbij)
  let φ:=fun n=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w n
  let A0:=Γᵀ*s₀.1.2*Γ
  have h0 : 0≤e ⬝ᵥ(A0*ᵥe):=by
    have hp:=rectangular_congruence_positive Γ s₀.1.2 hS
      (source_coordinate_bijective p q m k Ac Bc S W hbij).1
    simpa only [star_trivial] using hp.posSemidef.2 e
  have hi:=source_closed_coordinate_information p q m k truth Ac Bc S W s₀ r w t
  have he:=source_coordinate_energy_identity p q m k truth (Paper002.closedRun p q truth s₀ r w t).1.1
    Ac Bc S W hbij (Paper002.closedRun p q truth s₀ r w t).1.2
  have hg : Paper002.information A0 φ t=A0+GramCov.referenceGram (fun j : Fin t=>φ j.val):=by
    simp only [Paper002.information,GramCov.referenceGram]
    rw [Fin.sum_univ_eq_sum_range (fun j=>Matrix.vecMulVec (φ j) (φ j)) t]
  change e ⬝ᵥ(GramCov.referenceGram (fun j : Fin t=>φ j.val)*ᵥe)≤_
  change e ⬝ᵥ((Γᵀ*(Paper002.closedRun p q truth s₀ r w t).1.2*Γ)*ᵥe)=_ at he
  rw [hi,hg,Matrix.add_mulVec,dotProduct_add] at he
  change _≤((Paper002.closedRun p q truth s₀ r w t).1.1-truth) ⬝ᵥ
    ((Paper002.closedRun p q truth s₀ r w t).1.2*ᵥ((Paper002.closedRun p q truth s₀ r w t).1.1-truth))
  linarith only [he,h0]

/-- All B.3 perturbation energies follow from the same actual unweighted B.1 loss, including m=0. -/
theorem source_actual_comparison_energy_inputs (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (hb : truth (Fin.natAdd p 0)≠0)
    (Ac Bc : ℝ[X]) (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W)) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    ∃Creg : ℝ,0≤Creg ∧ ∀(s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ)
      (z : ℕ→Vec m) (H D Cstop : ℝ) (N : ℕ),
    let E:=strongEmbedding m (k+1)
    let φ:=fun n=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w n
    let φr:=fun n=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 n) (r n)
    let d:=fun n=>φ n-(E*ᵥz n+φr n)
    let run:=Paper002.closedRun p q truth s₀ r w
    let e:=fun n=>coordinateVector (canonicalError p q m k truth (run n).1.1 Ac Bc S W hbij)
    s₀.1.2.PosDef→0<H→0≤Cstop→
    ‖WithLp.toLp 2 (physicalHistory p q s₀)‖^2≤D→
    (∀n,Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth 0 w n) 0=E*ᵥz n)→
    (∀t≤N,Paper002.energy (run t).1.2 ((run t).1.1-truth)+
      (∑j∈Finset.range t,(Paper002.closedResidual p q truth s₀ r w j)^2)≤Cstop*(D+Real.log (1+(t:ℝ)/H)))→
    (∀t≤N,(∑j∈Finset.range t,‖WithLp.toLp 2 (d j)‖^2)≤
      Creg*(1+Cstop)*(D+Real.log (1+(t:ℝ)/H))) ∧
    (∀t<N,e t ⬝ᵥ(GramCov.referenceGram (fun j : Fin t=>φ j.val)*ᵥe t)≤
      Cstop*(D+Real.log (1+(t:ℝ)/H))) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  obtain ⟨Creg,hCreg,hdrow⟩:=source_closed_projected_error_energy p q (m+(k+1)) truth hB hb Γ
  refine ⟨Creg,hCreg,?_⟩
  intro s₀ r w z H D Cstop N hS hH hCstop hhist hnoise henergy
  let run:=Paper002.closedRun p q truth s₀ r w
  have hV (t : ℕ) : 0≤Paper002.energy (run t).1.2 ((run t).1.1-truth):=by
    have hp:=Paper002.closed_information_positive p q truth s₀ hS r w t
    simpa only [Paper002.energy,star_trivial] using hp.posSemidef.2 ((run t).1.1-truth)
  have hel (t : ℕ) : 0≤Real.log (1+(t:ℝ)/H):=
    Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hH.le))
  have hsum (t : ℕ) (ht : t≤N) : (∑j∈Finset.range t,(Paper002.closedResidual p q truth s₀ r w j)^2)≤
      Cstop*(D+Real.log (1+(t:ℝ)/H)):=by linarith only [henergy t ht,hV t]
  constructor
  · intro t ht
    have hh:=hdrow s₀ r w t
    dsimp only at hh
    have hrow (j : ℕ) :
        Γᵀ*ᵥ(Paper002.closedTrajectory p q truth s₀ r w j-
          Paper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)-
          Paper002.closedPhi p q (fixedStateRun p q truth truth 0 w j) 0)=
        Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j-
          (strongEmbedding m (k+1)*ᵥz j+Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)):=by
      rw [Matrix.mulVec_sub,Matrix.mulVec_sub,hnoise j]
      abel
    simp_rw [hrow,coordinate_square_euclidean] at hh
    have hh' : ‖WithLp.toLp 2 (physicalHistory p q s₀)‖^2≤D+Real.log (1+(t:ℝ)/H):=
      hhist.trans (le_add_of_nonneg_right (hel t))
    exact hh.trans ((mul_le_mul_of_nonneg_left (add_le_add hh' (hsum t ht)) hCreg).trans_eq (by ring))
  · intro t ht
    have hh:=source_actual_gram_energy_le p q m k truth Ac Bc S W hbij s₀ hS r w t
    have hs : 0≤∑j∈Finset.range t,(Paper002.closedResidual p q truth s₀ r w j)^2:=
      Finset.sum_nonneg (fun j hj=>sq_nonneg _)
    exact hh.trans (by linarith only [henergy t ht.le,hs])

end GramCov.RecordMeasure
