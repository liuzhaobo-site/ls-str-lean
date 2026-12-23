import Paper.SourceCoordinateMatrix
import Paper.SourceCoordinateNoise
import Paper.JointRemainder

set_option autoImplicit false
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking

theorem block_noise_pairing_square {m a : ℕ} (e : Coordinates m a)
    (ns : EuclideanSpace ℝ (Fin m)) (nw : EuclideanSpace ℝ (Fin a)) (C v : ℝ)
    (hC : 0≤C) (he : ‖e‖≤1) (hs : ‖ns‖^2≤C*v^2) (hw : ‖nw‖^2≤C*‖e.1‖^2*v^2) :
    (coordinateVector (ns,nw) ⬝ᵥcoordinateVector e)^2≤4*C*‖e.1‖^2*v^2 := by
  have hsplit : coordinateVector (ns,nw) ⬝ᵥcoordinateVector e=
      WithLp.ofLp ns ⬝ᵥWithLp.ofLp e.1+WithLp.ofLp nw ⬝ᵥWithLp.ofLp e.2:=by
    simp only [coordinateVector,dotProduct,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
  have hcs:=GramCov.dot_square_le_energy (WithLp.ofLp ns) (WithLp.ofLp e.1)
  have hcw:=GramCov.dot_square_le_energy (WithLp.ofLp nw) (WithLp.ofLp e.2)
  have hnorm (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : (∑i,x i^2)=‖x‖^2:=by
    simpa only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  change (WithLp.ofLp ns ⬝ᵥWithLp.ofLp e.1)^2≤(∑i,ns i^2)*(∑i,e.1 i^2) at hcs
  change (WithLp.ofLp nw ⬝ᵥWithLp.ofLp e.2)^2≤(∑i,nw i^2)*(∑i,e.2 i^2) at hcw
  rw [hnorm m ns,hnorm m e.1] at hcs
  rw [hnorm a nw,hnorm a e.2] at hcw
  have hα : ‖e.2‖^2≤1:=by
    have hh:=(norm_snd_le e).trans he
    nlinarith [norm_nonneg e.2]
  have hs' := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖e.1‖)
  have hw' := mul_le_mul_of_nonneg_right hw (sq_nonneg ‖e.2‖)
  have hw'' := mul_le_mul_of_nonneg_left hα (show 0≤C*‖e.1‖^2*v^2 by positivity)
  rw [hsplit]
  nlinarith [sq_nonneg ((WithLp.ofLp ns ⬝ᵥWithLp.ofLp e.1)-(WithLp.ofLp nw ⬝ᵥWithLp.ofLp e.2))]

theorem split_residual_square {m a : ℕ} (φ ref η : Vec (m+a)) (e : Coordinates m a)
    (ns : EuclideanSpace ℝ (Fin m)) (nw : EuclideanSpace ℝ (Fin a)) (Cn R v δ : ℝ)
    (hCn : 0≤Cn) (hR : 0≤R) (hδ : 0≤δ) (hδ1 : δ≤1) (he : ‖e‖≤δ)
    (hs : ‖ns‖^2≤Cn*v^2) (hw : ‖nw‖^2≤Cn*‖e.1‖^2*v^2)
    (hr : coordinateSquare ref≤R) (hφ : φ=coordinateVector (ns,nw)+ref+η) :
    (φ ⬝ᵥcoordinateVector e)^2≤12*Cn*‖e.1‖^2*v^2+6*R*δ^2+6*δ^2*coordinateSquare η := by
  have hc : coordinateSquare (coordinateVector e)≤2*δ^2:=by
    rw [coordinate_vector_square]
    have hb:=(norm_fst_le e).trans he
    have ha:=(norm_snd_le e).trans he
    nlinarith [norm_nonneg e.1,norm_nonneg e.2]
  have hnoise:=block_noise_pairing_square e ns nw Cn v hCn (he.trans hδ1) hs hw
  have hrc:=GramCov.dot_square_le_energy ref (coordinateVector e)
  have hec:=GramCov.dot_square_le_energy η (coordinateVector e)
  change (ref ⬝ᵥcoordinateVector e)^2≤coordinateSquare ref*coordinateSquare (coordinateVector e) at hrc
  change (η ⬝ᵥcoordinateVector e)^2≤coordinateSquare η*coordinateSquare (coordinateVector e) at hec
  have href:=mul_le_mul hr hc (Finset.sum_nonneg (fun i hi=>sq_nonneg _)) hR
  have heta:=mul_le_mul_of_nonneg_left hc (show 0≤coordinateSquare η from Finset.sum_nonneg (fun i hi=>sq_nonneg _))
  rw [hφ,add_dotProduct,add_dotProduct]
  nlinarith [sq_nonneg ((coordinateVector (ns,nw) ⬝ᵥcoordinateVector e)-(ref ⬝ᵥcoordinateVector e)),
    sq_nonneg ((ref ⬝ᵥcoordinateVector e)-(η ⬝ᵥcoordinateVector e)),
    sq_nonneg ((η ⬝ᵥcoordinateVector e)-(coordinateVector (ns,nw) ⬝ᵥcoordinateVector e))]

theorem source_ce_coordinate_residual (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s : Paper002.ClosedState p q) (r : ℝ) (hgain : Paper002.closedGain p q s≠0) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let e:=coordinateVector (canonicalError p q m k truth s.1.1 Ac Bc S W hbij)
    Paper002.closedPhi p q s r ⬝ᵥtruth-r=-((Γᵀ*ᵥPaper002.closedPhi p q s r) ⬝ᵥe) := by
  dsimp only
  have hc:=Paper002.closed_ce p q s r hgain
  have hh:=congrArg (fun x : Vec (p+(q+1))=>Paper002.closedPhi p q s r ⬝ᵥx)
    (source_coordinate_error_reconstruction p q m k truth s.1.1 Ac Bc S W hbij)
  dsimp only at hh
  rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,dotProduct_sub,hc] at hh
  linarith

end GramCov.LocalEnergy
