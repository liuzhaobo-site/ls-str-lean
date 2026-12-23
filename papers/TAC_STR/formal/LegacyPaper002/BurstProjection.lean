import LegacyPaper002.BurstCoordinatesSource
import Paper.GramInverse
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

noncomputable def rangeProjection {d : ℕ} (G : Mat d) (hG : G.PosSemidef) : Mat d :=
  GramCov.gramInverse G hG.1*G

theorem range_projection_symmetric {d : ℕ} (G : Mat d) (hG : G.PosSemidef) :
    (rangeProjection G hG)ᵀ=rangeProjection G hG := by
  have hs : Gᵀ=G := by simpa [Matrix.IsHermitian,Matrix.conjTranspose] using hG.1
  rw [rangeProjection,Matrix.transpose_mul,hs,GramCov.gram_inverse_transpose G hG,GramCov.gram_inverse_commutes G hG.1]

theorem range_projection_idempotent {d : ℕ} (G : Mat d) (hG : G.PosSemidef) :
    rangeProjection G hG*rangeProjection G hG=rangeProjection G hG := by
  dsimp [rangeProjection]
  rw [←Matrix.mul_assoc,GramCov.gram_inverse_reflexive]

theorem range_projection_kernel {d : ℕ} (G : Mat d) (hG : G.PosSemidef) (v : Vec d) :
    rangeProjection G hG*ᵥv=0 ↔ G*ᵥv=0 := by
  have hGP : G*rangeProjection G hG=G := by
    dsimp [rangeProjection]
    rw [←Matrix.mul_assoc,GramCov.gram_reflexive_inverse]
  constructor
  · intro hv
    have hh := congrArg (fun z => G*ᵥz) hv
    simpa only [Matrix.mulVec_mulVec,hGP,Matrix.mulVec_zero] using hh
  · intro hv
    simp only [rangeProjection,←Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]

theorem range_projection_gram_bound {d : ℕ} (G : Mat d) (hG : G.PosSemidef) :
    ∃ C : ℝ,0<C ∧ ∀ v : Vec d,v ⬝ᵥ(rangeProjection G hG*ᵥv)≤C*(v ⬝ᵥ(G*ᵥv)) := by
  let P := rangeProjection G hG
  let GI := GramCov.gramInverse G hG.1
  let M := matrixAbsSum GI
  have hM : 0≤M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨M+1,by positivity,fun v => ?_⟩
  have hP := range_projection_idempotent G hG
  have hPs := range_projection_symmetric G hG
  have hcoord : coordinateSquare (P*ᵥv)=v ⬝ᵥ(P*ᵥv) := by
    have hh := transpose_mulVec_dot P v (P*ᵥv)
    change Pᵀ=P at hPs
    rw [hPs,Matrix.mulVec_mulVec] at hh
    change P*P=P at hP
    rw [hP] at hh
    simpa only [dotProduct,coordinateSquare,pow_two] using hh
  have hq0 : 0≤v ⬝ᵥ(P*ᵥv) := by rw [←hcoord];exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg0 : 0≤v ⬝ᵥ(G*ᵥv) := by simpa only [star_trivial] using hG.2 v
  have hy : G*ᵥ(GI*ᵥ(P*ᵥv))=P*ᵥv := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    have he : G*GI=P := GramCov.gram_inverse_commutes G hG.1
    rw [he,hP]
  have hp := GramCov.gram_inverse_pairing G hG (P*ᵥv) v hy
  rw [dotProduct_comm (P*ᵥv) v] at hp
  have hbound := quadratic_coordinate_bound GI (P*ᵥv)
  rw [hcoord] at hbound
  have hm := mul_le_mul_of_nonneg_right hbound hg0
  change (v ⬝ᵥ(P*ᵥv))^2≤((P*ᵥv) ⬝ᵥ(GI*ᵥ(P*ᵥv)))*(v ⬝ᵥ(G*ᵥv)) at hp
  have hq : v ⬝ᵥ(P*ᵥv)≤M*(v ⬝ᵥ(G*ᵥv)) := by
    by_cases hz : v ⬝ᵥ(P*ᵥv)=0
    · rw [hz];exact mul_nonneg hM hg0
    · by_contra hb
      have hpos : 0<(v ⬝ᵥ(P*ᵥv))*((v ⬝ᵥ(P*ᵥv))-M*(v ⬝ᵥ(G*ᵥv))) :=
        mul_pos (lt_of_le_of_ne hq0 (Ne.symm hz)) (sub_pos.mpr (lt_of_not_ge hb))
      nlinarith only [hp,hm,hpos]
  change v ⬝ᵥ(P*ᵥv)≤(M+1)*(v ⬝ᵥ(G*ᵥv))
  nlinarith only [hq,hg0]

end Paper002.Moment.BurstWindow
