import Paper.ActualReferenceUniform
import Paper.SourceCoordinateNoise
import Paper.SourcePredictability
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators
namespace GramCov.LocalEnergy
open Paper002.Moment.BurstWindow

theorem coordinate_block_energies_le (m a : ℕ) (v : Vec (m+a)) :
    (∑i : Fin m,v (Fin.castAdd a i)^2)≤coordinateSquare v ∧
    (∑i : Fin a,v (Fin.natAdd m i)^2)≤coordinateSquare v := by
  have h : coordinateSquare v=(∑i : Fin m,v (Fin.castAdd a i)^2)+(∑i : Fin a,v (Fin.natAdd m i)^2):=by
    simp only [coordinateSquare,Fin.sum_univ_add]
  rw [h]
  exact ⟨le_add_of_nonneg_right (Finset.sum_nonneg (fun i hi=>sq_nonneg _)),le_add_of_nonneg_left (Finset.sum_nonneg (fun i hi=>sq_nonneg _))⟩

theorem finite_three_square_energy (d : ℕ) (x y z : Vec d) :
    (∑i,(x i+y i+z i)^2)≤3*((∑i,x i^2)+(∑i,y i^2)+(∑i,z i^2)) := by
  have hh:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈Finset.univ)=>
    show (x i+y i+z i)^2≤3*(x i^2+y i^2+z i^2) from by
      nlinarith only [sq_nonneg (x i-y i),sq_nonneg (x i-z i),sq_nonneg (y i-z i)])
  simpa only [Finset.mul_sum,Finset.sum_add_distrib,mul_add] using hh

theorem source_actual_block_regressor_envelopes (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q+1)
    (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) :
    let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧
      ∀σ : ℝ,ρ≤σ→σ<1→
      ∀(s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (N : ℕ) (Y : ℝ),
      let e:=canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w N).1.1 Ac Bc S W hbij
      let φ:=Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w N
      let η:=Γᵀ*ᵥ(Paper002.closedTrajectory p q truth s₀ r w N-
        Paper002.closedPhi p q (fixedStateRun p q truth (Paper002.closedRun p q truth s₀ r w N).1.1 r w N) (r N))
      let v:=∑j∈Finset.range N,σ^(N-(j+1))*|w j|
      0≤Y→(∀j,|r j|≤Y)→‖e‖≤δ→Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w N)≠0→
      (∑i : Fin m,φ (Fin.castAdd (k+1) i)^2)≤C*(1+Y^2)*(1+v^2+coordinateSquare η) ∧
      (∑i : Fin (k+1),φ (Fin.natAdd m i)^2)≤C*(1+Y^2)*(1+‖e.1‖^2*v^2+coordinateSquare η) := by
  dsimp only
  let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  obtain ⟨δn,Cn,ρ,hδn,hCn,hρ,hρ1,hNoise⟩:=source_strong_weak_noise_bound p q m k D Ac Bc hAc hA hB hsize hTrueA hTrueB hmin S hS W
  obtain ⟨δr,Cr,hδr,hCr,hRef⟩:=source_frozen_reference_uniform p q m k (m+(k+1)) truth D Ac Bc hmodelA hmodelB hTrueA hTrueB hmin S W Γ
  let C:=3*(1+Cn+Cr^2)
  have hC : 0≤C:=by dsimp only [C];positivity
  refine ⟨min δn δr,C,ρ,lt_min hδn hδr,hC,hρ,hρ1,?_⟩
  intro σ hρσ hσ1 s₀ r w N Y
  let e:=canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w N).1.1 Ac Bc S W hbij
  let θ:=(Paper002.closedRun p q truth s₀ r w N).1.1
  let nr:=Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth θ 0 w N) 0
  let rr:=Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth θ r 0 N) (r N)
  let η:=Γᵀ*ᵥ(Paper002.closedTrajectory p q truth s₀ r w N-Paper002.closedPhi p q (fixedStateRun p q truth θ r w N) (r N))
  let v:=∑j∈Finset.range N,σ^(N-(j+1))*|w j|
  intro hY hr he hg
  have hθ : perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)=θ:=canonical_error_reconstruction p q m k truth θ Ac Bc S W hbij
  have hn:=hNoise e (he.trans (min_le_left _ _)) truth w hmodelA hmodelB (by simpa only [hθ] using hg) N
  have hr0:=hRef e (he.trans (min_le_right _ _)) r Y hY hr (by simpa only [hθ] using hg) N
  rw [hθ] at hn hr0
  have henv : (∑j∈Finset.range N,ρ^(N-(j+1))*|w j|)^2≤v^2:=pow_le_pow_left₀
    (Finset.sum_nonneg (fun j hj=>mul_nonneg (pow_nonneg hρ.le _) (abs_nonneg _)))
    (finite_noise_envelope_monotone ρ σ hρ.le hρσ w N) 2
  have hns : (∑i : Fin m,nr (Fin.castAdd (k+1) i)^2)≤Cn*v^2:=by
    have hh : (∑i : Fin m,nr (Fin.castAdd (k+1) i)^2)≤Cn*(∑j∈Finset.range N,ρ^(N-(j+1))*|w j|)^2:=by simpa only [←coordinate_square_euclidean] using hn.1
    exact hh.trans (mul_le_mul_of_nonneg_left henv hCn)
  have hnw : (∑i : Fin (k+1),nr (Fin.natAdd m i)^2)≤Cn*‖e.1‖^2*v^2:=by
    have hh : (∑i : Fin (k+1),nr (Fin.natAdd m i)^2)≤Cn*‖e.1‖^2*(∑j∈Finset.range N,ρ^(N-(j+1))*|w j|)^2:=by simpa only [←coordinate_square_euclidean] using hn.2
    exact hh.trans (mul_le_mul_of_nonneg_left henv (mul_nonneg hCn (sq_nonneg _)))
  have hrE : coordinateSquare rr≤Cr^2*Y^2:=by
    rw [coordinate_square_euclidean]
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hr0 2
  have hsplit : Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w N=nr+rr+η:=by
    dsimp only [nr,rr,η]
    rw [Matrix.mulVec_sub,frozen_regressor_additive_split p q truth θ r w hg N,Matrix.mulVec_add]
    abel
  have hcoeff : 3*Cn≤C*(1+Y^2) ∧ 3*Cr^2*Y^2≤C*(1+Y^2) ∧ 3≤C*(1+Y^2):=by
    dsimp only [C]
    constructor
    · nlinarith only [hCn,sq_nonneg Cr,sq_nonneg Y,mul_nonneg hCn (sq_nonneg Y),mul_nonneg (sq_nonneg Cr) (sq_nonneg Y)]
    · constructor <;> nlinarith only [hCn,sq_nonneg Cr,sq_nonneg Y,mul_nonneg hCn (sq_nonneg Y),mul_nonneg (sq_nonneg Cr) (sq_nonneg Y)]
  have hη : 0≤coordinateSquare η:=Finset.sum_nonneg (fun i hi=>sq_nonneg _)
  have hbound (d : ℕ) (ix : Fin d→Fin (m+(k+1))) (X : ℝ) (hX : 0≤X)
      (hn : (∑i,nr (ix i)^2)≤Cn*X)
      (hr : (∑i,rr (ix i)^2)≤coordinateSquare rr)
      (he : (∑i,η (ix i)^2)≤coordinateSquare η) :
      (∑i,((nr+rr+η) (ix i))^2)≤C*(1+Y^2)*(1+X+coordinateSquare η):=by
    have hh:=finite_three_square_energy d (fun i=>nr (ix i)) (fun i=>rr (ix i)) (fun i=>η (ix i))
    calc
      _≤3*((Cn*X)+(Cr^2*Y^2)+coordinateSquare η):=by simpa only [Pi.add_apply] using hh.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hn (hr.trans hrE)) he) (by norm_num))
      _≤(C*(1+Y^2))*X+C*(1+Y^2)+(C*(1+Y^2))*coordinateSquare η:=by
        have hx:=mul_le_mul_of_nonneg_right hcoeff.1 hX
        have hy:=mul_le_mul_of_nonneg_right hcoeff.2.2 hη
        nlinarith only [hx,hcoeff.2.1,hy]
      _=C*(1+Y^2)*(1+X+coordinateSquare η):=by ring
  rw [hsplit]
  exact ⟨hbound m (Fin.castAdd (k+1)) (v^2) (sq_nonneg _) hns (coordinate_block_energies_le m (k+1) rr).1 (coordinate_block_energies_le m (k+1) η).1,
    hbound (k+1) (Fin.natAdd m) (‖e.1‖^2*v^2) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (by simpa only [mul_assoc] using hnw) (coordinate_block_energies_le m (k+1) rr).2 (coordinate_block_energies_le m (k+1) η).2⟩

end GramCov.LocalEnergy
