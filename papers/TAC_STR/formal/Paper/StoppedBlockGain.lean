import Paper.BlockProjection
import Paper.LeverageComponents
import Paper.FrozenNoiseQuadratic

set_option autoImplicit false
open Real Matrix Paper002 Paper002.Moment GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators
namespace GramCov.LocalEnergy

theorem actual_stopped_block_gain (m a : ℕ) (A M : Mat (m+a)) (hM : M.PosDef)
    (r : ℕ→Vec (m+a)) (N : ℕ) (e : Coordinates m a) (φ : Vec (m+a)) (c C L H D : ℝ)
    (hc : 0<c) (hC : 0≤C) (hL : 0<L) (hH : L≤H) (hD : D≤L)
    (hprior : ∀x : Vec (m+a),L*coordinateSquare x≤x ⬝ᵥ(A*ᵥx))
    (hstop : ∀x : Vec (m+a),c*(x ⬝ᵥ(referenceEnvelope A
      (strongEmbedding m a*(strongEmbedding m a)ᵀ) r H N*ᵥx))≤x ⬝ᵥ(M*ᵥx))
    (henergy : coordinateVector e ⬝ᵥ(M*ᵥcoordinateVector e)≤C*(D+Real.log (1+(N:ℝ)/H))) :
    ‖e.1‖^2≤C*(D+Real.log (1+(N:ℝ)/H))/(c*(L+(N:ℝ))) ∧
    (∀x : Vec (m+a),(coordinateScaling e*ᵥx) ⬝ᵥ(M⁻¹*ᵥ(coordinateScaling e*ᵥx))≤
      ((c+C)/(c^2*(L+(N:ℝ))))*coordinateSquare x) ∧
    coordinateSquare (coordinateScaling e*ᵥ((1+Paper002.leverage M φ)⁻¹ • (M⁻¹*ᵥφ)))≤
      ((c+C)/(c^2*(L+(N:ℝ))))*Paper002.leverage M φ/(1+Paper002.leverage M φ)^2 := by
  have hh:=actual_stopped_embedding_gain (strongEmbedding m a) (strong_embedding_isometry m a)
    A M hM r N (coordinateVector e) φ c C L H D hc hC hL hH hD hprior hstop henergy
  dsimp only at hh
  rw [strong_embedding_coordinate] at hh
  have hβ : ‖WithLp.toLp 2 (WithLp.ofLp e.1)‖=‖e.1‖:=rfl
  simpa only [hβ,actual_block_scaling] using hh

theorem quadratic_three_bound {d : ℕ} (G : Mat d) (hG : G.PosSemidef) (x y z : Vec d) :
    (x+y+z) ⬝ᵥ(G*ᵥ(x+y+z))≤3*(x ⬝ᵥ(G*ᵥx)+y ⬝ᵥ(G*ᵥy)+z ⬝ᵥ(G*ᵥz)) := by
  have hh:=finite_quadratic_coefficient_bound (Finset.univ : Finset (Fin 3)) G hG
    ![x,y,z] (fun _=>1) (fun _=>1) 1 zero_le_one (fun i hi=>zero_lt_one) (fun i hi=>by norm_num)
  simpa [Fin.sum_univ_succ,add_assoc] using hh

theorem leverage_from_three_components {d : ℕ} (M : Mat d) (hM : M.PosDef)
    (φ n r η : Vec d) (A B C X lam E : ℝ) (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (hX : 0≤X) (hlam : 0≤lam) (hE : 0≤E) (hφ : φ=n+r+η)
    (hn : n ⬝ᵥ(M⁻¹*ᵥn)≤A*X) (hr : r ⬝ᵥ(M⁻¹*ᵥr)≤B*lam)
    (hη : η ⬝ᵥ(M⁻¹*ᵥη)≤C*E) :
    Paper002.leverage M φ≤(3*(A+B+C))*(X+lam+E) := by
  have hh:=quadratic_three_bound M⁻¹ hM.inv.posSemidef n r η
  have h1:=mul_le_mul_of_nonneg_right (show A≤A+B+C by linarith) hX
  have h2:=mul_le_mul_of_nonneg_right (show B≤A+B+C by linarith) hlam
  have h3:=mul_le_mul_of_nonneg_right (show C≤A+B+C by linarith) hE
  change φ ⬝ᵥ(M⁻¹*ᵥφ)≤_
  rw [hφ]
  nlinarith only [hh,hn,hr,hη,h1,h2,h3]

end GramCov.LocalEnergy
