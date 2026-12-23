import Paper.SourceActualStrongUpper
import Paper.InformationWindows

set_option autoImplicit false
set_option maxHeartbeats 7500000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators

/-- The finite information matrix tests exactly the actual observed projection squares. -/
theorem information_quadratic_prefix {d : ℕ} (M0 : Mat d) (φ : ℕ→Vec d) (N : ℕ) (x : Vec d) :
    x ⬝ᵥ(Paper002.information M0 φ N*ᵥx)=x ⬝ᵥ(M0*ᵥx)+∑j∈Finset.range N,(x ⬝ᵥφ j)^2 := by
  simp only [Paper002.information,Matrix.add_mulVec,Matrix.sum_mulVec,dotProduct_add,dotProduct_sum,
    Paper002.outer_action,dotProduct_smul,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [dotProduct_comm (φ j) x]
  ring

/-- Stable zero-state noise and the actual d budget give the original actual information upper bound, uniformly in c0 and the entry condition number. -/
theorem source_actual_information_upper (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ)
    (z : ℕ→Vec m) (L H D Cz Cd : ℝ) (hL : 1≤L) (hH : L≤H) (hDL : D≤L)
    (hCz : 0≤Cz) (hCd : 0≤Cd) (N : ℕ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let E:=strongEmbedding m (k+1)
    let P:=E*Eᵀ
    let M0:=Γᵀ*s₀.1.2*Γ
    let M:=Γᵀ*(Paper002.closedRun p q truth s₀ r w N).1.2*Γ
    let φ:=fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j
    let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
    let d:=fun j=>φ j-(E*ᵥz j+rr j)
    let ell:=Real.log (1+(N:ℝ)/H)
    (∀x : Vec (m+(k+1)),L*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M0*ᵥx))→
    (∑j∈Finset.range N,‖WithLp.toLp 2 (z j)‖^2)≤Cz*(L+N)→
    (∑j∈Finset.range N,‖WithLp.toLp 2 (d j)‖^2)≤Cd*(D+ell)→
    ∀x : Vec (m+(k+1)),x ⬝ᵥ(M*ᵥx)≤
      (4+3*Cz+3*Cd)*(x ⬝ᵥ(referenceEnvelope M0 P rr H N*ᵥx)) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let E:=strongEmbedding m (k+1)
  let P:=E*Eᵀ
  let M0:=Γᵀ*s₀.1.2*Γ
  let φ:=fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j
  let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
  let d:=fun j=>φ j-(E*ᵥz j+rr j)
  let ell:=Real.log (1+(N:ℝ)/H)
  intro hprior hnoise hdeviation x
  let sx:=‖WithLp.toLp 2 (Eᵀ*ᵥx)‖^2
  let wx:=x ⬝ᵥ((1-P)*ᵥx)
  let mx:=x ⬝ᵥ(M0*ᵥx)
  let gx:=∑j∈Finset.range N,(x ⬝ᵥrr j)^2
  let bx:=x ⬝ᵥ(referenceEnvelope M0 P rr H N*ᵥx)
  have hPs : Pᵀ=P:=by dsimp only [P];rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  have hPi : P*P=P:=by
    dsimp only [P]
    calc _=E*(Eᵀ*E)*Eᵀ:=by simp only [Matrix.mul_assoc]
         _=E*Eᵀ:=by rw [strong_embedding_isometry,Matrix.mul_one]
  have hpx : x ⬝ᵥ(P*ᵥx)=sx:=by
    dsimp only [P,sx]
    rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose]
    rw [←coordinate_square_euclidean]
    simp only [coordinateSquare,dotProduct,pow_two]
  have hparts:=projection_pair_energy P hPs hPi x
  rw [hpx] at hparts
  have hnorm : ‖WithLp.toLp 2 x‖^2=sx+wx:=by rw [←coordinate_square_euclidean];exact hparts.2.2
  have hLp : 0<L:=lt_of_lt_of_le zero_lt_one hL
  have hHp : 0<H:=hLp.trans_le hH
  have hN : 0≤(N:ℝ):=Nat.cast_nonneg _
  have hel0 : 0≤ell:=Real.log_nonneg (le_add_of_nonneg_right (div_nonneg hN hHp.le))
  have helN : ell≤(N:ℝ):=by
    have hh:=Real.log_le_sub_one_of_pos (by positivity : 0<1+(N:ℝ)/H)
    have hd : (N:ℝ)/H≤(N:ℝ):=div_le_self hN (hL.trans hH)
    dsimp only [ell]
    linarith only [hh,hd]
  have hs0 : 0≤sx:=sq_nonneg _
  have hw0 : 0≤wx:=hparts.2.1
  have hg0 : 0≤gx:=Finset.sum_nonneg (fun j hj=>sq_nonneg _)
  have hm0 : 0≤mx:=(mul_nonneg hLp.le (sq_nonneg _)).trans (hprior x)
  have hbx : bx=mx+(N:ℝ)*sx+gx+ell*wx:=by
    dsimp only [bx,mx,gx,wx,referenceEnvelope,GramCov.initialReferenceEnvelope,ell]
    simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.sum_mulVec,dotProduct_add,
      dotProduct_smul,dotProduct_sum,smul_eq_mul,Paper002.outer_action,hpx]
    congr 2
    apply Finset.sum_congr rfl
    intro j hj
    rw [dotProduct_comm (rr j) x]
    ring
  have hmx : mx≤bx:=by rw [hbx];nlinarith only [mul_nonneg hN hs0,hg0,mul_nonneg hel0 hw0]
  have hg : gx≤bx:=by rw [hbx];nlinarith only [hm0,mul_nonneg hN hs0,mul_nonneg hel0 hw0]
  have hn : (L+(N:ℝ))*sx≤bx:=by
    have hh:=hprior x
    rw [hnorm] at hh
    rw [hbx]
    nlinarith only [hh,mul_nonneg hLp.le hw0,hg0,mul_nonneg hel0 hw0]
  have hd : (D+ell)*‖WithLp.toLp 2 x‖^2≤bx:=by
    have hp:=hprior x
    have hdl:=mul_le_mul_of_nonneg_right hDL (sq_nonneg ‖WithLp.toLp 2 x‖)
    have he:=mul_le_mul_of_nonneg_right helN hs0
    rw [hnorm] at hp hdl ⊢
    rw [hbx]
    nlinarith only [hp,hdl,he,hg0]
  have hcs (u v : Vec (m+(k+1))) : (u ⬝ᵥv)^2≤‖WithLp.toLp 2 u‖^2*‖WithLp.toLp 2 v‖^2:=by
    simpa only [←coordinate_square_euclidean,coordinateSquare,dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hns (j : ℕ) : (x ⬝ᵥ(E*ᵥz j))^2≤sx*‖WithLp.toLp 2 (z j)‖^2:=by
    have hh:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Eᵀ*ᵥx) (z j)
    rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose]
    simpa only [sx,←coordinate_square_euclidean,coordinateSquare,dotProduct] using hh
  have hform : x ⬝ᵥ((Γᵀ*(Paper002.closedRun p q truth s₀ r w N).1.2*Γ)*ᵥx)≤
      mx+3*Cz*(L+N)*sx+3*gx+3*Cd*(D+ell)*‖WithLp.toLp 2 x‖^2:=by
    rw [source_closed_coordinate_information,information_quadratic_prefix]
    have hterm (j : ℕ) : (x ⬝ᵥφ j)^2≤
        3*(sx*‖WithLp.toLp 2 (z j)‖^2+(x ⬝ᵥrr j)^2+‖WithLp.toLp 2 x‖^2*‖WithLp.toLp 2 (d j)‖^2):=by
      have he : φ j=E*ᵥz j+rr j+d j:=by dsimp only [d];abel
      rw [he,dotProduct_add,dotProduct_add]
      have hdcs:=hcs x (d j)
      have hncs:=hns j
      nlinarith [sq_nonneg (x ⬝ᵥ(E*ᵥz j)-x ⬝ᵥrr j),sq_nonneg (x ⬝ᵥ(E*ᵥz j)-x ⬝ᵥd j),sq_nonneg (x ⬝ᵥrr j-x ⬝ᵥd j)]
    have hs:=Finset.sum_le_sum (s:=Finset.range N) (fun j hj=>hterm j)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hs
    have hz:=mul_le_mul_of_nonneg_left hnoise hs0
    have hd':=mul_le_mul_of_nonneg_left hdeviation (sq_nonneg ‖WithLp.toLp 2 x‖)
    change _≤mx+3*Cz*(L+N)*sx+3*gx+3*Cd*(D+ell)*‖WithLp.toLp 2 x‖^2
    nlinarith only [hs,hz,hd']
  have hn':=mul_le_mul_of_nonneg_left hn (by positivity : 0≤3*Cz)
  have hd':=mul_le_mul_of_nonneg_left hd (by positivity : 0≤3*Cd)
  change _≤(4+3*Cz+3*Cd)*bx
  nlinarith only [hform,hn',hd',hmx,hg]

end GramCov.RecordMeasure
