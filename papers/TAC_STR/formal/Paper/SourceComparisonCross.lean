import Paper.SourceComparisonMartingale
import Paper.CompleteCrossSeries

set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
  MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal ProbabilityTheory

theorem source_rectangular_action_measurable {Ω : Type*} [MeasurableSpace Ω] {a d : ℕ}
    (A : Ω→Matrix (Fin a) (Fin d) ℝ) (hA : ∀i j,Measurable (fun ω=>A ω i j))
    (x : Ω→Vec d) (hx : Measurable x) : Measurable (fun ω=>A ω*ᵥx ω) := by
  apply measurable_pi_lambda
  intro i
  change Measurable (fun ω=>∑j : Fin d,A ω i j*x ω j)
  exact Finset.measurable_sum _ (fun j hj=>(hA i j).mul ((measurable_pi_apply j).comp hx))

/-- The unregularized reference Gram is below the original local comparison envelope. -/
theorem source_reference_gram_le_envelope (m a : ℕ) (A0 : Mat (m+a)) (hA0 : A0.PosDef)
    (rr : ℕ→Vec (m+a)) (H : ℝ) (hH : 0<H) (t : ℕ) (x : Vec (m+a)) :
    x ⬝ᵥ(GramCov.referenceGram (fun j : Fin t=>rr j.val)*ᵥx)≤
      x ⬝ᵥ(referenceEnvelope A0 (strongEmbedding m a*(strongEmbedding m a)ᵀ) rr H t*ᵥx) := by
  let E:=strongEmbedding m a
  let P:=E*Eᵀ
  have hPs : Pᵀ=P:=by dsimp only [P];rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  have hPi : P*P=P:=by
    dsimp only [P]
    calc _=E*(Eᵀ*E)*Eᵀ:=by simp only [Matrix.mul_assoc]
         _=E*Eᵀ:=by rw [strong_embedding_isometry,Matrix.mul_one]
  have hp:=projection_pair_energy P hPs hPi x
  have hprior : 0≤x ⬝ᵥ(A0*ᵥx):=by simpa only [star_trivial] using hA0.posSemidef.2 x
  have hell : 0≤Real.log (1+(t:ℝ)/H):=Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hH.le))
  have hn : 0≤(t:ℝ):=Nat.cast_nonneg _
  have hG : GramCov.referenceGram (fun j : Fin t=>rr j.val)=∑j∈Finset.range t,Matrix.vecMulVec (rr j) (rr j):=by
    simp only [GramCov.referenceGram]
    exact Fin.sum_univ_eq_sum_range (fun j=>Matrix.vecMulVec (rr j) (rr j)) t
  rw [hG]
  change _≤x ⬝ᵥ(referenceEnvelope A0 P rr H t*ᵥx)
  simp only [referenceEnvelope,GramCov.initialReferenceEnvelope,Matrix.add_mulVec,Matrix.smul_mulVec,
    dotProduct_add,dotProduct_smul,smul_eq_mul]
  nlinarith only [hprior,mul_nonneg hn hp.1,mul_nonneg hell hp.2.1]

/-- The actual stopped information comparison and real V give exactly the two inputs for the random cross series. -/
theorem source_actual_stopped_cross_energy (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Paper002.ClosedState p q) (hS : s₀.1.2.PosDef) (r w : ℕ→ℝ)
    (L H D Cstop c0 : ℝ) (hL : 1≤L) (hH : L≤H) (hD : D≤L)
    (hCstop : 0≤Cstop) (hc0 : 0<c0) (t : ℕ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let E:=strongEmbedding m (k+1)
    let M0:=Γᵀ*s₀.1.2*Γ
    let M:=Γᵀ*(Paper002.closedRun p q truth s₀ r w t).1.2*Γ
    let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
    let e:=canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w t).1.1 Ac Bc S W hbij
    (∀x : Vec (m+(k+1)),L*coordinateSquare x≤x ⬝ᵥ(M0*ᵥx))→
    (∀x : Vec (m+(k+1)),c0*(x ⬝ᵥ(referenceEnvelope M0 (E*Eᵀ) rr H t*ᵥx))≤x ⬝ᵥ(M*ᵥx))→
    coordinateVector e ⬝ᵥ(M*ᵥcoordinateVector e)≤Cstop*(D+Real.log (1+(t:ℝ)/H))→
    (coordinateVector e ⬝ᵥ(GramCov.referenceGram (fun j : Fin t=>rr j.val)*ᵥcoordinateVector e)≤
      (Cstop/c0)*(D+Real.log (1+(t:ℝ)/H))) ∧
    (‖WithLp.toLp 2 (Eᵀ*ᵥcoordinateVector e)‖^2≤(Cstop/c0)*(D+Real.log (1+(t:ℝ)/H))/(L+t)) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let E:=strongEmbedding m (k+1)
  let M0:=Γᵀ*s₀.1.2*Γ
  let M:=Γᵀ*(Paper002.closedRun p q truth s₀ r w t).1.2*Γ
  let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
  let e:=canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w t).1.1 Ac Bc S W hbij
  intro hprior hcompare hV
  have hMpos:=source_closed_coordinate_positive p q m k truth Ac Bc S W hbij s₀ hS r w t
  have hM0pos:=rectangular_congruence_positive Γ s₀.1.2 hS (source_coordinate_bijective p q m k Ac Bc S W hbij).1
  have hHp : 0<H:=lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hL) hH
  have hG:=source_reference_gram_le_envelope m (k+1) M0 hM0pos rr H hHp t (coordinateVector e)
  have hg:= (mul_le_mul_of_nonneg_left hG hc0.le).trans ((hcompare (coordinateVector e)).trans hV)
  have hb:=actual_stopped_block_gain m (k+1) M0 M hMpos rr t e 0 c0 Cstop L H D hc0 hCstop
    (lt_of_lt_of_le zero_lt_one hL) hH hD hprior hcompare hV
  constructor
  · have hh : coordinateVector e ⬝ᵥ(GramCov.referenceGram (fun j : Fin t=>rr j.val)*ᵥcoordinateVector e)≤
        (Cstop*(D+Real.log (1+(t:ℝ)/H)))/c0:=
      (le_div_iff₀ hc0).mpr (by simpa only [mul_comm] using hg)
    convert hh using 1 <;> ring
  · rw [strong_embedding_coordinate]
    convert hb.1 using 1 <;> field_simp <;> ring

end GramCov.RecordMeasure
