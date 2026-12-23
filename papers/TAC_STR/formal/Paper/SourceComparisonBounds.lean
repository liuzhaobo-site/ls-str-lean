import Paper.SourceComparisonApplication
import Paper.SourceZeroStrongRegressorError
import Paper.CompleteCrossSeries
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison
open scoped BigOperators

/-- Finite term estimates for the same real canonical closed loop; the real source B.1 application is supplied below. -/
theorem source_actual_comparison_upper (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Paper002.ClosedState p q) (hS : s₀.1.2.PosDef) (r w : ℕ → ℝ) (z : ℕ → Vec m)
    (L H D K Cxi Cphi Cd Cv δ J X : ℝ) (hL : 1≤L) (hH : L≤H) (hD : 0≤D)
    (hK : 0≤K) (hCphi : 0≤Cphi) (hCd : 0≤Cd) (hCv : 0≤Cv) (hδ : 0≤δ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let E:=strongEmbedding m (k+1)
    let M₀:=Γᵀ*s₀.1.2*Γ
    let φ:=fun n=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w n
    let φr:=fun n=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 n) (r n)
    let o:=fun n=>E*ᵥz n+φr n
    let d:=fun n=>φ n-o n
    let e:=fun n=>coordinateVector (canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w n).1.1 Ac Bc S W hbij)
    let R:=fun t=>Eᵀ*(GramCov.initialReferenceEnvelope M₀ (E*Eᵀ) φr t)⁻¹
    let Xi:=fun t=>∑j∈Finset.range t,(Matrix.vecMulVec (z j) (z j)-(1:Mat m))
    let C:=fun t=>∑j∈Finset.range t,Matrix.vecMulVec (z j) (φr j)
    let bar:=fun t=>R t*ᵥ(∑j∈Finset.range t,w j • o j)
    (∀x : Vec (m+(k+1)),L*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M₀*ᵥx))→
    (∀t : ℕ,‖euclideanOperator (R t)‖≤K/(L+t))→
    (∀t : ℕ,(∑j∈Finset.range t,‖WithLp.toLp 2 (o j)‖^2)≤Cphi*(L+t))→
    ∀ (N : ℕ),
    (∀t<N,∀x : Vec m,‖WithLp.toLp 2 (Xi t*ᵥx)‖^2≤Cxi^2*(L+t)^2*‖WithLp.toLp 2 x‖^2)→
    (∀t<N,‖WithLp.toLp 2 (e t)‖≤δ)→
    (∀t≤N,(∑j∈Finset.range t,‖WithLp.toLp 2 (d j)‖^2)≤Cd*(D+Real.log (1+(t:ℝ)/H)))→
    (∀t<N,e t ⬝ᵥ(GramCov.referenceGram (fun j : Fin t=>φ j.val)*ᵥe t)≤Cv*(D+Real.log (1+(t:ℝ)/H)))→
    (∑t∈Finset.range N,‖WithLp.toLp 2 (R t*ᵥ(∑j∈Finset.range t,w j • d j))‖^2)≤J→
    (∑t∈Finset.range N,(‖WithLp.toLp 2 ((R t*E)*ᵥ(C t*ᵥe t))‖^2+
      ‖WithLp.toLp 2 (R t*ᵥ((C t)ᵀ*ᵥ(Eᵀ*ᵥe t)))‖^2))≤X→
    (∑t∈Finset.range N,‖WithLp.toLp 2 (bar t)‖^2)≤
      8*(1+K^2*Cxi^2)*(∑t∈Finset.range N,‖WithLp.toLp 2 (Eᵀ*ᵥe t)‖^2)+
      48*Cphi*K^2*δ^2*Cd*Real.log (1+(N:ℝ)/H)+
      (16*Paper002.energy s₀.1.2 (s₀.1.1-truth)+8*(J+X)+
        96*(K^2*Cd*Cv)*(D+1)^2/L+48*Cphi*K^2*δ^2*Cd*D) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let E:=strongEmbedding m (k+1)
  let M₀:=Γᵀ*s₀.1.2*Γ
  let φ:=fun n=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w n
  let φr:=fun n=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 n) (r n)
  let o:=fun n=>E*ᵥz n+φr n
  let d:=fun n=>φ n-o n
  let e:=fun n=>coordinateVector (canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w n).1.1 Ac Bc S W hbij)
  let R:=fun t=>Eᵀ*(GramCov.initialReferenceEnvelope M₀ (E*Eᵀ) φr t)⁻¹
  let Xi:=fun t=>∑j∈Finset.range t,(Matrix.vecMulVec (z j) (z j)-(1:Mat m))
  let C:=fun t=>∑j∈Finset.range t,Matrix.vecMulVec (z j) (φr j)
  let bar:=fun t=>R t*ᵥ(∑j∈Finset.range t,w j • o j)
  intro hMlower hR hphi N hXi he hd hV hmart hcross
  let β:=fun t=>Eᵀ*ᵥe t
  let bias:=fun t=>R t*ᵥ(M₀*ᵥe 0)
  let mart:=fun t=>R t*ᵥ(∑j∈Finset.range t,w j • d j)
  let cent:=fun t=>(R t*E)*ᵥ(Xi t*ᵥβ t)
  let lc:=fun t=>(R t*E)*ᵥ(C t*ᵥe t)
  let rc:=fun t=>R t*ᵥ((C t)ᵀ*ᵥβ t)
  let first:=fun t=>R t*ᵥ((∑j∈Finset.range t,Matrix.vecMulVec (o j) (d j))*ᵥe t)
  let second:=fun t=>R t*ᵥ((∑j∈Finset.range t,Matrix.vecMulVec (d j) (φ j))*ᵥe t)
  have hRs (t : ℕ) (x : Vec (m+(k+1))) : ‖WithLp.toLp 2 (R t*ᵥx)‖^2≤K^2/(L+t)^2*‖WithLp.toLp 2 x‖^2 :=
    operator_action_square (R t) K (L+t) hK (by positivity) (hR t) x
  have hi : ∀t<N,bar t=β t-bias t-mart t+cent t+lc t+rc t+first t+second t := by
    intro t ht
    have hh:=source_actual_expanded_score_comparison p q m k truth Ac Bc S W hbij s₀ hS r w z t
    exact hh
  have hc : (∑t∈Finset.range N,‖WithLp.toLp 2 (cent t)‖^2)≤K^2*Cxi^2*(∑t∈Finset.range N,‖WithLp.toLp 2 (β t)‖^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun t ht=>centered_covariance_action E (strong_embedding_isometry m (k+1))
      (R t) (Xi t) K (L+t) Cxi (by positivity) (hRs t) (hXi t (Finset.mem_range.mp ht)) (β t))
  have hfirst:=finite_first_perturbation_before R o d e L Cphi K δ hL hCphi hK hδ hphi N he hR
  have hfirst' : (∑t∈Finset.range N,‖WithLp.toLp 2 (first t)‖^2)≤6*Cphi*K^2*δ^2*Cd*(D+Real.log (1+(N:ℝ)/H)) := by
    exact hfirst.trans (by convert mul_le_mul_of_nonneg_left (hd N le_rfl) (show 0≤6*Cphi*K^2*δ^2 by positivity) using 1 <;> ring)
  have hsecond:=finite_second_perturbation_before R d φ e L H D K Cd Cv hL hH hD hCd hCv N
    (fun t ht=>hRs t) (fun t ht=>hd t ht.le) hV
  have hb:=source_actual_initial_bias_energy p q m k truth Ac Bc S W hbij s₀ hS r L hL hMlower
  have hb' : Summable (fun t=>‖WithLp.toLp 2 (bias t)‖^2) ∧
      (∑'t,‖WithLp.toLp 2 (bias t)‖^2)≤2*Paper002.energy s₀.1.2 (s₀.1.1-truth) := by
    simpa only [bias,R,e,M₀,Γ,E,φr,Paper002.closedRun,←Matrix.mulVec_mulVec] using hb
  have hbl : (∑t∈Finset.range N,‖WithLp.toLp 2 (bias t)‖^2)≤2*Paper002.energy s₀.1.2 (s₀.1.1-truth) := by
    have hh:=hb'.1.sum_le_tsum (Finset.range N) (fun t _=>sq_nonneg ‖WithLp.toLp 2 (bias t)‖)
    exact hh.trans hb'.2
  have hh:=finite_comparison_from_parts bar β bias mart cent lc rc first second N (K^2*Cxi^2)
    (6*Cphi*K^2*δ^2*Cd*(D+Real.log (1+(N:ℝ)/H)))
    (2*Paper002.energy s₀.1.2 (s₀.1.1-truth)) J X (12*(K^2*Cd*Cv)*(D+1)^2/L)
    hi hc hfirst' hbl hmart hcross hsecond
  convert hh using 1 <;> dsimp only [bar,β,e] <;> ring

end GramCov.RecordMeasure
