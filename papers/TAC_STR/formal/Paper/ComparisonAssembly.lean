import Paper.ComparisonDecomposition
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace GramCov.ScoreComparison
open Matrix RLS Real MeasureTheory ProbabilityTheory Filter Set AuxiliaryCovariance
open scoped BigOperators MatrixOrder ProbabilityTheory

theorem finite_comparison_from_parts {d : ℕ}
    (bar β bias mart centered leftCross rightCross first second : ℕ → Vec d)
    (N : ℕ) (A B I J X Y : ℝ)
    (hidentity : ∀t<N,bar t=β t-bias t-mart t+centered t+leftCross t+rightCross t+first t+second t)
    (hcenter : (∑t∈Finset.range N,‖WithLp.toLp 2 (centered t)‖^2)≤A*(∑t∈Finset.range N,‖WithLp.toLp 2 (β t)‖^2))
    (hfirst : (∑t∈Finset.range N,‖WithLp.toLp 2 (first t)‖^2)≤B)
    (hbias : (∑t∈Finset.range N,‖WithLp.toLp 2 (bias t)‖^2)≤I)
    (hmart : (∑t∈Finset.range N,‖WithLp.toLp 2 (mart t)‖^2)≤J)
    (hcross : (∑t∈Finset.range N,(‖WithLp.toLp 2 (leftCross t)‖^2+‖WithLp.toLp 2 (rightCross t)‖^2))≤X)
    (hsecond : (∑t∈Finset.range N,‖WithLp.toLp 2 (second t)‖^2)≤Y) :
    (∑t∈Finset.range N,‖WithLp.toLp 2 (bar t)‖^2)≤
      8*(1+A)*(∑t∈Finset.range N,‖WithLp.toLp 2 (β t)‖^2)+8*B+8*(I+J+X+Y) := by
  have hh:(∑t∈Finset.range N,‖WithLp.toLp 2 (bar t)‖^2)≤
      ∑t∈Finset.range N,8*(‖WithLp.toLp 2 (β t)‖^2+‖WithLp.toLp 2 (bias t)‖^2+
        ‖WithLp.toLp 2 (mart t)‖^2+‖WithLp.toLp 2 (centered t)‖^2+
        ‖WithLp.toLp 2 (leftCross t)‖^2+‖WithLp.toLp 2 (rightCross t)‖^2+
        ‖WithLp.toLp 2 (first t)‖^2+‖WithLp.toLp 2 (second t)‖^2):=by
    apply Finset.sum_le_sum
    intro t ht
    rw [hidentity t (Finset.mem_range.mp ht)]
    exact eight_term_square _ _ _ _ _ _ _ _
  simp only [←Finset.mul_sum,Finset.sum_add_distrib] at hh hcross
  linarith

noncomputable def deterministicIdeal {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ)
    (F : Mat m) (c : Vec m) (w : ℕ → ℝ) (r : ℕ → Vec d) (t : ℕ) : Vec d :=
  idealRegressor E F c (fun j (_ : Unit)=>w j) (fun j _=>r j) t ()
noncomputable def deterministicError {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ)
    (F : Mat m) (c : Vec m) (M : Mat d) (w : ℕ → ℝ) (r drow : ℕ → Vec d)
    (estimate0 truth : Vec d) (t : ℕ) : Vec d :=
  let φ:=fun j=>deterministicIdeal E F c w r j+drow j
  estimates M φ (fun j=>φ j ⬝ᵥtruth+w j) estimate0 t-truth
noncomputable def deterministicOperator {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ)
    (M : Mat d) (r : ℕ → Vec d) (t : ℕ) : Matrix (Fin m) (Fin d) ℝ :=
  Eᵀ*(initialReferenceEnvelope M (E*Eᵀ) r t)⁻¹
noncomputable def deterministicXi {m : ℕ} (F : Mat m) (c : Vec m) (w : ℕ → ℝ) (t : ℕ) : Mat m :=
  ∑j∈Finset.range t,(vecMulVec (linearNoiseRun F c (fun j (_ : Unit)=>w j) j ())
    (linearNoiseRun F c (fun j (_ : Unit)=>w j) j ())-(1:Mat m))
noncomputable def deterministicCross {m d : ℕ} (F : Mat m) (c : Vec m)
    (w : ℕ → ℝ) (r : ℕ → Vec d) (t : ℕ) : Matrix (Fin m) (Fin d) ℝ :=
  ∑j∈Finset.range t,vecMulVec (linearNoiseRun F c (fun j (_ : Unit)=>w j) j ()) (r j)

theorem actual_comparison_upper {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1)
    (F : Mat m) (c : Vec m) (M : Mat d) (hM : M.PosDef)
    (w : ℕ → ℝ) (r drow : ℕ → Vec d) (estimate0 truth : Vec d)
    (L H D K Cxi Cphi Cd Cv δ J X : ℝ) (hL : 1≤L) (hH : L≤H) (hD : 0≤D)
    (hK : 0≤K) (hCphi : 0≤Cphi) (hCd : 0≤Cd) (hCv : 0≤Cv) (hδ : 0≤δ)
    (hMlower : ∀x : Vec d,L*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M *ᵥx))
    (hR : ∀t : ℕ,‖euclideanOperator (deterministicOperator E M r t)‖≤K/(L+t))
    (hphi : ∀t : ℕ,(∑j∈Finset.range t,‖WithLp.toLp 2 (deterministicIdeal E F c w r j)‖^2)≤Cphi*(L+t))
    (N : ℕ)
    (hXi : ∀t<N,∀x : Vec m,‖WithLp.toLp 2 (deterministicXi F c w t *ᵥx)‖^2≤
      Cxi^2*(L+t)^2*‖WithLp.toLp 2 x‖^2)
    (he : ∀t<N,‖WithLp.toLp 2 (deterministicError E F c M w r drow estimate0 truth t)‖≤δ)
    (hd : ∀t≤N,(∑j∈Finset.range t,‖WithLp.toLp 2 (drow j)‖^2)≤Cd*(D+Real.log (1+(t:ℝ)/H)))
    (hV : ∀t<N,let φ:=fun j=>deterministicIdeal E F c w r j+drow j
      let e:=deterministicError E F c M w r drow estimate0 truth t
      e ⬝ᵥ(referenceGram (fun j : Fin t=>φ j.val) *ᵥe)≤Cv*(D+Real.log (1+(t:ℝ)/H)))
    (hmart : (∑t∈Finset.range N,‖WithLp.toLp 2 (deterministicOperator E M r t *ᵥ
      (∑j∈Finset.range t,w j •drow j))‖^2)≤J)
    (hcross : (∑t∈Finset.range N,let R:=deterministicOperator E M r t
      let C:=deterministicCross F c w r t
      let e:=deterministicError E F c M w r drow estimate0 truth t
      ‖WithLp.toLp 2 ((R*E) *ᵥ(C *ᵥe))‖^2+‖WithLp.toLp 2 (R *ᵥ(Cᵀ *ᵥ(Eᵀ *ᵥe)))‖^2)≤X) :
    (∑t∈Finset.range N,‖WithLp.toLp 2 (AuxiliaryScore.projectedAuxiliaryScore E F c (fun _ : Unit=>M)
      (fun j _=>w j) (fun j _=>r j) t ())‖^2)≤
      8*(1+K^2*Cxi^2)*(∑t∈Finset.range N,‖WithLp.toLp 2 (Eᵀ *ᵥdeterministicError E F c M w r drow estimate0 truth t)‖^2)+
      48*Cphi*K^2*δ^2*Cd*Real.log (1+(N:ℝ)/H)+
      (16*((estimate0-truth) ⬝ᵥ(M *ᵥ(estimate0-truth)))+8*(J+X)+
        96*(K^2*Cd*Cv)*(D+1)^2/L+48*Cphi*K^2*δ^2*Cd*D) := by
  let R:=deterministicOperator E M r
  let e:=deterministicError E F c M w r drow estimate0 truth
  let o:=deterministicIdeal E F c w r
  let φ:=fun j=>o j+drow j
  let β:=fun t=>Eᵀ *ᵥe t
  let bias:=fun t=>R t *ᵥ(M *ᵥ(estimate0-truth))
  let mart:=fun t=>R t *ᵥ(∑j∈Finset.range t,w j •drow j)
  let cent:=fun t=>(R t*E) *ᵥ(deterministicXi F c w t *ᵥβ t)
  let lc:=fun t=>(R t*E) *ᵥ(deterministicCross F c w r t *ᵥe t)
  let rc:=fun t=>R t *ᵥ((deterministicCross F c w r t)ᵀ *ᵥβ t)
  let first:=fun t=>R t *ᵥ((∑j∈Finset.range t,vecMulVec (o j) (drow j)) *ᵥe t)
  let second:=fun t=>R t *ᵥ((∑j∈Finset.range t,vecMulVec (drow j) (φ j)) *ᵥe t)
  let bar:=fun t=>AuxiliaryScore.projectedAuxiliaryScore E F c (fun _ : Unit=>M) (fun j _=>w j) (fun j _=>r j) t ()
  have hRs (t : ℕ) (x : Vec d):‖WithLp.toLp 2 (R t *ᵥx)‖^2≤K^2/(L+t)^2*‖WithLp.toLp 2 x‖^2:=
    operator_action_square (R t) K (L+t) hK (by positivity) (hR t) x
  have hi:∀t<N,bar t=β t-bias t-mart t+cent t+lc t+rc t+first t+second t:=by
    intro t ht
    simpa only [bar,β,bias,mart,cent,lc,rc,first,second,R,e,o,φ,deterministicOperator,
      deterministicError,deterministicIdeal,deterministicXi,deterministicCross,idealRegressor] using
      actual_rls_expanded_comparison E hE F c (fun _ : Unit=>M) (fun _=>hM)
        (fun j _=>w j) (fun j _=>r j) (fun j _=>drow j) (fun _=>estimate0) (fun _=>truth) t ()
  have hc:(∑t∈Finset.range N,‖WithLp.toLp 2 (cent t)‖^2)≤K^2*Cxi^2*(∑t∈Finset.range N,‖WithLp.toLp 2 (β t)‖^2):=by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun t ht=>centered_covariance_action E hE (R t) (deterministicXi F c w t)
      K (L+t) Cxi (by positivity) (hRs t) (hXi t (Finset.mem_range.mp ht)) (β t))
  have hfirst:=finite_first_perturbation_before R o drow e L Cphi K δ hL hCphi hK hδ hphi N he hR
  have hfirst':(∑t∈Finset.range N,‖WithLp.toLp 2 (first t)‖^2)≤6*Cphi*K^2*δ^2*Cd*(D+Real.log (1+(N:ℝ)/H)):=by
    exact hfirst.trans (by convert mul_le_mul_of_nonneg_left (hd N le_rfl) (show 0≤6*Cphi*K^2*δ^2 by positivity) using 1 <;> ring)
  have hsecond:=finite_second_perturbation_before R drow φ e L H D K Cd Cv hL hH hD hCd hCv N
    (fun t ht=>hRs t) (fun t ht=>hd t ht.le) hV
  have hb:=actual_initial_bias_energy E hE M hM r (estimate0-truth) L hL (hMlower _)
  have hb' :Summable (fun t=>‖WithLp.toLp 2 (bias t)‖^2) ∧
      (∑'t,‖WithLp.toLp 2 (bias t)‖^2)≤2*((estimate0-truth) ⬝ᵥ(M *ᵥ(estimate0-truth))):=by
    simpa only [bias,R,deterministicOperator,←Matrix.mulVec_mulVec] using hb
  have hbl:(∑t∈Finset.range N,‖WithLp.toLp 2 (bias t)‖^2)≤2*((estimate0-truth) ⬝ᵥ(M *ᵥ(estimate0-truth))):=by
    have hh:=hb'.1.sum_le_tsum (Finset.range N) (fun t _=>sq_nonneg ‖WithLp.toLp 2 (bias t)‖)
    exact hh.trans hb'.2
  have hh:=finite_comparison_from_parts bar β bias mart cent lc rc first second N (K^2*Cxi^2)
    (6*Cphi*K^2*δ^2*Cd*(D+Real.log (1+(N:ℝ)/H)))
    (2*((estimate0-truth) ⬝ᵥ(M *ᵥ(estimate0-truth)))) J X (12*(K^2*Cd*Cv)*(D+1)^2/L)
    hi hc hfirst' hbl hmart hcross hsecond
  convert hh using 1 <;> dsimp only [bar,β,e] <;> ring

end GramCov.ScoreComparison
