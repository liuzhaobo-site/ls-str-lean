import Paper.ComparisonAssembly
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace GramCov.ScoreComparison
open Matrix RLS Real MeasureTheory ProbabilityTheory Filter Set AuxiliaryCovariance
open scoped BigOperators MatrixOrder ProbabilityTheory

theorem actual_comparison_lower {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1)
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
      ‖WithLp.toLp 2 ((R*E) *ᵥ(C *ᵥe))‖^2+‖WithLp.toLp 2 (R *ᵥ(Cᵀ *ᵥ(Eᵀ *ᵥe)))‖^2)≤X)
    (cAux Raux : ℝ)
    (haux : cAux*Real.log (1+(N:ℝ)/H)-Raux≤
      (∑t∈Finset.range N,‖WithLp.toLp 2 (AuxiliaryScore.projectedAuxiliaryScore E F c (fun _ : Unit=>M)
        (fun j _=>w j) (fun j _=>r j) t ())‖^2)) :
    ((cAux-48*Cphi*K^2*δ^2*Cd)*Real.log (1+(N:ℝ)/H)-Raux-
      (16*((estimate0-truth) ⬝ᵥ(M *ᵥ(estimate0-truth)))+8*(J+X)+
        96*(K^2*Cd*Cv)*(D+1)^2/L+48*Cphi*K^2*δ^2*Cd*D))/(8*(1+K^2*Cxi^2))≤
      (∑t∈Finset.range N,‖WithLp.toLp 2 (Eᵀ *ᵥdeterministicError E F c M w r drow estimate0 truth t)‖^2) := by
  have hup:=actual_comparison_upper E hE F c M hM w r drow estimate0 truth
    L H D K Cxi Cphi Cd Cv δ J X hL hH hD hK hCphi hCd hCv hδ hMlower hR hphi N hXi he hd hV hmart hcross
  apply (div_le_iff₀ (by positivity : (0:ℝ)<8*(1+K^2*Cxi^2))).mpr
  nlinarith

end GramCov.ScoreComparison
