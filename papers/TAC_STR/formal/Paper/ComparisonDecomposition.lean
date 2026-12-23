import Paper.ScoreComparison
import Paper.RetainedPerturbation
import Paper.HardyPerturbation
import Paper.PerturbationEnergy
set_option autoImplicit false
namespace GramCov.ScoreComparison
open Matrix RLS Real MeasureTheory ProbabilityTheory Filter Set AuxiliaryCovariance
open scoped BigOperators MatrixOrder ProbabilityTheory

theorem outer_perturbed_expansion {d : ℕ} (u r e : Vec d) :
    vecMulVec (u+r+e) (u+r+e)=vecMulVec u u+vecMulVec r r+
      vecMulVec u r+vecMulVec r u+vecMulVec (u+r) e+vecMulVec e (u+r+e) := by
  ext i k
  simp only [vecMulVec_apply,Pi.add_apply,Matrix.add_apply]
  ring

theorem embedded_outer {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (z : Vec m) :
    vecMulVec (E *ᵥz) (E *ᵥz)=E*vecMulVec z z*Eᵀ := by
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose]

theorem embedded_cross {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (z : Vec m) (r : Vec d) :
    vecMulVec (E *ᵥz) r=E*vecMulVec z r ∧ vecMulVec r (E *ᵥz)=(vecMulVec z r)ᵀ*Eᵀ := by
  constructor
  · rw [Matrix.mul_vecMulVec]
  · rw [Matrix.transpose_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose]

theorem actual_information_difference {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ)
    (M : Mat d) (z : ℕ → Vec m) (r drow : ℕ → Vec d) (t : ℕ) :
    let φ:=fun j=>E *ᵥz j+r j+drow j
    let Xi:=∑j∈Finset.range t,(vecMulVec (z j) (z j)-(1:Mat m))
    let C:=∑j∈Finset.range t,vecMulVec (z j) (r j)
    information M φ t-initialReferenceEnvelope M (E*Eᵀ) r t=
      E*Xi*Eᵀ+E*C+Cᵀ*Eᵀ+
        ∑j∈Finset.range t,(vecMulVec (E *ᵥz j+r j) (drow j)+vecMulVec (drow j) (φ j)) := by
  dsimp only
  simp_rw [information,initialReferenceEnvelope,outer_perturbed_expansion,
    Finset.sum_add_distrib,embedded_outer]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range, ←Nat.cast_smul_eq_nsmul ℝ,
    ←Matrix.mul_sum,←Matrix.sum_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,
    Matrix.transpose_sum]
  have h1:(∑j∈Finset.range t,vecMulVec (E *ᵥz j) (r j))=
      E*(∑j∈Finset.range t,vecMulVec (z j) (r j)):=by
    simp_rw [(embedded_cross E _ _).1,Matrix.mul_sum]
  have h2:(∑j∈Finset.range t,vecMulVec (r j) (E *ᵥz j))=
      (∑j∈Finset.range t,(vecMulVec (z j) (r j))ᵀ)*Eᵀ:=by
    simp_rw [(embedded_cross E _ _).2,Matrix.sum_mul]
  rw [h1,h2]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  abel

theorem euclidean_finite_sum_square {a d : ℕ} (x : Fin a → Vec d) :
    ‖WithLp.toLp 2 (∑i,x i)‖^2≤(a:ℝ)*(∑i,‖WithLp.toLp 2 (x i)‖^2) := by
  rw [←Paper002.coordinate_square_euclidean]
  simp only [Paper002.coordinateSquare,Finset.sum_apply]
  calc _≤∑k,(a:ℝ)*(∑i,(x i k)^2):=by
         apply Finset.sum_le_sum
         intro k _
         have h:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin a=>(1:ℝ)) (fun i=>x i k)
         simpa using h
       _=(a:ℝ)*(∑i,‖WithLp.toLp 2 (x i)‖^2):=by
         rw [←Finset.mul_sum,Finset.sum_comm]
         congr 1
         apply Finset.sum_congr rfl
         intro i _
         exact Paper002.coordinate_square_euclidean (x i)

theorem actual_rls_expanded_comparison {Ω : Type*} {m d : ℕ}
    (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1) (F : Mat m) (c : Vec m)
    (M : Ω → Mat d) (hM : ∀ω,(M ω).PosDef)
    (w : ℕ → Ω → ℝ) (r drow : ℕ → Ω → Vec d) (estimate0 truth : Ω → Vec d)
    (t : ℕ) (ω : Ω) :
    let z:=fun j=>linearNoiseRun F c w j ω
    let o:=fun j=>E *ᵥz j+r j ω
    let φ:=fun j=>o j+drow j ω
    let e:=estimates (M ω) φ (fun j=>φ j ⬝ᵥtruth ω+w j ω) (estimate0 ω) t-truth ω
    let A:=initialReferenceEnvelope (M ω) (E*Eᵀ) (fun j=>r j ω) t
    let R:=Eᵀ*A⁻¹
    let Xi:=∑j∈Finset.range t,(vecMulVec (z j) (z j)-(1:Mat m))
    let C:=∑j∈Finset.range t,vecMulVec (z j) (r j ω)
    AuxiliaryScore.projectedAuxiliaryScore E F c M w r t ω=
      Eᵀ *ᵥe-R *ᵥ(M ω *ᵥ(estimate0 ω-truth ω))-
      R *ᵥ(∑j∈Finset.range t,w j ω • drow j ω)+
      (R*E) *ᵥ(Xi *ᵥ(Eᵀ *ᵥe))+(R*E) *ᵥ(C *ᵥe)+
      R *ᵥ(Cᵀ *ᵥ(Eᵀ *ᵥe))+
      R *ᵥ((∑j∈Finset.range t,vecMulVec (o j) (drow j ω)) *ᵥe)+
      R *ᵥ((∑j∈Finset.range t,vecMulVec (drow j ω) (φ j)) *ᵥe) := by
  dsimp only
  have hh:=actual_rls_score_comparison E hE F c M hM w r drow estimate0 truth t ω
  dsimp only at hh
  simp only [idealRegressor] at hh
  rw [actual_information_difference E (M ω) (fun j=>linearNoiseRun F c w j ω)
    (fun j=>r j ω) (fun j=>drow j ω) t] at hh
  simp only [Finset.sum_add_distrib,Matrix.add_mulVec,Matrix.mulVec_add,←Matrix.mulVec_mulVec,
    idealRegressor] at hh ⊢
  rw [hh]
  abel

theorem eight_term_square {d : ℕ} (a b c f g h i j : Vec d) :
    ‖WithLp.toLp 2 (a-b-c+f+g+h+i+j)‖^2≤8*(‖WithLp.toLp 2 a‖^2+
      ‖WithLp.toLp 2 b‖^2+‖WithLp.toLp 2 c‖^2+‖WithLp.toLp 2 f‖^2+
      ‖WithLp.toLp 2 g‖^2+‖WithLp.toLp 2 h‖^2+‖WithLp.toLp 2 i‖^2+‖WithLp.toLp 2 j‖^2) := by
  have hh:=euclidean_finite_sum_square (a:=8) ![a,-b,-c,f,g,h,i,j]
  simpa only [Fin.sum_univ_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.val_zero,Fin.val_succ,Finset.univ_eq_empty,Finset.sum_empty,
    WithLp.toLp_neg,norm_neg,Nat.cast_ofNat,sub_eq_add_neg,add_zero,add_assoc] using hh

theorem finite_first_perturbation_before {a d : ℕ}
    (R : ℕ → Matrix (Fin a) (Fin d) ℝ) (u drow e : ℕ → Vec d)
    (L C K δ : ℝ) (hL : 1≤L) (hC : 0≤C) (hK : 0≤K) (hδ : 0≤δ)
    (hA : ∀t : ℕ,(∑j∈Finset.range t,‖WithLp.toLp 2 (u j)‖^2)≤C*(L+t))
    (N : ℕ) (he : ∀t<N,‖WithLp.toLp 2 (e t)‖≤δ)
    (hR : ∀t : ℕ,‖euclideanOperator (R t)‖≤K/(L+t)) :
    (∑t∈Finset.range N,‖WithLp.toLp 2 (R t *ᵥ((∑j∈Finset.range t,vecMulVec (u j) (drow j)) *ᵥe t))‖^2)≤
      6*C*K^2*δ^2*(∑j∈Finset.range N,‖WithLp.toLp 2 (drow j)‖^2) := by
  classical
  let e':ℕ→EuclideanSpace ℝ (Fin d):=fun t=>if t<N then WithLp.toLp 2 (e t) else 0
  have he':∀t,‖e' t‖≤δ:=by
    intro t
    by_cases ht:t<N
    · simpa only [e',if_pos ht] using he t ht
    · simp only [e',if_neg ht,norm_zero];exact hδ
  have hh:=finite_first_perturbation_energy (fun t=>euclideanOperator (R t))
    (fun j=>WithLp.toLp 2 (u j)) (fun j=>WithLp.toLp 2 (drow j)) e' L C K δ hL hC hK hδ hA he' hR N
  convert hh using 1
  apply Finset.sum_congr rfl
  intro t ht
  have htN:t<N:=Finset.mem_range.mp ht
  rw [show e' t=WithLp.toLp 2 (e t) by simp only [e',if_pos htN]]
  congr 1
  have ha:((∑j∈Finset.range t,vecMulVec (u j) (drow j)) *ᵥe t)=
      ∑j∈Finset.range t,(drow j ⬝ᵥe t) •u j:=by
    rw [Matrix.sum_mulVec]
    simp only [Matrix.vecMulVec_mulVec,op_smul_eq_smul]
  rw [ha,←euclidean_operator_apply]
  apply congrArg (fun x : EuclideanSpace ℝ (Fin d)=>‖euclideanOperator (R t) x‖)
  have hin (j : ℕ):inner ℝ (WithLp.toLp 2 (drow j)) (WithLp.toLp 2 (e t))=drow j ⬝ᵥe t:=by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct,WithLp.ofLp_toLp,star_trivial] using dotProduct_comm (e t) (drow j)
  simp_rw [hin]
  have hmap (s : Finset ℕ):WithLp.toLp 2 (∑j∈s,(drow j ⬝ᵥe t) •u j)=∑j∈s,(drow j ⬝ᵥe t) •WithLp.toLp 2 (u j):=by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => simp only [Finset.sum_insert hj,WithLp.toLp_add,WithLp.toLp_smul,ih]
  exact hmap _

theorem finite_second_perturbation_before {a d : ℕ}
    (R : ℕ → Matrix (Fin a) (Fin d) ℝ) (drow φ e : ℕ → Vec d)
    (L H D K Cd Cv : ℝ) (hL : 1≤L) (hH : L≤H) (hD : 0≤D)
    (hCd : 0≤Cd) (hCv : 0≤Cv) (N : ℕ)
    (hR : ∀t<N,∀x : Vec d,‖WithLp.toLp 2 (R t *ᵥx)‖^2≤K^2/(L+t)^2*‖WithLp.toLp 2 x‖^2)
    (hd : ∀t<N,(∑j∈Finset.range t,‖WithLp.toLp 2 (drow j)‖^2)≤Cd*(D+Real.log (1+(t:ℝ)/H)))
    (hV : ∀t<N,e t ⬝ᵥ(referenceGram (fun j : Fin t=>φ j.val) *ᵥe t)≤Cv*(D+Real.log (1+(t:ℝ)/H))) :
    (∑t∈Finset.range N,‖WithLp.toLp 2 (R t *ᵥ((∑j∈Finset.range t,vecMulVec (drow j) (φ j)) *ᵥe t))‖^2)≤
      12*(K^2*Cd*Cv)*(D+1)^2/L := by
  classical
  have hh:=second_perturbation_sum_bound L H D (K^2) Cd Cv hL hH hD (sq_nonneg K) hCd hCv
    (N : WithTop ℕ) drow φ e R
    (fun t ht x=>by
      have htN:t<N:=WithTop.coe_lt_coe.mp ht
      simpa only [←Paper002.coordinate_square_euclidean] using hR t htN x)
    (fun t ht=>by
      have htN:t<N:=WithTop.coe_lt_coe.mp ht
      have hd':=hd t htN
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>∑r,(drow j r)^2) t]
      simpa only [←Paper002.coordinate_square_euclidean,Paper002.coordinateSquare] using hd')
    (fun t ht=>hV t (WithTop.coe_lt_coe.mp ht))
  dsimp only at hh
  calc _=∑t∈Finset.range N,if (t:WithTop ℕ)<(N:WithTop ℕ) then
           ∑i,(R t *ᵥ(referenceCross (fun j : Fin t=>drow j.val) (fun j=>φ j.val) *ᵥe t)) i^2 else 0:=by
         apply Finset.sum_congr rfl
         intro t ht
         have hcast:(t:WithTop ℕ)<(N:WithTop ℕ):=by exact_mod_cast (Finset.mem_range.mp ht)
         rw [if_pos hcast]
         rw [←Paper002.coordinate_square_euclidean]
         congr 1
         rw [referenceCross,Fin.sum_univ_eq_sum_range (fun j : ℕ=>vecMulVec (drow j) (φ j)) t]
       _≤∑'t : ℕ,if (t:WithTop ℕ)<(N:WithTop ℕ) then
           ∑i,(R t *ᵥ(referenceCross (fun j : Fin t=>drow j.val) (fun j=>φ j.val) *ᵥe t)) i^2 else 0:=
         hh.1.sum_le_tsum (Finset.range N) (fun t _=>by split_ifs <;> positivity)
       _≤_:=hh.2

theorem operator_action_square {a d : ℕ} (R : Matrix (Fin a) (Fin d) ℝ)
    (K B : ℝ) (hK : 0≤K) (hB : 0<B) (hR : ‖euclideanOperator R‖≤K/B) (x : Vec d) :
    ‖WithLp.toLp 2 (R *ᵥx)‖^2≤K^2/B^2*‖WithLp.toLp 2 x‖^2 := by
  have hh:‖WithLp.toLp 2 (R *ᵥx)‖≤K/B*‖WithLp.toLp 2 x‖:=
    ((euclideanOperator R).le_opNorm _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  have hp:=pow_le_pow_left₀ (norm_nonneg _) hh 2
  simpa only [mul_pow,div_pow] using hp

theorem centered_covariance_action {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ)
    (hE : Eᵀ*E=1) (R : Matrix (Fin m) (Fin d) ℝ) (Xi : Mat m)
    (K B C : ℝ) (hB : 0<B)
    (hR : ∀x : Vec d,‖WithLp.toLp 2 (R *ᵥx)‖^2≤K^2/B^2*‖WithLp.toLp 2 x‖^2)
    (hXi : ∀x : Vec m,‖WithLp.toLp 2 (Xi *ᵥx)‖^2≤C^2*B^2*‖WithLp.toLp 2 x‖^2)
    (β : Vec m) :
    ‖WithLp.toLp 2 ((R*E) *ᵥ(Xi *ᵥβ))‖^2≤K^2*C^2*‖WithLp.toLp 2 β‖^2 := by
  have hh:=hR (E *ᵥ(Xi *ᵥβ))
  rw [AuxiliaryDrift.embedding_preserves_square E hE] at hh
  rw [←Matrix.mulVec_mulVec]
  calc _≤K^2/B^2*‖WithLp.toLp 2 (Xi *ᵥβ)‖^2:=hh
       _≤K^2/B^2*(C^2*B^2*‖WithLp.toLp 2 β‖^2):=mul_le_mul_of_nonneg_left (hXi β) (by positivity)
       _=_:=by field_simp [ne_of_gt hB]

end GramCov.ScoreComparison
