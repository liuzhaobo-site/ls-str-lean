import Paper.ScoreLower
import Paper.AuxiliaryMoment
import Paper.DyadicEnergy
import Paper.MatrixCalculus
import LegacyPaper002.ClassicalLS
set_option autoImplicit false
namespace GramCov.AuxiliaryDrift
open Real Matrix RLS MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory BigOperators MatrixOrder

theorem euclidean_coordinate_square {d : ℕ} (x : Vec d) (i : Fin d) :
    (x i)^2≤‖WithLp.toLp 2 x‖^2 := by
  rw [←Paper002.coordinate_square_euclidean]
  exact Finset.single_le_sum (fun _ _=>sq_nonneg _) (Finset.mem_univ i)

theorem euclidean_dot_square {d : ℕ} (x : Vec d) : x ⬝ᵥx=‖WithLp.toLp 2 x‖^2 := by
  rw [←Paper002.coordinate_square_euclidean]
  simp only [dotProduct,Paper002.coordinateSquare,pow_two]

theorem embedding_preserves_square {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ)
    (hE : Eᵀ*E=1) (v : Vec m) :
    ‖WithLp.toLp 2 (E *ᵥv)‖^2=‖WithLp.toLp 2 v‖^2 := by
  rw [←euclidean_dot_square,←euclidean_dot_square]
  rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,Matrix.mulVec_mulVec,hE,Matrix.one_mulVec]

theorem inverse_projected_quadratic_lower {m d : ℕ} (A : Mat d) (hA : A.PosDef)
    (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1)
    (B : ℝ) (hB : 0<B)
    (hupper : ∀ x : Vec d,x ⬝ᵥ(A *ᵥx)≤B*‖WithLp.toLp 2 x‖^2) (v : Vec m) :
    ‖WithLp.toLp 2 v‖^2/B≤v ⬝ᵥ(Eᵀ *ᵥ(A⁻¹ *ᵥ(E *ᵥv))) := by
  have hBI : (B • (1:Mat d)).PosDef:=Matrix.PosDef.one.smul hB
  have hinv := Paper002.inverse_quadratic_antitone A (B • (1:Mat d)) hA hBI
    (fun x=>by simpa only [Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,
      smul_eq_mul,euclidean_dot_square] using hupper x) (E *ᵥv)
  letI : Invertible B:=invertibleOfNonzero hB.ne'
  rw [Matrix.inv_smul (A:=(1:Mat d)) B (by simp),inv_one,invOf_eq_inv,
    Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul] at hinv
  have he : (E *ᵥv) ⬝ᵥ(E *ᵥv)=‖WithLp.toLp 2 v‖^2:=by
    rw [euclidean_dot_square,embedding_preserves_square E hE v]
  rw [he] at hinv
  have hr : (E *ᵥv) ⬝ᵥ(A⁻¹ *ᵥ(E *ᵥv))=v ⬝ᵥ(Eᵀ *ᵥ(A⁻¹ *ᵥ(E *ᵥv))):=by
    rw [dotProduct_comm (E *ᵥv),Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose]
    exact dotProduct_comm _ _
  rw [hr] at hinv
  simpa only [div_eq_mul_inv,mul_comm] using hinv

theorem projected_inverse_unit_lower {m d : ℕ} (A : Mat d) (hA : A.PosDef)
    (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1)
    (B : ℝ) (hB : 0<B)
    (hupper : ∀ x : Vec d,x ⬝ᵥ(A *ᵥx)≤B*‖WithLp.toLp 2 x‖^2) (i : Fin m) :
    (1/B)^2≤‖WithLp.toLp 2 (Eᵀ *ᵥ(A⁻¹ *ᵥ(E *ᵥ(Pi.single i 1))))‖^2 := by
  have h:=inverse_projected_quadratic_lower A hA E hE B hB hupper (Pi.single i 1)
  have hsingle : ‖WithLp.toLp 2 (Pi.single i (1:ℝ):Vec m)‖^2=1:=by simp
  rw [hsingle,single_one_dotProduct] at h
  have h1 : (1/B)^2≤((Eᵀ *ᵥ(A⁻¹ *ᵥ(E *ᵥ(Pi.single i 1)))) i)^2:=
    pow_le_pow_left₀ (by positivity) h 2
  exact h1.trans (euclidean_coordinate_square _ i)



theorem known_offset_conditional_square {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m≤mΩ)
    (h X : Ω → ℝ) (hh : StronglyMeasurable[m] h)
    (hh2 : MemLp h 2 μ) (hX2 : MemLp X 2 μ)
    (hmean : μ[X|m]=ᵐ[μ] fun _=>0) :
    μ[(fun ω=>(h ω+X ω)^2)|m]=ᵐ[μ]
      fun ω=>h ω^2+μ[(fun ω=>X ω^2)|m] ω := by
  have hiH:=hh2.integrable_sq
  have hiX:=hX2.integrable_sq
  have hiHX:=hh2.integrable_mul hX2
  have hexpand : (fun ω=>(h ω+X ω)^2)=
      (fun ω=>h ω^2)+(fun ω=>2*(h ω*X ω))+(fun ω=>X ω^2):=by
    funext ω
    simp only [Pi.add_apply]
    ring
  have hsum:=condExp_add (hiH.add (hiHX.const_mul 2)) hiX m
  have hsum2:=condExp_add hiH (hiHX.const_mul 2) m
  have hc:=condExp_mul_of_stronglyMeasurable_left hh hiHX (hX2.integrable (by norm_num))
  have hz : μ[(fun ω=>h ω*X ω)|m]=ᵐ[μ] fun _=>0:=by
    filter_upwards [hc,hmean] with ω hc hm
    simpa only [Pi.mul_apply,hm,mul_zero] using hc
  have hconst : μ[(fun ω=>2*(h ω*X ω))|m]=ᵐ[μ] fun _=>0:=by
    have hc2 : μ[(fun ω=>2*(h ω*X ω))|m]=ᵐ[μ] fun ω=>2*μ[(fun ω=>h ω*X ω)|m] ω:=by
      simpa only [Pi.smul_apply,smul_eq_mul] using (condExp_smul (μ:=μ) (2:ℝ) (fun ω=>h ω*X ω) m)
    exact hc2.trans (by
      filter_upwards [hz] with ω hω
      simp only [Pi.mul_apply,hω,mul_zero])
  have hhknown : μ[(fun ω=>h ω^2)|m]=(fun ω=>h ω^2):=
    condExp_of_stronglyMeasurable hm (hh.pow 2) hiH
  rw [hexpand]
  filter_upwards [hsum,hsum2,hconst] with ω hs hs2 hc
  simp only [Pi.add_apply,Pi.mul_apply] at hs hs2
  rw [hs,hs2,hhknown,hc,add_zero]

theorem predictable_sum_conditional_mean {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (a w : ℕ → Ω → ℝ) (ha : ∀ i, StronglyMeasurable[ℱ i] (a i))
    (ha2 : ∀ i, MemLp (a i) 2 μ) (hw : ∀ i, StronglyMeasurable[ℱ (i+1)] (w i))
    (hw2 : ∀ i, MemLp (w i) 2 μ)
    (hmean : ∀ i, μ[w i|ℱ i]=ᵐ[μ] fun _=>0)
    (v : ℝ) (hvar : ∀ i, μ[(fun ω=>w i ω*w i ω)|ℱ i]=ᵐ[μ] fun _=>v) (n : ℕ) :
    μ[(fun ω=>∑i∈Finset.range n,a i ω*w i ω)|ℱ 0]=ᵐ[μ] fun _=>0 := by
  have hi (i : ℕ) : Integrable (fun ω=>a i ω*w i ω) μ:=
    (AuxiliaryScore.predictable_noise_product_L2 (ℱ i) μ (ℱ.le i) (a i) (w i)
      (ha i).measurable ((hw i).mono (ℱ.le (i+1))).measurable (ha2 i) (hw2 i) v
      (by simpa only [pow_two] using hvar i)).integrable (by norm_num)
  have hz (i : ℕ) : μ[(fun ω=>a i ω*w i ω)|ℱ 0]=ᵐ[μ] fun _=>0:=by
    have hc:=condExp_mul_of_stronglyMeasurable_left (ha i) (hi i) ((hw2 i).integrable (by norm_num))
    have hz : μ[(fun ω=>a i ω*w i ω)|ℱ i]=ᵐ[μ] fun _=>0:=by
      filter_upwards [hc,hmean i] with ω hc hm
      simpa only [Pi.mul_apply,hm,mul_zero] using hc
    exact (condExp_condExp_of_le (ℱ.mono (Nat.zero_le i)) (ℱ.le i)).symm.trans
      ((condExp_congr_ae hz).trans (EventuallyEq.of_eq (condExp_const (ℱ.le 0) 0)))
  have hs:=condExp_finset_sum (μ:=μ) (s:=Finset.range n) (fun i _=>hi i) (ℱ 0)
  have hall:=ae_all_iff.mpr hz
  have he : (∑i∈Finset.range n,fun ω=>a i ω*w i ω)=(fun ω=>∑i∈Finset.range n,a i ω*w i ω):=by
    funext ω
    simp only [Finset.sum_apply]
  rw [he] at hs
  filter_upwards [hs,hall] with ω hs hall
  simpa only [Finset.sum_apply,hall,Finset.sum_const_zero] using hs



open AuxiliaryCovariance

theorem total_score_projection_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (F : Mat m) (c : Vec m)
    (w : ℕ → Ω → ℝ) (hw : ∀ i,StronglyMeasurable[ℱ (i+1)] (w i))
    (r : ℕ → Ω → Vec d) (hr : ∀ j i,Measurable[ℱ 0] (fun ω=>r j ω i))
    (a : Vec d) (N : ℕ) :
    StronglyMeasurable[ℱ N] (fun ω=>a ⬝ᵥauxiliaryScore E F c w r N ω) := by
  have he : (fun ω=>a ⬝ᵥauxiliaryScore E F c w r N ω)=
      fun ω=>∑j∈Finset.range N,(a ⬝ᵥidealRegressor E F c w r j ω)*w j ω:=by
    funext ω
    simpa only [auxiliaryScoreIncrement,auxiliaryScore,Nat.zero_add] using
      actual_score_projection E F c w r a 0 N ω
  rw [he]
  have hs := Finset.stronglyMeasurable_sum (Finset.range N) (fun j hj=>
    ((ideal_projection_predictable ℱ E F c w hw r hr a j).mono
      (ℱ.mono (Finset.mem_range.mp hj).le)).mul
      ((hw j).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))))
  convert hs using 1
  funext ω
  simp only [Finset.sum_apply,Pi.mul_apply]

theorem actual_total_score_projection_lower {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (F : Mat m) (c : Vec m)
    (w : ℕ → Ω → ℝ) (hw : ∀ i,StronglyMeasurable[ℱ (i+1)] (w i)) (hw2 : ∀ i,MemLp (w i) 2 μ)
    (hmean : ∀ i,μ[w i|ℱ i]=ᵐ[μ] fun _=>0)
    (v : ℝ) (hv : 0≤v) (hvar : ∀ i,μ[(fun ω=>w i ω*w i ω)|ℱ i]=ᵐ[μ] fun _=>v)
    (r : ℕ → Ω → Vec d) (hr : ∀ j i,Measurable[ℱ 0] (fun ω=>r j ω i))
    (hr2 : ∀ j i,MemLp (fun ω=>r j ω i) 2 μ)
    (b : ℕ) (κ : ℝ) (hgram : ∀ x : Vec m,κ*‖WithLp.toLp 2 x‖^2≤
      ∑a∈Finset.range b,(x ⬝ᵥ(F^a *ᵥc))^2) (a : Vec d) (N n : ℕ) :
    (fun _=>((n-b:ℕ):ℝ)*(v^2*κ*‖WithLp.toLp 2 (Eᵀ *ᵥa)‖^2))≤ᵐ[μ]
      μ[(fun ω=>(a ⬝ᵥauxiliaryScore E F c w r (N+n) ω)^2)|ℱ N] := by
  let H:Ω→ℝ:=fun ω=>a ⬝ᵥauxiliaryScore E F c w r N ω
  let X:Ω→ℝ:=fun ω=>a ⬝ᵥauxiliaryScoreIncrement E F c w r N n ω
  have hh2 : MemLp H 2 μ:=by
    simpa only [H,auxiliaryScore,auxiliaryScoreIncrement,Nat.zero_add] using
      actual_score_projection_memLp μ ℱ E F c w hw hw2 v hvar r hr hr2 a 0 N
  have hx2 : MemLp X 2 μ:=actual_score_projection_memLp μ ℱ E F c w hw hw2 v hvar r hr hr2 a N n
  have hxm : μ[X|ℱ N]=ᵐ[μ] fun _=>0:=by
    have hm:=predictable_sum_conditional_mean μ (shiftedFiltration ℱ N)
      (fun i ω=>a ⬝ᵥidealRegressor E F c w r (N+i) ω) (fun i=>w (N+i))
      (fun i=>ideal_projection_predictable ℱ E F c w hw r hr a (N+i))
      (fun i=>ideal_projection_memLp μ E F c w hw2 r hr2 a (N+i))
      (fun i=>by simpa only [shiftedFiltration,Nat.add_assoc] using hw (N+i))
      (fun i=>hw2 (N+i)) (fun i=>hmean (N+i)) v (fun i=>hvar (N+i)) n
    have he:X=(fun ω=>∑i∈Finset.range n,(a ⬝ᵥidealRegressor E F c w r (N+i) ω)*w (N+i) ω):=by
      funext ω
      exact actual_score_projection E F c w r a N n ω
    simpa only [he,shiftedFiltration,Nat.add_zero] using hm
  have hce:=known_offset_conditional_square μ (ℱ N) (ℱ.le N) H X
    (total_score_projection_measurable ℱ E F c w hw r hr a N) hh2 hx2 hxm
  have he : (fun ω=>(H ω+X ω)^2)=(fun ω=>(a ⬝ᵥauxiliaryScore E F c w r (N+n) ω)^2):=by
    funext ω
    congr 1
    have hh:=congrArg (fun y=>a ⬝ᵥy) (actual_score_increment E F c w r N n ω)
    simp only [dotProduct_sub] at hh
    dsimp only [H,X]
    linarith
  rw [he] at hce
  have hl:=actual_score_projection_lower μ ℱ E F c w hw hw2 hmean v hv hvar r hr hr2 b κ hgram a N n
  filter_upwards [hce,hl] with ω hce hl
  rw [hce]
  linarith [sq_nonneg (H ω)]



theorem actual_total_score_covariance_lower {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (F : Mat m) (c : Vec m)
    (w : ℕ → Ω → ℝ) (hw : ∀ i,StronglyMeasurable[ℱ (i+1)] (w i)) (hw2 : ∀ i,MemLp (w i) 2 μ)
    (hmean : ∀ i,μ[w i|ℱ i]=ᵐ[μ] fun _ => 0)
    (v : ℝ) (hv : 0≤v) (hvar : ∀ i,μ[(fun ω => w i ω*w i ω)|ℱ i]=ᵐ[μ] fun _ => v)
    (r : ℕ → Ω → Vec d) (hr : ∀ j i,Measurable[ℱ 0] (fun ω => r j ω i))
    (hr2 : ∀ j i,MemLp (fun ω => r j ω i) 2 μ)
    (b : ℕ) (κ : ℝ) (hκ : 0≤κ) (hgram : ∀ x : Vec m,κ*‖WithLp.toLp 2 x‖^2≤
      ∑ a ∈ Finset.range b,(x ⬝ᵥ((F^a) *ᵥc))^2) (N n : ℕ) :
    ∀ᵐ ω ∂μ,(((n-b:ℕ):ℝ)*(v^2*κ)) • (E*Eᵀ)≤
      conditionalMatrix (ℱ N) μ (fun ω => vecMulVec
        (auxiliaryScore E F c w r (N+n) ω) (auxiliaryScore E F c w r (N+n) ω)) ω := by
  let S := auxiliaryScore E F c w r (N+n)
  let C : ℝ := ((n-b:ℕ):ℝ)*(v^2*κ)
  let Q : Mat d := C • (E*Eᵀ)
  let A := conditionalMatrix (ℱ N) μ (fun ω => vecMulVec (S ω) (S ω))
  have hSi (i : Fin d) : MemLp (fun ω => S ω i) 2 μ := by
    simpa only [S,auxiliaryScoreIncrement,auxiliaryScore,Nat.zero_add] using
      actual_score_coordinate_memLp μ ℱ E F c w hw hw2 v hvar r hr hr2 0 (N+n) i
  have houteri (i j : Fin d) : Integrable (fun ω => vecMulVec (S ω) (S ω) i j) μ := (hSi i).integrable_mul (hSi j)
  have hquad (a : Vec d) : (fun _ => a ⬝ᵥ(Q *ᵥa))≤ᵐ[μ] fun ω => a ⬝ᵥ(A ω *ᵥa) := by
    have he := conditional_quadratic (ℱ N) μ (fun ω => vecMulVec (S ω) (S ω)) houteri a
    have hb := actual_total_score_projection_lower μ ℱ E F c w hw hw2 hmean v hv hvar r hr hr2 b κ hgram a N n
    have hfun : (fun ω => a ⬝ᵥ(vecMulVec (S ω) (S ω) *ᵥa))=(fun ω => (a ⬝ᵥS ω)^2) := by
      funext ω
      rw [GramCov.RLS.outer_action,dotProduct_smul,smul_eq_mul,dotProduct_comm (S ω) a]
      ring
    rw [hfun] at he
    filter_upwards [he,hb] with ω he hb
    rw [← he]
    simpa only [Q,C,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,embedding_gram_quadratic,mul_assoc] using hb
  have hrat : ∀ᵐ ω ∂μ,∀ q : Fin d → ℚ,
      (fun i => (q i:ℝ)) ⬝ᵥ(Q *ᵥ(fun i => (q i:ℝ)))≤
        (fun i => (q i:ℝ)) ⬝ᵥ(A ω *ᵥ(fun i => (q i:ℝ))) := ae_all_iff.mpr (fun q => hquad _)
  have hQ : Q.PosSemidef := by
    have hE : (E*Eᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose E
    exact hE.smul (by dsimp only [C];positivity)
  filter_upwards [hrat] with ω hrat
  apply Matrix.le_iff.mpr
  refine ⟨(conditional_outer_hermitian (ℱ N) μ S ω).sub hQ.isHermitian,?_⟩
  intro a
  have h := quadratic_mono_of_rational Q (A ω) hrat a
  simpa only [star_trivial,Matrix.sub_mulVec,dotProduct_sub] using sub_nonneg.mpr h




theorem projection_square_expansion {d : ℕ} (a x : Vec d) :
    (a ⬝ᵥx)^2=∑ij : Fin d×Fin d,(a ij.1*a ij.2)*(x ij.1*x ij.2) := by
  simp only [dotProduct,pow_two,Finset.sum_mul,Finset.mul_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem random_projection_conditional_square {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    {d : ℕ} (a X : Ω → Vec d)
    (ha : ∀ i, StronglyMeasurable[m] (fun ω=>a ω i))
    (hab : ∀ i, ∃ C, ∀ ω, ‖a ω i‖≤C) (hX2 : ∀ i, MemLp (fun ω=>X ω i) 2 μ) :
    μ[(fun ω=>(a ω ⬝ᵥX ω)^2)|m]=ᵐ[μ]
      fun ω=>a ω ⬝ᵥ(conditionalMatrix m μ (fun ω=>vecMulVec (X ω) (X ω)) ω *ᵥa ω) := by
  let f:Fin d×Fin d→Ω→ℝ:=fun ij ω=>X ω ij.1*X ω ij.2
  let c:Fin d×Fin d→Ω→ℝ:=fun ij ω=>a ω ij.1*a ω ij.2
  have hfi (ij:Fin d×Fin d):Integrable (f ij) μ:=(hX2 ij.1).integrable_mul (hX2 ij.2)
  have hc (ij:Fin d×Fin d):StronglyMeasurable[m] (c ij):=(ha ij.1).mul (ha ij.2)
  have hcb (ij:Fin d×Fin d):∃ C, ∀ ω, ‖c ij ω‖≤C:=by
    obtain ⟨C,hC⟩:=hab ij.1
    obtain ⟨D,hD⟩:=hab ij.2
    refine ⟨C*D,fun ω=>?_⟩
    exact (norm_mul _ _).le.trans (mul_le_mul (hC ω) (hD ω) (norm_nonneg _) ((norm_nonneg _).trans (hC ω)))
  have hi (ij:Fin d×Fin d):Integrable (fun ω=>c ij ω*f ij ω) μ:=by
    obtain ⟨C,hC⟩:=hcb ij
    exact (hfi ij).bdd_mul ((hc ij).mono hm).aestronglyMeasurable ⟨C,hC⟩
  have hs:=conditional_random_finite_linear m μ hm f c hfi hc (integrable_finset_sum Finset.univ (fun ij _=>hi ij))
  have he:(fun ω=>(a ω ⬝ᵥX ω)^2)=(fun ω=>∑ij,c ij ω*f ij ω):=by
    funext ω
    exact projection_square_expansion (a ω) (X ω)
  rw [he]
  filter_upwards [hs] with ω hs
  rw [hs]
  simp only [c,f,conditionalMatrix,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.mul_sum,Matrix.vecMulVec_apply]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring



theorem inverse_embedding_unit_bounded {m d : ℕ} (A : Mat d) (hA : A.PosDef)
    (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1)
    (hlower : ∀ x : Vec d,‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(A *ᵥx)) (i : Fin m) (j : Fin d) :
    ‖(A⁻¹ *ᵥ(E *ᵥ(Pi.single i 1))) j‖≤1 := by
  have hinv : ‖euclideanOperator A⁻¹‖≤1:=by
    have hh:=euclidean_inverse_norm_bound A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit) 1 (by norm_num)
      (fun x=>by
        have h:=hlower (WithLp.ofLp x)
        change 1*‖x‖^2≤ inner ℝ (WithLp.toLp 2 (WithLp.ofLp x))
          (WithLp.toLp 2 (A *ᵥWithLp.ofLp x))
        simpa only [one_mul,EuclideanSpace.inner_toLp_toLp,star_trivial,dotProduct_comm] using h)
    simpa only [one_div,inv_one] using hh
  have hnorm : ‖WithLp.toLp 2 (E *ᵥ(Pi.single i (1:ℝ)))‖=1:=by
    have hh:=embedding_preserves_square E hE (Pi.single i 1)
    simp only [PiLp.norm_toLp_single,norm_one,one_pow] at hh
    nlinarith [norm_nonneg (WithLp.toLp 2 (E *ᵥ(Pi.single i (1:ℝ))))]
  have hb:= (euclideanOperator A⁻¹).le_opNorm (WithLp.toLp 2 (E *ᵥ(Pi.single i (1:ℝ))))
  rw [euclidean_operator_apply,hnorm,mul_one] at hb
  have hN:=hb.trans hinv
  have hc:=euclidean_coordinate_square (A⁻¹ *ᵥ(E *ᵥ(Pi.single i 1))) j
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs ((A⁻¹ *ᵥ(E *ᵥ(Pi.single i (1:ℝ)))) j),abs_nonneg ((A⁻¹ *ᵥ(E *ᵥ(Pi.single i (1:ℝ)))) j),
    norm_nonneg (WithLp.toLp 2 (A⁻¹ *ᵥ(E *ᵥ(Pi.single i (1:ℝ)))))]

theorem initial_inverse_direction_measurable {Ω : Type*} (m0 : MeasurableSpace Ω)
    {d m : ℕ} (A : Ω → Mat d) (hA : ∀ i j, Measurable[m0] (fun ω=>A ω i j))
    (E : Matrix (Fin d) (Fin m) ℝ) (i : Fin m) :
    ∀ j, StronglyMeasurable[m0] (fun ω=>((A ω)⁻¹ *ᵥ(E *ᵥ(Pi.single i 1))) j) := by
  intro j
  letI : MeasurableSpace Ω:=m0
  have hi (k l : Fin d):Measurable (fun ω=>(A ω)⁻¹ k l):=
    measurable_matrix_inverse_entry A hA k l
  have hm : Measurable (fun ω=>((A ω)⁻¹ *ᵥ(E *ᵥ(Pi.single i 1))) j):=by
    exact Finset.measurable_sum Finset.univ (fun k _=>(hi j k).mul_const _)
  exact hm.stronglyMeasurable



theorem inverse_projected_coordinate {m d : ℕ} (A : Mat d) (hA : A.PosDef)
    (E : Matrix (Fin d) (Fin m) ℝ) (S : Vec d) (i : Fin m) :
    (Eᵀ *ᵥ(A⁻¹ *ᵥS)) i=(A⁻¹ *ᵥ(E *ᵥ(Pi.single i 1))) ⬝ᵥS := by
  calc
    _=(Pi.single i 1) ⬝ᵥ(Eᵀ *ᵥ(A⁻¹ *ᵥS)):=by simp
    _=(E *ᵥ(Pi.single i 1)) ⬝ᵥ(A⁻¹ *ᵥS):=by rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
    _=S ⬝ᵥ(A⁻¹ *ᵥ(E *ᵥ(Pi.single i 1))):=Paper002.symmetric_action A⁻¹ _ _ hA.inv
    _=_:=dotProduct_comm _ _

theorem actual_normalized_coordinate_lower {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1) (F : Mat m) (c : Vec m)
    (w : ℕ → Ω → ℝ) (hw : ∀ i,StronglyMeasurable[ℱ (i+1)] (w i)) (hw2 : ∀ i,MemLp (w i) 2 μ)
    (hmean : ∀ i,μ[w i|ℱ i]=ᵐ[μ] fun _=>0)
    (v : ℝ) (hv : 0≤v) (hvar : ∀ i,μ[(fun ω=>w i ω*w i ω)|ℱ i]=ᵐ[μ] fun _=>v)
    (r : ℕ → Ω → Vec d) (hr : ∀ j i,Measurable[ℱ 0] (fun ω=>r j ω i))
    (hr2 : ∀ j i,MemLp (fun ω=>r j ω i) 2 μ)
    (b : ℕ) (κ : ℝ) (hκ : 0≤κ) (hgram : ∀ x : Vec m,κ*‖WithLp.toLp 2 x‖^2≤
      ∑a∈Finset.range b,(x ⬝ᵥ(F^a *ᵥc))^2) (N n : ℕ)
    (A : Ω → Mat d) (hAm : ∀ i j, Measurable[ℱ 0] (fun ω=>A ω i j))
    (hA : ∀ ω, (A ω).PosDef) (hlower : ∀ ω, ∀ x : Vec d,‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(A ω *ᵥx))
    (B : ℝ) (hB : 0<B) (hupper : ∀ ω, ∀ x : Vec d,x ⬝ᵥ(A ω *ᵥx)≤B*‖WithLp.toLp 2 x‖^2) (i : Fin m) :
    (fun _=>((n-b:ℕ):ℝ)*(v^2*κ)*(1/B)^2)≤ᵐ[μ]
      μ[(fun ω=>((Eᵀ *ᵥ((A ω)⁻¹ *ᵥauxiliaryScore E F c w r (N+n) ω)) i)^2)|ℱ N] := by
  let a:Ω→Vec d:=fun ω=>(A ω)⁻¹ *ᵥ(E *ᵥ(Pi.single i 1))
  let X:=auxiliaryScore E F c w r (N+n)
  have ha : ∀ j, StronglyMeasurable[ℱ N] (fun ω=>a ω j):=fun j=>
    (initial_inverse_direction_measurable (ℱ 0) A hAm E i j).mono (ℱ.mono (Nat.zero_le N))
  have hab : ∀ j, ∃ C, ∀ ω, ‖a ω j‖≤C:=fun j=>⟨1,fun ω=>inverse_embedding_unit_bounded (A ω) (hA ω) E hE (hlower ω) i j⟩
  have hX2 : ∀ j, MemLp (fun ω=>X ω j) 2 μ:=by
    intro j
    simpa only [X,auxiliaryScoreIncrement,auxiliaryScore,Nat.zero_add] using
      actual_score_coordinate_memLp μ ℱ E F c w hw hw2 v hvar r hr hr2 0 (N+n) j
  have hce:=random_projection_conditional_square (ℱ N) μ (ℱ.le N) a X ha hab hX2
  have he:(fun ω=>(a ω ⬝ᵥX ω)^2)=
      fun ω=>((Eᵀ *ᵥ((A ω)⁻¹ *ᵥauxiliaryScore E F c w r (N+n) ω)) i)^2:=by
    funext ω
    rw [inverse_projected_coordinate (A ω) (hA ω)]
  rw [he] at hce
  have hcov:=actual_total_score_covariance_lower μ ℱ E F c w hw hw2 hmean v hv hvar r hr hr2 b κ hκ hgram N n
  filter_upwards [hce,hcov] with ω hce hcov
  rw [hce]
  have hq:(((n-b:ℕ):ℝ)*(v^2*κ))*‖WithLp.toLp 2 (Eᵀ *ᵥa ω)‖^2≤
      a ω ⬝ᵥ(conditionalMatrix (ℱ N) μ (fun ω=>vecMulVec (X ω) (X ω)) ω *ᵥa ω):=by
    have hh:=(Matrix.le_iff.mp hcov).2 (a ω)
    simpa only [star_trivial,Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,
      dotProduct_smul,smul_eq_mul,embedding_gram_quadratic,sub_nonneg] using hh
  exact (mul_le_mul_of_nonneg_left
    (projected_inverse_unit_lower (A ω) (hA ω) E hE B hB (hupper ω) i)
    (by positivity)).trans hq



theorem bounded_projection_square_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (a X : Ω → Vec d)
    (ha : ∀ i,StronglyMeasurable (fun ω=>a ω i))
    (hab : ∀ i,∃ C, ∀ ω, ‖a ω i‖≤C) (hX2 : ∀ i,MemLp (fun ω=>X ω i) 2 μ) :
    Integrable (fun ω=>(a ω ⬝ᵥX ω)^2) μ := by
  have he:(fun ω=>(a ω ⬝ᵥX ω)^2)=
      ∑ij : Fin d×Fin d,fun ω=>(a ω ij.1*a ω ij.2)*(X ω ij.1*X ω ij.2):=by
    funext ω
    simpa only [Finset.sum_apply] using projection_square_expansion (a ω) (X ω)
  rw [he]
  apply integrable_finset_sum'
  intro ij hij
  obtain ⟨C,hC⟩:=hab ij.1
  obtain ⟨D,hD⟩:=hab ij.2
  apply ((hX2 ij.1).integrable_mul (hX2 ij.2)).bdd_mul
    ((ha ij.1).mul (ha ij.2)).aestronglyMeasurable
  refine ⟨C*D,fun ω=>?_⟩
  simp only [Pi.mul_apply,norm_mul]
  exact mul_le_mul (hC ω) (hD ω) (norm_nonneg _) ((norm_nonneg _).trans (hC ω))

theorem normalized_score_square_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1)
    (A : Ω → Mat d) (hAm : ∀ i j, Measurable (fun ω=>A ω i j)) (hA : ∀ ω, (A ω).PosDef)
    (hlower : ∀ ω, ∀ x : Vec d,‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(A ω *ᵥx))
    (X : Ω → Vec d) (hX2 : ∀ i, MemLp (fun ω=>X ω i) 2 μ) :
    Integrable (fun ω=>‖WithLp.toLp 2 (Eᵀ *ᵥ((A ω)⁻¹ *ᵥX ω))‖^2) μ := by
  have he:(fun ω=>‖WithLp.toLp 2 (Eᵀ *ᵥ((A ω)⁻¹ *ᵥX ω))‖^2)=
      ∑i : Fin m,fun ω=>((Eᵀ *ᵥ((A ω)⁻¹ *ᵥX ω)) i)^2:=by
    funext ω
    rw [←Paper002.coordinate_square_euclidean]
    simp only [Paper002.coordinateSquare,Finset.sum_apply]
  rw [he]
  apply integrable_finset_sum'
  intro i hi
  have hex:(fun ω=>((Eᵀ *ᵥ((A ω)⁻¹ *ᵥX ω)) i)^2)=
      fun ω=>((A ω)⁻¹ *ᵥ(E *ᵥ(Pi.single i 1)) ⬝ᵥX ω)^2:=by
    funext ω
    rw [inverse_projected_coordinate (A ω) (hA ω)]
  rw [hex]
  exact bounded_projection_square_integrable μ _ X
    (initial_inverse_direction_measurable mΩ A hAm E i)
    (fun j=>⟨1,fun ω=>inverse_embedding_unit_bounded (A ω) (hA ω) E hE (hlower ω) i j⟩) hX2

theorem actual_normalized_square_lower {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1) (F : Mat m) (c : Vec m)
    (w : ℕ → Ω → ℝ) (hw : ∀ i,StronglyMeasurable[ℱ (i+1)] (w i)) (hw2 : ∀ i,MemLp (w i) 2 μ)
    (hmean : ∀ i,μ[w i|ℱ i]=ᵐ[μ] fun _=>0)
    (v : ℝ) (hv : 0≤v) (hvar : ∀ i,μ[(fun ω=>w i ω*w i ω)|ℱ i]=ᵐ[μ] fun _=>v)
    (r : ℕ → Ω → Vec d) (hr : ∀ j i,Measurable[ℱ 0] (fun ω=>r j ω i))
    (hr2 : ∀ j i,MemLp (fun ω=>r j ω i) 2 μ)
    (b : ℕ) (κ : ℝ) (hκ : 0≤κ) (hgram : ∀ x : Vec m,κ*‖WithLp.toLp 2 x‖^2≤
      ∑a∈Finset.range b,(x ⬝ᵥ(F^a *ᵥc))^2) (N n : ℕ)
    (A : Ω → Mat d) (hAm : ∀ i j, Measurable[ℱ 0] (fun ω=>A ω i j))
    (hA : ∀ ω, (A ω).PosDef) (hlower : ∀ ω, ∀ x : Vec d,‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(A ω *ᵥx))
    (B : ℝ) (hB : 0<B) (hupper : ∀ ω, ∀ x : Vec d,x ⬝ᵥ(A ω *ᵥx)≤B*‖WithLp.toLp 2 x‖^2) (i : Fin m) :
    (fun _=>((n-b:ℕ):ℝ)*(v^2*κ)*(1/B)^2)≤ᵐ[μ]
      μ[(fun ω=>‖WithLp.toLp 2 (Eᵀ *ᵥ((A ω)⁻¹ *ᵥauxiliaryScore E F c w r (N+n) ω))‖^2)|ℱ N] := by
  let X:=auxiliaryScore E F c w r (N+n)
  have hX2 : ∀ j, MemLp (fun ω=>X ω j) 2 μ:=by
    intro j
    simpa only [X,auxiliaryScoreIncrement,auxiliaryScore,Nat.zero_add] using
      actual_score_coordinate_memLp μ ℱ E F c w hw hw2 v hvar r hr hr2 0 (N+n) j
  have hnormi:=normalized_score_square_integrable μ E hE A
    (fun k l=>(hAm k l).mono (ℱ.le 0) le_rfl) hA hlower X hX2
  have hcoordi : Integrable
      (fun ω=>((Eᵀ *ᵥ((A ω)⁻¹ *ᵥX ω)) i)^2) μ:=by
    have he:(fun ω=>((Eᵀ *ᵥ((A ω)⁻¹ *ᵥX ω)) i)^2)=
        fun ω=>((A ω)⁻¹ *ᵥ(E *ᵥ(Pi.single i 1)) ⬝ᵥX ω)^2:=by
      funext ω
      rw [inverse_projected_coordinate (A ω) (hA ω)]
    rw [he]
    exact bounded_projection_square_integrable μ _ X
      (fun j=>(initial_inverse_direction_measurable (ℱ 0) A hAm E i j).mono (ℱ.le 0))
      (fun j=>⟨1,fun ω=>inverse_embedding_unit_bounded (A ω) (hA ω) E hE (hlower ω) i j⟩) hX2
  have hm:=condExp_mono hcoordi hnormi (Eventually.of_forall (fun ω=>euclidean_coordinate_square _ i)) (m:=ℱ N)
  exact (actual_normalized_coordinate_lower μ ℱ E hE F c w hw hw2 hmean v hv hvar r hr hr2 b κ hκ hgram N n A hAm hA hlower B hB hupper i).trans hm



theorem middle_block_scalar_lower (N b : ℕ) (hN : 0<N) (hb : 4*b≤N)
    (C K : ℝ) (hC : 0<C) (hK : 0≤K) :
    K/(8*C^2)≤∑t∈Finset.Ico ((3*N+1)/2) (2*N+1),
      ((t-N-b:ℕ):ℝ)*K*(1/(C*(N:ℝ)))^2 := by
  let I:=Finset.Ico ((3*N+1)/2) (2*N+1)
  have hN0 : 0<(N:ℝ):=Nat.cast_pos.mpr hN
  have hcardNat : N≤2*I.card:=by
    dsimp only [I]
    rw [Nat.card_Ico]
    omega
  have hcard : (N:ℝ)/2≤(I.card:ℝ):=by
    have h:(N:ℝ)≤2*(I.card:ℝ):=by exact_mod_cast hcardNat
    linarith
  have heach (t : ℕ) (ht:t∈I) : (N:ℝ)/4≤((t-N-b:ℕ):ℝ):=by
    have ht':(3*N+1)/2≤t ∧ t<2*N+1:=Finset.mem_Ico.mp ht
    have hnat:N≤4*(t-N-b):=by omega
    have h:(N:ℝ)≤4*((t-N-b:ℕ):ℝ):=by exact_mod_cast hnat
    linarith
  have hmul : K/(8*C^2)=((N:ℝ)/2)*((N:ℝ)/4*K*(1/(C*(N:ℝ)))^2):=by
    field_simp [hC.ne',hN0.ne']
    <;> ring
  rw [hmul]
  calc _≤(I.card:ℝ)*((N:ℝ)/4*K*(1/(C*(N:ℝ)))^2):=
         mul_le_mul_of_nonneg_right hcard (by positivity)
       _=∑t∈I,(N:ℝ)/4*K*(1/(C*(N:ℝ)))^2:=by simp
       _≤_:=Finset.sum_le_sum (fun t ht=>by
         exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (heach t ht) hK) (sq_nonneg _))



theorem reference_envelope_unit_lower {m d : ℕ} (M : Mat d)
    (E : Matrix (Fin d) (Fin m) ℝ) (r : ℕ → Vec d)
    (hM : ∀ x : Vec d,‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M *ᵥx)) (t : ℕ) (x : Vec d) :
    ‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(initialReferenceEnvelope M (E*Eᵀ) r t *ᵥx) := by
  rw [AuxiliaryScore.reference_envelope_quadratic]
  have h1:0≤(t:ℝ)*‖WithLp.toLp 2 (Eᵀ *ᵥx)‖^2:=by positivity
  have h2:0≤∑j∈Finset.range t,(x ⬝ᵥr j)^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  linarith [hM x]

theorem reference_envelope_block_upper {m d : ℕ} (M : Mat d)
    (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1) (r : ℕ → Vec d)
    (N t : ℕ) (ht : t≤2*N)
    (hM : ∀ x : Vec d,x ⬝ᵥ(M *ᵥx)≤(N:ℝ)*‖WithLp.toLp 2 x‖^2)
    (R : ℝ) (hR : 0≤R) (hr : ∀ j, ‖WithLp.toLp 2 (r j)‖≤R) (x : Vec d) :
    x ⬝ᵥ(initialReferenceEnvelope M (E*Eᵀ) r t *ᵥx)≤
      ((3+2*R^2)*(N:ℝ))*‖WithLp.toLp 2 x‖^2 := by
  rw [AuxiliaryScore.reference_envelope_quadratic]
  have he:=AuxiliaryScore.isometric_embedding_projection_contraction E hE x
  have hsum : (∑j∈Finset.range t,(x ⬝ᵥr j)^2)≤(t:ℝ)*(‖WithLp.toLp 2 x‖^2*R^2):=by
    calc _≤∑j∈Finset.range t,‖WithLp.toLp 2 x‖^2*R^2:=by
           apply Finset.sum_le_sum
           intro j hj
           have hc:=norm_inner_le_norm (𝕜:=ℝ) (WithLp.toLp 2 x) (WithLp.toLp 2 (r j))
           have hc':|x ⬝ᵥr j|≤‖WithLp.toLp 2 x‖*‖WithLp.toLp 2 (r j)‖:=by
             simpa only [EuclideanSpace.inner_toLp_toLp,star_trivial,dotProduct_comm,Real.norm_eq_abs] using hc
           have hs:=pow_le_pow_left₀ (abs_nonneg _) hc' 2
           have hr':=pow_le_pow_left₀ (norm_nonneg _) (hr j) 2
           rw [sq_abs,mul_pow] at hs
           exact hs.trans (mul_le_mul_of_nonneg_left hr' (sq_nonneg _))
         _=_:=by simp
  have ht':(t:ℝ)≤2*(N:ℝ):=by exact_mod_cast ht
  have h1:=mul_le_mul_of_nonneg_left he (Nat.cast_nonneg t : (0:ℝ)≤t)
  have h2:=mul_le_mul_of_nonneg_right ht' (sq_nonneg ‖WithLp.toLp 2 x‖)
  have h3:=mul_le_mul_of_nonneg_right ht' (mul_nonneg (sq_nonneg ‖WithLp.toLp 2 x‖) (sq_nonneg R))
  nlinarith [hM x]



theorem actual_auxiliary_block_drift {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1) (i : Fin m) (F : Mat m) (c : Vec m)
    (w : ℕ → Ω → ℝ) (hw : ∀ i,StronglyMeasurable[ℱ (i+1)] (w i)) (hw2 : ∀ i,MemLp (w i) 2 μ)
    (hmean : ∀ i,μ[w i|ℱ i]=ᵐ[μ] fun _=>0)
    (v : ℝ) (hv : 0≤v) (hvar : ∀ i,μ[(fun ω=>w i ω*w i ω)|ℱ i]=ᵐ[μ] fun _=>v)
    (r : ℕ → Ω → Vec d) (hr : ∀ j i,Measurable[ℱ 0] (fun ω=>r j ω i))
    (hr2 : ∀ j i,MemLp (fun ω=>r j ω i) 2 μ)
    (b : ℕ) (κ : ℝ) (hκ : 0≤κ) (hgram : ∀ x : Vec m,κ*‖WithLp.toLp 2 x‖^2≤
      ∑a∈Finset.range b,(x ⬝ᵥ(F^a *ᵥc))^2) (N : ℕ) (hN : 0<N) (hb : 4*b≤N)
    (M : Ω → Mat d) (hMm : ∀ i j, Measurable[ℱ 0] (fun ω=>M ω i j)) (hM : ∀ ω, (M ω).PosDef)
    (hMlower : ∀ ω, ∀ x : Vec d,‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M ω *ᵥx))
    (hMupper : ∀ ω, ∀ x : Vec d,x ⬝ᵥ(M ω *ᵥx)≤(N:ℝ)*‖WithLp.toLp 2 x‖^2)
    (R : ℝ) (hR : 0≤R) (hrbound : ∀ j ω, ‖WithLp.toLp 2 (r j ω)‖≤R) :
    (fun _=>v^2*κ/(8*(3+2*R^2)^2))≤ᵐ[μ]
      μ[(fun ω=>∑t∈Finset.Ico ((3*N+1)/2) (2*N+1),
        ‖WithLp.toLp 2 (AuxiliaryScore.projectedAuxiliaryScore E F c M w r t ω)‖^2)|ℱ N] := by
  let I:=Finset.Ico ((3*N+1)/2) (2*N+1)
  let A:ℕ→Ω→Mat d:=fun t ω=>initialReferenceEnvelope (M ω) (E*Eᵀ) (fun j=>r j ω) t
  let e:ℕ→Ω→ℝ:=fun t ω=>‖WithLp.toLp 2 (AuxiliaryScore.projectedAuxiliaryScore E F c M w r t ω)‖^2
  let C:ℝ:=3+2*R^2
  have hC:0<C:=by dsimp only [C];positivity
  have hN0:0<(N:ℝ):=Nat.cast_pos.mpr hN
  have hAm (t : ℕ) : ∀ k l, Measurable[ℱ 0] (fun ω=>A t ω k l):=by
    letI : MeasurableSpace Ω:=ℱ 0
    have hm:Measurable M:=measurable_pi_iff.mpr (fun k=>measurable_pi_iff.mpr (hMm k))
    have hr':∀ j, Measurable (r j):=fun j=>measurable_pi_iff.mpr (hr j)
    have ha:=AuxiliaryScore.reference_envelope_measurable (ℱ 0) M hm E r hr' t
    exact fun k l=>(measurable_pi_apply l).comp ((measurable_pi_apply k).comp ha)
  have hA (t : ℕ) (ω : Ω) : (A t ω).PosDef:=
    AuxiliaryScore.isometric_envelope_positive (M ω) (hM ω) E hE (fun j=>r j ω) t
  have hAlower (t : ℕ) (ω : Ω) (x : Vec d) : ‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(A t ω *ᵥx):=
    reference_envelope_unit_lower (M ω) E (fun j=>r j ω) (hMlower ω) t x
  have hX2 (t : ℕ) : ∀ j, MemLp (fun ω=>auxiliaryScore E F c w r t ω j) 2 μ:=by
    intro j
    simpa only [auxiliaryScoreIncrement,auxiliaryScore,Nat.zero_add] using
      actual_score_coordinate_memLp μ ℱ E F c w hw hw2 v hvar r hr hr2 0 t j
  have hei (t : ℕ) : Integrable (e t) μ:=
    normalized_score_square_integrable μ E hE (A t)
      (fun k l=>(hAm t k l).mono (ℱ.le 0) le_rfl) (hA t) (hAlower t) _ (hX2 t)
  have hlo (t : ℕ) : ∀ᵐω∂μ,t∈I →
      ((t-N-b:ℕ):ℝ)*(v^2*κ)*(1/(C*(N:ℝ)))^2≤μ[e t|ℱ N] ω:=by
    by_cases ht:t∈I
    · have ht' := Finset.mem_Ico.mp ht
      have hNt:N+(t-N)=t:=by omega
      have hAu (ω : Ω) (x : Vec d) : x ⬝ᵥ(A t ω *ᵥx)≤C*(N:ℝ)*‖WithLp.toLp 2 x‖^2:=
        reference_envelope_block_upper (M ω) E hE (fun j=>r j ω) N t (by omega)
          (hMupper ω) R hR (fun j=>hrbound j ω) x
      have hh:=actual_normalized_square_lower μ ℱ E hE F c w hw hw2 hmean v hv hvar r hr hr2
        b κ hκ hgram N (t-N) (A t) (hAm t) (hA t) (hAlower t) (C*(N:ℝ)) (mul_pos hC hN0) hAu i
      rw [hNt] at hh
      filter_upwards [hh] with ω hω
      exact fun _=>hω
    · exact Eventually.of_forall (fun _ h=>False.elim (ht h))
  have hall:=ae_all_iff.mpr hlo
  have hsum:=condExp_finset_sum (μ:=μ) (s:=I) (fun t _=>hei t) (ℱ N)
  have hfun:(∑t∈I,e t)=(fun ω=>∑t∈I,e t ω):=by funext ω;simp only [Finset.sum_apply]
  rw [hfun] at hsum
  filter_upwards [hall,hsum] with ω hall hsum
  change v^2*κ/(8*C^2)≤_
  rw [hsum]
  simp only [Finset.sum_apply]
  exact (middle_block_scalar_lower N b hN hb C (v^2*κ) hC (by positivity)).trans
    (Finset.sum_le_sum (fun t ht=>hall t ht))



theorem euclidean_coordinate_norm_le {d : ℕ} (x : Vec d) (i : Fin d) :
    ‖x i‖≤‖WithLp.toLp 2 x‖ := by
  have h:=euclidean_coordinate_square x i
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (x i),abs_nonneg (x i),norm_nonneg (WithLp.toLp 2 x)]

theorem source_auxiliary_block_drift (m d : ℕ) (hm : 0<m) (F : Mat m) (c : Vec m)
    (b : ℕ) (hreach : ∀ x : Vec m,(∀ a <b,x ⬝ᵥ(F^a *ᵥc)=0) → x=0)
    (v R : ℝ) (hv : 0<v) (hR : 0≤R) :
    ∃ cstar : ℝ,0<cstar ∧
      ∀(Ω : Type*) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (ℱ : Filtration ℕ mΩ) (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1)
      (w : ℕ → Ω → ℝ) (hw : ∀ i,StronglyMeasurable[ℱ (i+1)] (w i))
      (hmean : ∀ i,μ[w i|ℱ i]=ᵐ[μ] fun _=>0)
      (hvar : ∀ i,μ[(fun ω=>w i ω*w i ω)|ℱ i]=ᵐ[μ] fun _=>v)
      (r : ℕ → Ω → Vec d) (hr : ∀ j i,Measurable[ℱ 0] (fun ω=>r j ω i))
      (hrbound : ∀ j ω, ‖WithLp.toLp 2 (r j ω)‖≤R)
      (N : ℕ) (hN : 0<N) (hb : 4*b≤N)
      (M : Ω → Mat d) (hMm : ∀ i j, Measurable[ℱ 0] (fun ω=>M ω i j)) (hM : ∀ ω, (M ω).PosDef)
      (hMlower : ∀ ω, ∀ x : Vec d,‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M ω *ᵥx))
      (hMupper : ∀ ω, ∀ x : Vec d,x ⬝ᵥ(M ω *ᵥx)≤(N:ℝ)*‖WithLp.toLp 2 x‖^2),
      (fun _=>cstar)≤ᵐ[μ]
        μ[(fun ω=>∑t∈Finset.Ico ((3*N+1)/2) (2*N+1),
          ‖WithLp.toLp 2 (AuxiliaryScore.projectedAuxiliaryScore E F c M w r t ω)‖^2)|ℱ N] := by
  obtain ⟨κ,hκ,hgram⟩:=reachable_gram_uniform_lower hm F c b hreach
  refine ⟨v^2*κ/(8*(3+2*R^2)^2),by positivity,?_⟩
  intro Ω mΩ μ hμ ℱ E hE w hw hmean hvar r hr hrbound N hN hb M hMm hM hMlower hMupper
  have hw2:=innovation_memLp_of_positive_variance μ ℱ w v hv hw hvar
  have hr2 (j : ℕ) (i : Fin d) : MemLp (fun ω=>r j ω i) 2 μ:=by
    apply MemLp.of_bound (((hr j i).stronglyMeasurable).mono (ℱ.le 0)).aestronglyMeasurable R
    exact Eventually.of_forall (fun ω=>(euclidean_coordinate_norm_le (r j ω) i).trans (hrbound j ω))
  exact actual_auxiliary_block_drift μ ℱ E hE ⟨0,hm⟩ F c w hw hw2 hmean v hv.le hvar
    r hr hr2 b κ hκ.le hgram N hN hb M hMm hM hMlower hMupper R hR hrbound

end GramCov.AuxiliaryDrift
