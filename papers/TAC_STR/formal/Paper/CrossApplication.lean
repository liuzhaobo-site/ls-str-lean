import Paper.RandomCrossSeries
import Paper.InverseEntries
import Paper.NoiseRecursion
set_option autoImplicit false
namespace GramCov.ScoreComparison
open Matrix RLS Real MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators MatrixOrder ProbabilityTheory

theorem reference_trace_action {I : Type*} [Fintype I] {a d : ℕ}
    (R : Matrix (Fin a) (Fin d) ℝ) (r : I → Vec d) :
    Matrix.trace (R*referenceGram r*Rᵀ)=∑j,‖WithLp.toLp 2 (R *ᵥr j)‖^2 := by
  simp only [referenceGram,Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose,Matrix.trace_vecMulVec]
  apply Finset.sum_congr rfl
  intro j _
  exact AuxiliaryDrift.euclidean_dot_square _

theorem rectangular_operator_entry {a d : ℕ} (R : Matrix (Fin a) (Fin d) ℝ)
    (K B : ℝ) (hK : 0≤K) (hB : 0<B)
    (hR : ∀x : Vec d,‖WithLp.toLp 2 (R *ᵥx)‖^2≤K^2/B^2*‖WithLp.toLp 2 x‖^2) :
    ∀i j,|R i j|≤K/B := by
  apply operator_bound_controls_entries R (K/B) (by positivity)
  intro x
  simpa only [←Paper002.coordinate_square_euclidean,div_pow] using hR x

theorem reference_trace_operator_bound {I : Type*} [Fintype I] {a d : ℕ}
    (R : Matrix (Fin a) (Fin d) ℝ) (r : I → Vec d)
    (K B Q : ℝ) (hQ : ∀j,‖WithLp.toLp 2 (r j)‖^2≤Q)
    (hR : ∀x : Vec d,‖WithLp.toLp 2 (R *ᵥx)‖^2≤K^2/B^2*‖WithLp.toLp 2 x‖^2) :
    Matrix.trace (R*referenceGram r*Rᵀ)≤K^2/B^2*((Fintype.card I:ℝ)*Q) := by
  rw [reference_trace_action]
  calc _≤∑j,K^2/B^2*Q:=Finset.sum_le_sum (fun j _=>(hR _).trans
         (mul_le_mul_of_nonneg_left (hQ j) (div_nonneg (sq_nonneg _) (sq_nonneg _))))
       _=_:=by simp [mul_assoc,mul_left_comm,mul_comm]

theorem cross_frobenius_integrable {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (hm : m≤mΩ) {a b d : ℕ}
    (R : Ω → Matrix (Fin a) (Fin d) ℝ) (C : Ω → Matrix (Fin b) (Fin d) ℝ)
    (hR : ∀i j,StronglyMeasurable[m] (fun ω=>R ω i j))
    (hRb : ∀i j,∃D,∀ω,‖R ω i j‖≤D) (hC : ∀i j,MemLp (fun ω=>C ω i j) 2 μ) :
    Integrable (fun ω=>∑i,∑j,(R ω*(C ω)ᵀ) i j^2) μ := by
  have hprod (i : Fin a) (r : Fin b) (j : Fin d):MemLp (fun ω=>R ω i j*C ω r j) 2 μ:=by
    obtain ⟨D,hD⟩:=hRb i j
    exact (hC r j).mul' (r:=2) (memLp_top_of_bound ((hR i j).mono hm).aestronglyMeasurable D
      (Eventually.of_forall hD))
  have hT (i : Fin a) (r : Fin b):MemLp (fun ω=>(R ω*(C ω)ᵀ) i r) 2 μ:=by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply] using
      memLp_finset_sum Finset.univ (fun j _=>hprod i r j)
  exact integrable_finset_sum Finset.univ (fun i _=>integrable_finset_sum Finset.univ
    (fun r _=>by simpa only [sq] using (hT i r).integrable_mul (hT i r)))

theorem actual_reference_cross_bounds {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (v : ℝ) (hv : 0<v)
    (hw : ∀j,StronglyMeasurable[ℱ (j+1)] (w j))
    (hmean : ∀j,μ[w j|ℱ j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|ℱ j]=ᵐ[μ]fun _=>v)
    {a b d : ℕ} (F : Mat b) (c : Vec b) (hc : ∀i,Summable (fun j=>|((F^j) *ᵥc) i|))
    (r : ℕ → Ω → Vec d) (hr : ∀j i,StronglyMeasurable[ℱ 0] (fun ω=>r j ω i))
    (Q K : ℝ) (hQ : 0≤Q) (hK : 0≤K) (hrQ : ∀j ω,‖WithLp.toLp 2 (r j ω)‖≤Q)
    (L : Ω → ℝ) (hL : ∀ω,1≤L ω)
    (R : ℕ → Ω → Matrix (Fin a) (Fin d) ℝ)
    (hRm : ∀t i j,StronglyMeasurable[ℱ 0] (fun ω=>R t ω i j))
    (hR : ∀t ω,∀x : Vec d,‖WithLp.toLp 2 (R t ω *ᵥx)‖^2≤
      K^2/(L ω+t)^2*‖WithLp.toLp 2 x‖^2) (t : ℕ) :
    let C:=fun ω=>referenceCross (fun j : Fin t=>linearNoiseRun F c w j.val ω) (fun j=>r j.val ω)
    let G:=fun ω=>referenceGram (fun j : Fin t=>r j.val ω)
    let κ:=v*∑i,(∑'j,|((F^j) *ᵥc) i|)^2
    Integrable (fun ω=>Matrix.trace (C ω*gramInverse (G ω)
      (reference_gram_positive (fun j : Fin t=>r j.val ω)).1*(C ω)ᵀ)) μ ∧
    (μ[(fun ω=>Matrix.trace (C ω*gramInverse (G ω)
      (reference_gram_positive (fun j : Fin t=>r j.val ω)).1*(C ω)ᵀ))|ℱ 0]≤ᵐ[μ]fun _=>κ*d) ∧
    Integrable (fun ω=>∑i,∑j,(R t ω*(C ω)ᵀ) i j^2) μ ∧
    (μ[(fun ω=>∑i,∑j,(R t ω*(C ω)ᵀ) i j^2)|ℱ 0]≤ᵐ[μ]
      fun ω=>κ*K^2*Q^2/(L ω+t)) := by
  let C:=fun ω=>referenceCross (fun j : Fin t=>linearNoiseRun F c w j.val ω) (fun j=>r j.val ω)
  let G:=fun ω=>referenceGram (fun j : Fin t=>r j.val ω)
  let κ:=v*∑i,(∑'j,|((F^j) *ᵥc) i|)^2
  have hκ:0≤κ:=by dsimp only [κ];positivity
  have hrb (j : ℕ) (i : Fin d):∀ω,‖r j ω i‖≤Q:=fun ω=>
    (AuxiliaryDrift.euclidean_coordinate_norm_le (r j ω) i).trans (hrQ j ω)
  have hwb:=innovation_memLp_of_positive_variance μ ℱ w v hv hw hvar
  have hz (j : Fin t) (i : Fin b):MemLp (fun ω=>linearNoiseRun F c w j.val ω i) 2 μ:=by
    have hh:=AuxiliaryCovariance.linear_noise_projection_memLp μ F c (Pi.single i 1) w hwb j.val
    simpa only [single_one_dotProduct] using hh
  have hC (i : Fin b) (j : Fin d):MemLp (fun ω=>C ω i j) 2 μ:=
    reference_cross_entry_memLp (ℱ 0) μ (ℱ.le 0) _ _ hz (fun j i=>hr j.val i)
      (fun j i=>⟨Q,hrb j.val i⟩) i j
  have hRb (i : Fin a) (j : Fin d):∀ω,‖R t ω i j‖≤K:=by
    intro ω
    have hh:=rectangular_operator_entry (R t ω) K (L ω+t) hK (lt_of_lt_of_le (by linarith [hL ω] : 0<L ω) (le_add_of_nonneg_right (Nat.cast_nonneg t))) (hR t ω) i j
    rw [Real.norm_eq_abs]
    exact hh.trans (div_le_self hK ((hL ω).trans (le_add_of_nonneg_right (Nat.cast_nonneg t))))
  have hb:=actual_noise_covariance_bounds μ ℱ w v hv hw hmean hvar F c hc t
    (fun j=>r j.val) (fun j i=>hr j.val i) (fun j i=>⟨Q,hrb j.val i⟩)
  have hgamma:=reference_dual_energy_integrable (ℱ 0) μ (ℱ.le 0) _ _ hz
    (fun j i=>hr j.val i) (fun j i=>⟨Q,hrb j.val i⟩)
    (reference_gram_inverse_stronglyMeasurable (ℱ 0) _ (fun j i=>hr j.val i))
  have hf:=cross_frobenius_integrable (ℱ 0) μ (ℱ.le 0) (R t) C (hRm t) (fun i j=>⟨K,hRb i j⟩) hC
  have he:=conditional_frobenius_covariance (ℱ 0) μ (ℱ.le 0) (R t) C G κ (hRm t)
    (fun i j=>⟨K,hRb i j⟩) hC hb.1
  refine ⟨hgamma,hb.2,hf,?_⟩
  filter_upwards [he] with ω hω
  apply hω.trans
  have ht:=reference_trace_operator_bound (R t ω) (fun j : Fin t=>r j.val ω) K (L ω+t) (Q^2)
    (fun j=>pow_le_pow_left₀ (norm_nonneg _) (hrQ j.val ω) 2) (hR t ω)
  have hh:=mul_le_mul_of_nonneg_left ht hκ
  have hx:0<L ω+(t:ℝ):=lt_of_lt_of_le (by linarith [hL ω] : 0<L ω) (le_add_of_nonneg_right (Nat.cast_nonneg t))
  have hquot:(t:ℝ)/(L ω+t)≤1:=(div_le_one hx).mpr (by linarith [hL ω])
  calc _≤κ*(K^2/(L ω+t)^2*((t:ℝ)*Q^2)):=by simpa using hh
       _=(κ*K^2*Q^2/(L ω+t))*((t:ℝ)/(L ω+t)) := by field_simp <;> ring
       _≤κ*K^2*Q^2/(L ω+t):=mul_le_of_le_one_right (by positivity) hquot

theorem rectangular_frobenius_operator_bound {a b d : ℕ}
    (R : Matrix (Fin a) (Fin d) ℝ) (C : Matrix (Fin b) (Fin d) ℝ) (K B : ℝ)
    (hR : ∀x : Vec d,‖WithLp.toLp 2 (R *ᵥx)‖^2≤K^2/B^2*‖WithLp.toLp 2 x‖^2) :
    (∑i,∑j,(R*Cᵀ) i j^2)≤K^2/B^2*(∑j,∑k,C j k^2) := by
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hh:=hR (fun k=>C j k)
  simpa only [←Paper002.coordinate_square_euclidean,Paper002.coordinateSquare,
    Matrix.mul_apply,Matrix.transpose_apply,Matrix.mulVec, dotProduct] using hh

theorem scaled_frobenius_conditional {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) {a b d : ℕ}
    (R : Ω → Matrix (Fin a) (Fin d) ℝ) (C : Ω → Matrix (Fin b) (Fin d) ℝ)
    (hRm : ∀i j,StronglyMeasurable[ℱ 0] (fun ω=>R ω i j))
    (hC : ∀i j,MemLp (fun ω=>C ω i j) 2 μ)
    (L : Ω → ℝ) (hLm : Measurable[ℱ 0] L) (hL : ∀ω,1≤L ω)
    (K κ : ℝ) (hK : 0≤K) (t : ℕ)
    (hR : ∀ω,∀x : Vec d,‖WithLp.toLp 2 (R ω *ᵥx)‖^2≤K^2/(L ω+t)^2*‖WithLp.toLp 2 x‖^2)
    (hce : μ[(fun ω=>∑i,∑j,(R ω*(C ω)ᵀ) i j^2)|ℱ 0]≤ᵐ[μ]fun ω=>κ/(L ω+t)) :
    Integrable (fun ω=>(L ω+t)*(∑i,∑j,(R ω*(C ω)ᵀ) i j^2)) μ ∧
    μ[(fun ω=>(L ω+t)*(∑i,∑j,(R ω*(C ω)ᵀ) i j^2))|ℱ 0]≤ᵐ[μ]fun _=>κ := by
  let f:=fun ω=>∑i,∑j,(R ω*(C ω)ᵀ) i j^2
  have hx (ω : Ω):0<L ω+t:=lt_of_lt_of_le (by linarith [hL ω]:0<L ω)
    (le_add_of_nonneg_right (Nat.cast_nonneg t))
  have hRb (i : Fin a) (j : Fin d):∀ω,‖R ω i j‖≤K:=by
    intro ω
    rw [Real.norm_eq_abs]
    exact (rectangular_operator_entry (R ω) K (L ω+t) hK (hx ω) (hR ω) i j).trans
      (div_le_self hK ((hL ω).trans (le_add_of_nonneg_right (Nat.cast_nonneg t))))
  have hf:=cross_frobenius_integrable (ℱ 0) μ (ℱ.le 0) R C hRm (fun i j=>⟨K,hRb i j⟩) hC
  have hdom:Integrable (fun ω=>K^2*(∑j,∑k,C ω j k^2)) μ:=by
    apply Integrable.const_mul
    exact integrable_finset_sum Finset.univ (fun j _=>integrable_finset_sum Finset.univ
      (fun k _=>by simpa only [sq] using (hC j k).integrable_mul (hC j k)))
  have ha:StronglyMeasurable[ℱ 0] (fun ω=>L ω+(t:ℝ)):=hLm.stronglyMeasurable.add_const _
  have hprod:Integrable (fun ω=>(L ω+t)*f ω) μ:=by
    apply hdom.mono' (((ha.mono (ℱ.le 0)).aestronglyMeasurable).mul hf.1)
    filter_upwards with ω
    have hfn:0≤f ω:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>sq_nonneg _))
    change ‖(L ω+t)*f ω‖≤K^2*(∑j,∑k,C ω j k^2)
    rw [Real.norm_of_nonneg (mul_nonneg (hx ω).le hfn)]
    have hb:=mul_le_mul_of_nonneg_left (rectangular_frobenius_operator_bound (R ω) (C ω) K (L ω+t) (hR ω)) (hx ω).le
    calc _≤(L ω+t)*(K^2/(L ω+t)^2*(∑j,∑k,C ω j k^2)):=hb
         _=K^2/(L ω+t)*(∑j,∑k,C ω j k^2):=by field_simp <;> ring
         _≤K^2*(∑j,∑k,C ω j k^2):=mul_le_mul_of_nonneg_right
           (div_le_self (sq_nonneg _) ((hL ω).trans (le_add_of_nonneg_right (Nat.cast_nonneg t))))
           (Finset.sum_nonneg (fun j _=>Finset.sum_nonneg (fun k _=>sq_nonneg _)))
  have hp:=conditional_random_finite_linear (ℱ 0) μ (ℱ.le 0)
    (fun _ : Unit=>f) (fun _ : Unit=>fun ω=>L ω+t) (fun _=>hf) (fun _=>ha)
    (by simpa only [Fintype.sum_unique] using hprod)
  simp only [Fintype.sum_unique] at hp
  refine ⟨hprod,?_⟩
  filter_upwards [hp,hce] with ω hp hc
  rw [hp]
  exact (mul_le_mul_of_nonneg_left hc (hx ω).le).trans_eq (by field_simp [ne_of_gt (hx ω)])

theorem actual_reference_cross_series {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (v : ℝ) (hv : 0<v)
    (hw : ∀j,StronglyMeasurable[ℱ (j+1)] (w j))
    (hmean : ∀j,μ[w j|ℱ j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|ℱ j]=ᵐ[μ]fun _=>v)
    {a b d : ℕ} (F : Mat b) (c : Vec b) (hc : ∀i,Summable (fun j=>|((F^j) *ᵥc) i|))
    (r : ℕ → Ω → Vec d) (hr : ∀j i,StronglyMeasurable[ℱ 0] (fun ω=>r j ω i))
    (Q K Cstop Z : ℝ) (hQ : 0≤Q) (hK : 0≤K) (hCstop : 0≤Cstop) (hZ : 0≤Z)
    (hrQ : ∀j ω,‖WithLp.toLp 2 (r j ω)‖≤Q)
    (L H D : Ω → ℝ) (hL : ∀ω,1≤L ω) (hH : ∀ω,L ω≤H ω)
    (hD : ∀ω,0≤D ω) (hDZ : ∀ω,D ω≤Z*L ω)
    (hLm : Measurable[ℱ 0] L) (hHm : Measurable[ℱ 0] H) (hDm : Measurable[ℱ 0] D)
    (R : ℕ → Ω → Matrix (Fin a) (Fin d) ℝ)
    (P : ℕ → Ω → Matrix (Fin a) (Fin b) ℝ)
    (hRm : ∀t i j,StronglyMeasurable[ℱ 0] (fun ω=>R t ω i j))
    (hR : ∀t ω,∀x : Vec d,‖WithLp.toLp 2 (R t ω *ᵥx)‖^2≤
      K^2/(L ω+t)^2*‖WithLp.toLp 2 x‖^2)
    (hP : ∀t ω,∀x : Vec b,‖WithLp.toLp 2 (P t ω *ᵥx)‖^2≤
      K^2/(L ω+t)^2*‖WithLp.toLp 2 x‖^2)
    (e : ℕ → Ω → Vec d) (β : ℕ → Ω → Vec b)
    (keep : ℕ → Ω → Prop) (hkeep : ∀t,MeasurableSet {ω|keep t ω})
    (henergy : ∀t ω,keep t ω→e t ω ⬝ᵥ(referenceGram (fun j : Fin t=>r j.val ω) *ᵥe t ω)≤
      Cstop*(D ω+Real.log (1+(t:ℝ)/H ω)))
    (hbeta : ∀t ω,keep t ω→‖WithLp.toLp 2 (β t ω)‖^2≤
      Cstop*(D ω+Real.log (1+(t:ℝ)/H ω))/(L ω+t))
    (hu : ∀t,AEStronglyMeasurable (fun ω=>
      ‖WithLp.toLp 2 (P t ω *ᵥ(referenceCross (fun j : Fin t=>linearNoiseRun F c w j.val ω)
        (fun j=>r j.val ω) *ᵥe t ω))‖^2+
      ‖WithLp.toLp 2 (R t ω *ᵥ((referenceCross (fun j : Fin t=>linearNoiseRun F c w j.val ω)
        (fun j=>r j.val ω))ᵀ *ᵥβ t ω))‖^2) μ) :
    let u:=fun t ω=>‖WithLp.toLp 2 (P t ω *ᵥ(referenceCross (fun j : Fin t=>linearNoiseRun F c w j.val ω)
        (fun j=>r j.val ω) *ᵥe t ω))‖^2+
      ‖WithLp.toLp 2 (R t ω *ᵥ((referenceCross (fun j : Fin t=>linearNoiseRun F c w j.val ω)
        (fun j=>r j.val ω))ᵀ *ᵥβ t ω))‖^2
    let f:=fun t=>{ω|keep t ω}.indicator (u t)
    let κ:=v*∑i,(∑'j,|((F^j) *ᵥc) i|)^2
    Integrable (fun ω=>∑'t,f t ω) μ ∧
    μ[(fun ω=>∑'t,f t ω)|ℱ 0]≤ᵐ[μ]fun ω=>
      2*Cstop*(κ*K^2*((d:ℝ)+Q^2))*(D ω+1)/L ω := by
  classical
  let C:=fun t ω=>referenceCross (fun j : Fin t=>linearNoiseRun F c w j.val ω) (fun j=>r j.val ω)
  let G:=fun t ω=>referenceGram (fun j : Fin t=>r j.val ω)
  let κ:=v*∑i,(∑'j,|((F^j) *ᵥc) i|)^2
  let γ:=fun t ω=>Matrix.trace (C t ω*gramInverse (G t ω)
    (reference_gram_positive (fun j : Fin t=>r j.val ω)).1*(C t ω)ᵀ)
  let f:=fun t ω=>∑i,∑j,(R t ω*(C t ω)ᵀ) i j^2
  let A:=fun t ω=>K^2*γ t ω+(L ω+t)*f t ω
  let u:=fun t ω=>‖WithLp.toLp 2 (P t ω *ᵥ(C t ω *ᵥe t ω))‖^2+
    ‖WithLp.toLp 2 (R t ω *ᵥ((C t ω)ᵀ *ᵥβ t ω))‖^2
  have hκ:0≤κ:=by dsimp only [κ];positivity
  have hb (t : ℕ):=actual_reference_cross_bounds μ ℱ w v hv hw hmean hvar F c hc r hr
    Q K hQ hK hrQ L hL R hRm hR t
  have hscaled (t : ℕ):Integrable (fun ω=>(L ω+t)*f t ω) μ ∧
      μ[(fun ω=>(L ω+t)*f t ω)|ℱ 0]≤ᵐ[μ]fun _=>κ*K^2*Q^2:=by
    have hrb (j : ℕ) (i : Fin d):∀ω,‖r j ω i‖≤Q:=fun ω=>
      (AuxiliaryDrift.euclidean_coordinate_norm_le (r j ω) i).trans (hrQ j ω)
    have hwb:=innovation_memLp_of_positive_variance μ ℱ w v hv hw hvar
    have hz (j : Fin t) (i : Fin b):MemLp (fun ω=>linearNoiseRun F c w j.val ω i) 2 μ:=by
      have hh:=AuxiliaryCovariance.linear_noise_projection_memLp μ F c (Pi.single i 1) w hwb j.val
      simpa only [single_one_dotProduct] using hh
    have hCm (i : Fin b) (j : Fin d):MemLp (fun ω=>C t ω i j) 2 μ:=
      reference_cross_entry_memLp (ℱ 0) μ (ℱ.le 0) _ _ hz (fun j i=>hr j.val i)
        (fun j i=>⟨Q,hrb j.val i⟩) i j
    exact scaled_frobenius_conditional μ ℱ (R t) (C t) (hRm t) hCm L hLm hL K (κ*K^2*Q^2) hK t (hR t) (hb t).2.2.2
  have hAi (t : ℕ):Integrable (A t) μ:=((hb t).1.const_mul (K^2)).add (hscaled t).1
  have hAn (t : ℕ):0≤ᵐ[μ]A t:=by
    filter_upwards with ω
    exact add_nonneg (mul_nonneg (sq_nonneg _) (gram_dual_energy_nonnegative (G t ω)
      (reference_gram_positive (fun j : Fin t=>r j.val ω)) (C t ω)))
      (mul_nonneg ((by linarith [hL ω] : 0≤L ω).trans (le_add_of_nonneg_right (Nat.cast_nonneg t))) (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>sq_nonneg _))))
  have hAce (t : ℕ):μ[A t|ℱ 0]≤ᵐ[μ]fun _=>κ*K^2*((d:ℝ)+Q^2):=by
    have hadd:=condExp_add ((hb t).1.const_mul (K^2)) (hscaled t).1 (ℱ 0)
    have hmul:=condExp_smul (μ:=μ) (m:=ℱ 0) (K^2) (γ t)
    filter_upwards [hadd,hmul,(hb t).2.1,(hscaled t).2] with ω ha hm hγ hf
    change μ[A t|ℱ 0] ω=μ[(fun ω=>K^2*γ t ω)|ℱ 0] ω+
      μ[(fun ω=>(L ω+t)*f t ω)|ℱ 0] ω at ha
    change μ[(fun ω=>K^2*γ t ω)|ℱ 0] ω=K^2*μ[γ t|ℱ 0] ω at hm
    rw [ha,hm]
    have hg:=mul_le_mul_of_nonneg_left hγ (sq_nonneg K)
    nlinarith
  have hh:=random_stopped_energy_series μ ℱ L H D Cstop (κ*K^2*((d:ℝ)+Q^2)) Z hCstop
    (by positivity) hZ hL hH hD hDZ hLm hHm hDm keep hkeep u A hu
    (fun t=>Eventually.of_forall (fun ω=>add_nonneg (sq_nonneg _) (sq_nonneg _))) hAi hAn hAce ?_
  · simpa only [C,G,κ,u,mul_assoc] using hh
  intro t
  filter_upwards with ω ht
  have hcG:=reference_cross_projection (fun j : Fin t=>linearNoiseRun F c w j.val ω) (fun j=>r j.val ω)
  have hhh:=cross_energy_comparison (G t ω) (reference_gram_positive _) (C t ω) hcG
    (P t ω) (R t ω) (e t ω) (β t ω) (K^2/(L ω+t)^2)
    (Cstop*(D ω+Real.log (1+(t:ℝ)/H ω)))
    (Cstop*(D ω+Real.log (1+(t:ℝ)/H ω))/(L ω+t)) (by positivity)
    (fun y=>by simpa only [←Paper002.coordinate_square_euclidean] using hP t ω y)
    (henergy t ω ht) (by simpa only [←Paper002.coordinate_square_euclidean] using hbeta t ω ht)
  have hx:0<L ω+t:=lt_of_lt_of_le (by linarith [hL ω]:0<L ω) (le_add_of_nonneg_right (Nat.cast_nonneg t))
  convert hhh using 1 <;> dsimp only [u,A,γ,f] <;>
    (try simp only [←Paper002.coordinate_square_euclidean,Paper002.coordinateSquare,←Matrix.mulVec_mulVec]) <;>
    field_simp [ne_of_gt hx] <;> ring

end GramCov.ScoreComparison
