import Paper.NoiseRecursion
import Paper.InnovationBlocks
import Paper.MatrixCalculus
import LegacyPaper002.ClassicalLS
import LegacyPaper002.ScalarCapture

set_option autoImplicit false
namespace GramCov.AuxiliaryCovariance
open Real Matrix RLS MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory BigOperators MatrixOrder Matrix.Norms.Operator

noncomputable def finiteReachabilityGram {m : ℕ} (F : Mat m) (c : Vec m) (b : ℕ) : Mat m :=
  ∑ a ∈ Finset.range b,vecMulVec ((F^a) *ᵥc) ((F^a) *ᵥc)

theorem finite_reachability_quadratic {m : ℕ} (F : Mat m) (c x : Vec m) (b : ℕ) :
    x ⬝ᵥ(finiteReachabilityGram F c b *ᵥx)=∑ a ∈ Finset.range b,(x ⬝ᵥ((F^a) *ᵥc))^2 := by
  simp only [finiteReachabilityGram,Matrix.sum_mulVec,dotProduct_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [GramCov.RLS.outer_action,dotProduct_smul,dotProduct_comm ((F^a) *ᵥc) x,smul_eq_mul]
  ring

theorem finite_reachability_gram_positive {m : ℕ} (F : Mat m) (c : Vec m) (b : ℕ)
    (hreach : ∀ x : Vec m,(∀ a<b,x ⬝ᵥ((F^a) *ᵥc)=0) → x=0) :
    (finiteReachabilityGram F c b).PosDef := by
  constructor
  · ext i j
    simp [finiteReachabilityGram,Matrix.conjTranspose,Matrix.vecMulVec,Matrix.sum_apply,mul_comm]
  · intro x hx
    simp only [star_trivial]
    rw [finite_reachability_quadratic]
    have hn : 0≤∑ a ∈ Finset.range b,(x ⬝ᵥ((F^a) *ᵥc))^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    by_contra h
    have hz : (∑ a ∈ Finset.range b,(x ⬝ᵥ((F^a) *ᵥc))^2)=0 := le_antisymm (le_of_not_gt h) hn
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun a (_ : a∈Finset.range b) => sq_nonneg (x ⬝ᵥ((F^a) *ᵥc)))).mp hz
    exact hx (hreach x (fun a ha => (sq_eq_zero_iff).mp (hall a (Finset.mem_range.mpr ha))))

theorem positive_gram_uniform_lower {m : ℕ} (hm : 0<m) (Q : Mat m) (hQ : Q.PosDef) :
    ∃ κ : ℝ,0<κ ∧ ∀ x : Vec m,κ*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(Q *ᵥx) := by
  classical
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image Finset.univ hQ.isHermitian.eigenvalues
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin m)).Nonempty)
  let κ := hQ.isHermitian.eigenvalues i
  have hκ : 0<κ := hQ.eigenvalues_pos i
  have hlower : κ • (1:Mat m)≤Q := by
    have hs : ∀ z∈spectrum ℝ Q,κ≤z := by
      intro z hz
      obtain ⟨j,hj⟩ := hQ.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hz
      rw [←hj]
      exact hmin j (Finset.mem_univ j)
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (algebraMap_le_iff_le_spectrum (R := ℝ) hQ.isHermitian).2 hs
  refine ⟨κ,hκ,?_⟩
  intro x
  have h := (Matrix.le_iff.mp hlower).2 x
  simp only [star_trivial,Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_smul,smul_eq_mul] at h
  have he : x ⬝ᵥx=‖WithLp.toLp 2 x‖^2 := by
    rw [← Paper002.coordinate_square_euclidean]
    simp only [dotProduct,Paper002.coordinateSquare,pow_two]
  rw [he] at h
  linarith

theorem reachable_gram_uniform_lower {m : ℕ} (hm : 0<m) (F : Mat m) (c : Vec m) (b : ℕ)
    (hreach : ∀ x : Vec m,(∀ a<b,x ⬝ᵥ((F^a) *ᵥc)=0) → x=0) :
    ∃ κ : ℝ,0<κ ∧ ∀ x : Vec m,κ*‖WithLp.toLp 2 x‖^2≤
      ∑ a ∈ Finset.range b,(x ⬝ᵥ((F^a) *ᵥc))^2 := by
  obtain ⟨κ,hκ,hbound⟩ := positive_gram_uniform_lower hm _ (finite_reachability_gram_positive F c b hreach)
  exact ⟨κ,hκ,fun x => by simpa only [finite_reachability_quadratic] using hbound x⟩

end GramCov.AuxiliaryCovariance
namespace GramCov.AuxiliaryCovariance
open Real Matrix RLS MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory BigOperators MatrixOrder Matrix.Norms.Operator

theorem affine_conditional_square {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (h X : Ω → ℝ) (hh : Measurable[m] h) (hh2 : MemLp h 2 μ) (hX2 : MemLp X 2 μ)
    (V : ℝ) (hV : 0≤V) (hmean : μ[X|m]=ᵐ[μ] fun _ => 0)
    (hvar : μ[(fun ω => X ω^2)|m]=ᵐ[μ] fun _ => V) :
    μ[(fun ω => (h ω+X ω)^2)|m]=ᵐ[μ] fun ω => h ω^2+V := by
  have h := Paper002.conditional_square_noise_update m μ hm h (fun _ => (1:ℝ)) X hh measurable_const
    hh2 hX2 (by convert hX2 using 1;ext ω;simp) (Real.sqrt V) hmean
    (by simpa only [Real.sq_sqrt hV] using hvar)
  simpa only [one_mul,one_pow,Real.sq_sqrt hV] using h

theorem affine_innovation_block_square {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    {b : ℕ} (a : Fin b → ℝ) (w : Fin b → Ω → ℝ)
    (hw2 : ∀ i,MemLp (w i) 2 μ)
    (hmean : ∀ i,μ[w i|m]=ᵐ[μ] fun _ => 0)
    (v : ℝ) (hv : 0≤v)
    (hcov : ∀ i j,μ[(fun ω => w i ω*w j ω)|m]=ᵐ[μ] fun _ => if i=j then v else 0)
    (h : Ω → ℝ) (hh : Measurable[m] h) (hh2 : MemLp h 2 μ) :
    μ[(fun ω => (h ω+∑ i,a i*w i ω)^2)|m]=ᵐ[μ]
      fun ω => h ω^2+v*∑ i,(a i)^2 := by
  let X : Ω → ℝ := fun ω => ∑ i,a i*w i ω
  have hX2 : MemLp X 2 μ := memLp_finset_sum Finset.univ (fun i _ => (hw2 i).const_mul (a i))
  have hXm : μ[X|m]=ᵐ[μ] fun _ => 0 := by
    have hce := conditional_finite_linear m μ w a (fun i => (hw2 i).integrable (by norm_num))
    have hall : ∀ᵐ ω ∂μ,∀ i,μ[w i|m] ω=0 := ae_all_iff.mpr hmean
    filter_upwards [hce,hall] with ω he hall
    simpa only [hall,mul_zero,Finset.sum_const_zero] using he
  have hXv := conditional_weighted_square m μ hm w (fun i _ => a i) v
    (fun _ => stronglyMeasurable_const) (fun i => ⟨‖a i‖,fun _ => le_rfl⟩)
    (fun i j => (hw2 i).integrable_mul (hw2 j)) hcov
  exact affine_conditional_square m μ hm h X hh hh2 hX2 _
    (mul_nonneg hv (Finset.sum_nonneg (fun i _ => sq_nonneg _))) hXm hXv

theorem affine_innovation_block_lower {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    {b : ℕ} (a : Fin b → ℝ) (w : Fin b → Ω → ℝ)
    (hw2 : ∀ i,MemLp (w i) 2 μ)
    (hmean : ∀ i,μ[w i|m]=ᵐ[μ] fun _ => 0)
    (v : ℝ) (hv : 0≤v)
    (hcov : ∀ i j,μ[(fun ω => w i ω*w j ω)|m]=ᵐ[μ] fun _ => if i=j then v else 0)
    (h : Ω → ℝ) (hh : Measurable[m] h) (hh2 : MemLp h 2 μ) :
    (fun _ => v*∑ i,(a i)^2)≤ᵐ[μ]
      μ[(fun ω => (h ω+∑ i,a i*w i ω)^2)|m] := by
  filter_upwards [affine_innovation_block_square m μ hm a w hw2 hmean v hv hcov h hh hh2] with ω he
  rw [he]
  linarith [sq_nonneg (h ω)]

theorem linear_noise_restarted {Ω : Type*} {m : ℕ} (F : Mat m) (c : Vec m)
    (w : ℕ → Ω → ℝ) (N n : ℕ) (ω : Ω) :
    linearNoiseRun F c w (N+n) ω=
      linearNoiseRunFrom F c (fun i => w (N+i)) (linearNoiseRun F c w N) n ω := by
  induction n with
  | zero => simp only [Nat.add_zero,linearNoiseRunFrom]
  | succ n ih =>
    rw [show N+(n+1)=(N+n)+1 by omega,linearNoiseRun,linearNoiseRunFrom,ih]

theorem linear_noise_after_history {Ω : Type*} {m : ℕ} (F : Mat m) (c : Vec m)
    (w : ℕ → Ω → ℝ) (N n : ℕ) (ω : Ω) :
    linearNoiseRun F c w (N+n) ω=(F^n) *ᵥlinearNoiseRun F c w N ω+
      linearNoiseRun F c (fun i => w (N+i)) n ω := by
  rw [linear_noise_restarted,nonzero_initial_noise_decomposition]

theorem linear_noise_projection {Ω : Type*} {m : ℕ} (F : Mat m) (c x : Vec m)
    (w : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    x ⬝ᵥlinearNoiseRun F c w n ω=∑ i ∈ Finset.range n,
      (x ⬝ᵥ((F^(n-(i+1))) *ᵥc))*w i ω := by
  rw [linear_noise_prefix,dotProduct_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [dotProduct_smul,smul_eq_mul,mul_comm]

end GramCov.AuxiliaryCovariance
namespace GramCov.AuxiliaryCovariance
open Real Matrix RLS MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory BigOperators MatrixOrder Matrix.Norms.Operator

theorem linear_noise_projection_memLp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) {m : ℕ} (F : Mat m) (c x : Vec m) (w : ℕ → Ω → ℝ)
    (hw2 : ∀ i,MemLp (w i) 2 μ) (n : ℕ) :
    MemLp (fun ω => x ⬝ᵥlinearNoiseRun F c w n ω) 2 μ := by
  have he : (fun ω => x ⬝ᵥlinearNoiseRun F c w n ω)=
      fun ω => ∑ i ∈ Finset.range n,(x ⬝ᵥ((F^(n-(i+1))) *ᵥc))*w i ω := by
    funext ω
    exact linear_noise_projection F c x w n ω
  rw [he]
  exact memLp_finset_sum (Finset.range n) (fun i _ => (hw2 i).const_mul _)

theorem linear_noise_projection_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) {m : ℕ} (F : Mat m) (c x : Vec m) (w : ℕ → Ω → ℝ)
    (hw : ∀ i,StronglyMeasurable[ℱ (i+1)] (w i)) (n : ℕ) :
    Measurable[ℱ n] (fun ω => x ⬝ᵥlinearNoiseRun F c w n ω) := by
  have he : (fun ω => x ⬝ᵥlinearNoiseRun F c w n ω)=
      fun ω => ∑ i ∈ Finset.range n,(x ⬝ᵥ((F^(n-(i+1))) *ᵥc))*w i ω := by
    funext ω
    exact linear_noise_projection F c x w n ω
  rw [he]
  exact Finset.measurable_sum _ (fun i hi => measurable_const.mul
    (((hw i).mono (ℱ.mono (by have := Finset.mem_range.mp hi;omega))).measurable))

theorem projection_through_matrix {m : ℕ} (A : Mat m) (x y : Vec m) :
    x ⬝ᵥ(A *ᵥy)=(Aᵀ *ᵥx) ⬝ᵥy := by
  rw [dotProduct_mulVec,Matrix.mulVec_transpose]

theorem impulse_square_reversal {m : ℕ} (F : Mat m) (c x : Vec m) (n : ℕ) :
    (∑ i : Fin n,(x ⬝ᵥ((F^(n-(i.val+1))) *ᵥc))^2)=
      ∑ a ∈ Finset.range n,(x ⬝ᵥ((F^a) *ᵥc))^2 := by
  rw [show (∑ i : Fin n,(x ⬝ᵥ((F^(n-(i.val+1))) *ᵥc))^2)=
    ∑ i ∈ Finset.range n,(x ⬝ᵥ((F^(n-(i+1))) *ᵥc))^2 from
      Fin.sum_univ_eq_sum_range (fun i => (x ⬝ᵥ((F^(n-(i+1))) *ᵥc))^2) n]
  have he (a : ℕ) : n-(a+1)=n-1-a := by omega
  calc
    _ = ∑ a ∈ Finset.range n,(x ⬝ᵥ((F^(n-1-a)) *ᵥc))^2 :=
      Finset.sum_congr rfl (fun a ha => by rw [he a])
    _ = _ := Finset.sum_range_reflect (fun a => (x ⬝ᵥ((F^a) *ᵥc))^2) n

theorem actual_noise_history_conditional_square {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    {m : ℕ} (F : Mat m) (c x : Vec m) (w : ℕ → Ω → ℝ)
    (hw : ∀ i,StronglyMeasurable[ℱ (i+1)] (w i)) (hw2 : ∀ i,MemLp (w i) 2 μ)
    (hmean : ∀ i,μ[w i|ℱ i]=ᵐ[μ] fun _ => 0)
    (v : ℝ) (hv : 0≤v) (hvar : ∀ i,μ[(fun ω => w i ω*w i ω)|ℱ i]=ᵐ[μ] fun _ => v)
    (N n : ℕ) (r : Ω → ℝ) (hr : Measurable[ℱ N] r) (hr2 : MemLp r 2 μ) :
    μ[(fun ω => (x ⬝ᵥlinearNoiseRun F c w (N+n) ω+r ω)^2)|ℱ N]=ᵐ[μ]
      fun ω => (x ⬝ᵥ((F^n) *ᵥlinearNoiseRun F c w N ω)+r ω)^2+
        v*∑ a ∈ Finset.range n,(x ⬝ᵥ((F^a) *ᵥc))^2 := by
  let h : Ω → ℝ := fun ω => x ⬝ᵥ((F^n) *ᵥlinearNoiseRun F c w N ω)+r ω
  have hh : Measurable[ℱ N] h := by
    dsimp only [h]
    simp_rw [projection_through_matrix]
    exact (linear_noise_projection_measurable ℱ F c ((F^n)ᵀ *ᵥx) w hw N).add hr
  have hh2 : MemLp h 2 μ := by
    dsimp only [h]
    simp_rw [projection_through_matrix]
    exact (linear_noise_projection_memLp μ F c ((F^n)ᵀ *ᵥx) w hw2 N).add hr2
  have hb := affine_innovation_block_square (ℱ N) μ (ℱ.le N)
    (fun i : Fin n => x ⬝ᵥ((F^(n-(i.val+1))) *ᵥc)) (fun i => w (N+i.val))
    (fun i => hw2 (N+i.val)) (fun i => innovation_block_conditional_mean μ ℱ w hmean N i)
    v hv (fun i j => innovation_block_conditional_covariance μ ℱ w v hw hw2 hmean hvar N i j)
    h hh hh2
  have he : (fun ω => (x ⬝ᵥlinearNoiseRun F c w (N+n) ω+r ω)^2)=
      fun ω => (h ω+∑ i : Fin n,(x ⬝ᵥ((F^(n-(i.val+1))) *ᵥc))*w (N+i.val) ω)^2 := by
    funext ω
    rw [linear_noise_after_history,dotProduct_add,linear_noise_projection]
    rw [← Fin.sum_univ_eq_sum_range]
    dsimp only [h]
    ring
  rw [he]
  simpa only [impulse_square_reversal] using hb

theorem actual_noise_history_conditional_lower {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    {m : ℕ} (F : Mat m) (c x : Vec m) (w : ℕ → Ω → ℝ)
    (hw : ∀ i,StronglyMeasurable[ℱ (i+1)] (w i)) (hw2 : ∀ i,MemLp (w i) 2 μ)
    (hmean : ∀ i,μ[w i|ℱ i]=ᵐ[μ] fun _ => 0)
    (v : ℝ) (hv : 0≤v) (hvar : ∀ i,μ[(fun ω => w i ω*w i ω)|ℱ i]=ᵐ[μ] fun _ => v)
    (N n : ℕ) (r : Ω → ℝ) (hr : Measurable[ℱ N] r) (hr2 : MemLp r 2 μ) :
    (fun _ => v*∑ a ∈ Finset.range n,(x ⬝ᵥ((F^a) *ᵥc))^2)≤ᵐ[μ]
      μ[(fun ω => (x ⬝ᵥlinearNoiseRun F c w (N+n) ω+r ω)^2)|ℱ N] := by
  filter_upwards [actual_noise_history_conditional_square μ ℱ F c x w hw hw2 hmean v hv hvar N n r hr hr2]
    with ω he
  rw [he]
  linarith [sq_nonneg (x ⬝ᵥ((F^n) *ᵥlinearNoiseRun F c w N ω)+r ω)]

end GramCov.AuxiliaryCovariance
namespace GramCov.AuxiliaryCovariance
open Real Matrix RLS MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory BigOperators MatrixOrder Matrix.Norms.Operator

theorem history_projection_after_reachability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    {m : ℕ} (F : Mat m) (c x : Vec m) (w : ℕ → Ω → ℝ)
    (hw : ∀ i,StronglyMeasurable[ℱ (i+1)] (w i)) (hw2 : ∀ i,MemLp (w i) 2 μ)
    (hmean : ∀ i,μ[w i|ℱ i]=ᵐ[μ] fun _ => 0)
    (v : ℝ) (hv : 0≤v) (hvar : ∀ i,μ[(fun ω => w i ω*w i ω)|ℱ i]=ᵐ[μ] fun _ => v)
    (b : ℕ) (κ : ℝ) (hgram : κ*‖WithLp.toLp 2 x‖^2≤
      ∑ a ∈ Finset.range b,(x ⬝ᵥ((F^a) *ᵥc))^2)
    (N n : ℕ) (hn : b≤n) (r : Ω → ℝ) (hr : Measurable[ℱ N] r) (hr2 : MemLp r 2 μ) :
    (fun _ => v*κ*‖WithLp.toLp 2 x‖^2)≤ᵐ[μ]
      μ[(fun ω => (x ⬝ᵥlinearNoiseRun F c w (N+n) ω+r ω)^2)|ℱ N] := by
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
    (fun a (_ : a∈Finset.range n) (_ : a∉Finset.range b) => sq_nonneg (x ⬝ᵥ((F^a) *ᵥc)))
  have hscaled := mul_le_mul_of_nonneg_left (hgram.trans hs) hv
  filter_upwards [actual_noise_history_conditional_lower μ ℱ F c x w hw hw2 hmean v hv hvar N n r hr hr2]
    with ω hω
  have hscaled' : v*κ*‖WithLp.toLp 2 x‖^2≤v*∑ a ∈ Finset.range n,(x ⬝ᵥ((F^a) *ᵥc))^2 := by
    nlinarith only [hscaled]
  exact hscaled'.trans hω

noncomputable def idealRegressor {Ω : Type*} {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ)
    (F : Mat m) (c : Vec m) (w : ℕ → Ω → ℝ) (r : ℕ → Ω → Vec d) (j : ℕ) (ω : Ω) : Vec d :=
  E *ᵥlinearNoiseRun F c w j ω+r j ω

theorem ideal_projection_identity {Ω : Type*} {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ)
    (F : Mat m) (c : Vec m) (w : ℕ → Ω → ℝ) (r : ℕ → Ω → Vec d)
    (a : Vec d) (j : ℕ) (ω : Ω) :
    a ⬝ᵥidealRegressor E F c w r j ω=(Eᵀ *ᵥa) ⬝ᵥlinearNoiseRun F c w j ω+a ⬝ᵥr j ω := by
  rw [idealRegressor,dotProduct_add,dotProduct_mulVec,Matrix.mulVec_transpose]

theorem reference_projection_memLp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (r : Ω → Vec d) (hr2 : ∀ i,MemLp (fun ω => r ω i) 2 μ) (a : Vec d) :
    MemLp (fun ω => a ⬝ᵥr ω) 2 μ := by
  exact memLp_finset_sum Finset.univ (fun i _ => (hr2 i).const_mul (a i))

theorem reference_projection_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {d : ℕ} (r : Ω → Vec d) (hr : ∀ i,Measurable (fun ω => r ω i)) (a : Vec d) :
    Measurable (fun ω => a ⬝ᵥr ω) := by
  exact Finset.measurable_sum Finset.univ (fun i _ => measurable_const.mul (hr i))

theorem ideal_projection_memLp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (F : Mat m) (c : Vec m)
    (w : ℕ → Ω → ℝ) (hw2 : ∀ i,MemLp (w i) 2 μ) (r : ℕ → Ω → Vec d)
    (hr2 : ∀ j i,MemLp (fun ω => r j ω i) 2 μ) (a : Vec d) (j : ℕ) :
    MemLp (fun ω => a ⬝ᵥidealRegressor E F c w r j ω) 2 μ := by
  have he : (fun ω => a ⬝ᵥidealRegressor E F c w r j ω)=
      fun ω => (Eᵀ *ᵥa) ⬝ᵥlinearNoiseRun F c w j ω+a ⬝ᵥr j ω := by
    funext ω
    exact ideal_projection_identity E F c w r a j ω
  rw [he]
  exact (linear_noise_projection_memLp μ F c (Eᵀ *ᵥa) w hw2 j).add (reference_projection_memLp μ (r j) (hr2 j) a)

theorem ideal_projection_predictable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (F : Mat m) (c : Vec m)
    (w : ℕ → Ω → ℝ) (hw : ∀ i,StronglyMeasurable[ℱ (i+1)] (w i)) (r : ℕ → Ω → Vec d)
    (hr : ∀ j i,Measurable[ℱ 0] (fun ω => r j ω i)) (a : Vec d) (j : ℕ) :
    StronglyMeasurable[ℱ j] (fun ω => a ⬝ᵥidealRegressor E F c w r j ω) := by
  have he : (fun ω => a ⬝ᵥidealRegressor E F c w r j ω)=
      fun ω => (Eᵀ *ᵥa) ⬝ᵥlinearNoiseRun F c w j ω+a ⬝ᵥr j ω := by
    funext ω
    exact ideal_projection_identity E F c w r a j ω
  rw [he]
  exact ((linear_noise_projection_measurable ℱ F c (Eᵀ *ᵥa) w hw j).add
    (@reference_projection_measurable Ω (ℱ j) d (r j) (fun i => (hr j i).mono (ℱ.mono (Nat.zero_le j)) le_rfl) a)).stronglyMeasurable

theorem ideal_conditional_projection_lower {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (F : Mat m) (c : Vec m)
    (w : ℕ → Ω → ℝ) (hw : ∀ i,StronglyMeasurable[ℱ (i+1)] (w i)) (hw2 : ∀ i,MemLp (w i) 2 μ)
    (hmean : ∀ i,μ[w i|ℱ i]=ᵐ[μ] fun _ => 0)
    (v : ℝ) (hv : 0≤v) (hvar : ∀ i,μ[(fun ω => w i ω*w i ω)|ℱ i]=ᵐ[μ] fun _ => v)
    (r : ℕ → Ω → Vec d) (hr : ∀ j i,Measurable[ℱ 0] (fun ω => r j ω i))
    (hr2 : ∀ j i,MemLp (fun ω => r j ω i) 2 μ)
    (b : ℕ) (κ : ℝ) (hgram : ∀ x : Vec m,κ*‖WithLp.toLp 2 x‖^2≤
      ∑ a ∈ Finset.range b,(x ⬝ᵥ((F^a) *ᵥc))^2)
    (a : Vec d) (N n : ℕ) (hn : b≤n) :
    (fun _ => v*κ*‖WithLp.toLp 2 (Eᵀ *ᵥa)‖^2)≤ᵐ[μ]
      μ[(fun ω => (a ⬝ᵥidealRegressor E F c w r (N+n) ω)^2)|ℱ N] := by
  have h := history_projection_after_reachability μ ℱ F c (Eᵀ *ᵥa) w hw hw2 hmean v hv hvar b κ
    (hgram (Eᵀ *ᵥa)) N n hn (fun ω => a ⬝ᵥr (N+n) ω)
    (@reference_projection_measurable Ω (ℱ N) d (r (N+n))
      (fun i => (hr (N+n) i).mono (ℱ.mono (Nat.zero_le N)) le_rfl) a)
    (reference_projection_memLp μ (r (N+n)) (hr2 (N+n)) a)
  simpa only [ideal_projection_identity] using h

end GramCov.AuxiliaryCovariance
namespace GramCov.AuxiliaryCovariance
open Real Matrix RLS MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory BigOperators MatrixOrder Matrix.Norms.Operator

theorem tail_constant_sum (b n : ℕ) (A : ℝ) :
    (∑ i ∈ Finset.range n,if b ≤ i then A else 0)=((n-b:ℕ):ℝ)*A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    by_cases hb : b≤n
    · rw [if_pos hb,show n+1-b=(n-b)+1 by omega,Nat.cast_add,Nat.cast_one]
      ring
    · rw [if_neg hb,show n+1-b=0 by omega,show n-b=0 by omega]
      simp

theorem ideal_conditional_projection_energy_lower {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (F : Mat m) (c : Vec m)
    (w : ℕ → Ω → ℝ) (hw : ∀ i,StronglyMeasurable[ℱ (i+1)] (w i)) (hw2 : ∀ i,MemLp (w i) 2 μ)
    (hmean : ∀ i,μ[w i|ℱ i]=ᵐ[μ] fun _ => 0)
    (v : ℝ) (hv : 0≤v) (hvar : ∀ i,μ[(fun ω => w i ω*w i ω)|ℱ i]=ᵐ[μ] fun _ => v)
    (r : ℕ → Ω → Vec d) (hr : ∀ j i,Measurable[ℱ 0] (fun ω => r j ω i))
    (hr2 : ∀ j i,MemLp (fun ω => r j ω i) 2 μ)
    (b : ℕ) (κ : ℝ) (hgram : ∀ x : Vec m,κ*‖WithLp.toLp 2 x‖^2≤
      ∑ a ∈ Finset.range b,(x ⬝ᵥ((F^a) *ᵥc))^2)
    (a : Vec d) (N n : ℕ) :
    (fun _ => ((n-b:ℕ):ℝ)*(v*κ*‖WithLp.toLp 2 (Eᵀ *ᵥa)‖^2))≤ᵐ[μ]
      μ[(fun ω => ∑ i ∈ Finset.range n,(a ⬝ᵥidealRegressor E F c w r (N+i) ω)^2)|ℱ N] := by
  let Y : ℕ → Ω → ℝ := fun i ω => (a ⬝ᵥidealRegressor E F c w r (N+i) ω)^2
  let A : ℝ := v*κ*‖WithLp.toLp 2 (Eᵀ *ᵥa)‖^2
  have hYi (i : ℕ) : Integrable (Y i) μ := (ideal_projection_memLp μ E F c w hw2 r hr2 a (N+i)).integrable_sq
  have hbounds (i : ℕ) : (fun _ => if b ≤ i then A else 0)≤ᵐ[μ] μ[Y i|ℱ N] := by
    by_cases hi : b ≤ i
    · simpa only [if_pos hi] using
        ideal_conditional_projection_lower μ ℱ E F c w hw hw2 hmean v hv hvar r hr hr2 b κ hgram a N i hi
    · simpa only [if_neg hi] using condExp_nonneg (μ := μ) (m := ℱ N)
        (ae_of_all μ (fun ω => sq_nonneg (a ⬝ᵥidealRegressor E F c w r (N+i) ω)))
  have he := condExp_finset_sum (s := Finset.range n) (fun i _ => hYi i) (ℱ N)
  have hfun : (∑ i ∈ Finset.range n,Y i)=(fun ω => ∑ i ∈ Finset.range n,Y i ω) := by
    funext ω
    simp only [Finset.sum_apply]
  rw [hfun] at he
  filter_upwards [he,ae_all_iff.mpr hbounds] with ω he hall
  simp only [Finset.sum_apply] at he
  rw [he]
  calc
    _ = ∑ i ∈ Finset.range n,if b ≤ i then A else 0 := (tail_constant_sum b n A).symm
    _ ≤ _ := Finset.sum_le_sum (fun i hi => hall i)

end GramCov.AuxiliaryCovariance
