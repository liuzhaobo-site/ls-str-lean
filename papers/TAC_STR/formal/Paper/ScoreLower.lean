import Paper.ScoreIsometry
import Paper.CovarianceLower
set_option autoImplicit false
namespace GramCov.AuxiliaryCovariance
open Real Matrix RLS MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory BigOperators MatrixOrder Matrix.Norms.Operator

noncomputable def auxiliaryScore {Ω : Type*} {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ)
    (F : Mat m) (c : Vec m) (w : ℕ → Ω → ℝ) (r : ℕ → Ω → Vec d) (t : ℕ) (ω : Ω) : Vec d :=
  ∑ j ∈ Finset.range t,w j ω • idealRegressor E F c w r j ω
noncomputable def auxiliaryScoreIncrement {Ω : Type*} {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ)
    (F : Mat m) (c : Vec m) (w : ℕ → Ω → ℝ) (r : ℕ → Ω → Vec d) (N n : ℕ) (ω : Ω) : Vec d :=
  ∑ i ∈ Finset.range n,w (N+i) ω • idealRegressor E F c w r (N+i) ω

theorem actual_score_increment {Ω : Type*} {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ)
    (F : Mat m) (c : Vec m) (w : ℕ → Ω → ℝ) (r : ℕ → Ω → Vec d) (N n : ℕ) (ω : Ω) :
    auxiliaryScore E F c w r (N+n) ω-auxiliaryScore E F c w r N ω=
      auxiliaryScoreIncrement E F c w r N n ω := by
  rw [auxiliaryScore,Finset.sum_range_add]
  dsimp only [auxiliaryScore,auxiliaryScoreIncrement]
  abel

theorem actual_score_projection {Ω : Type*} {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ)
    (F : Mat m) (c : Vec m) (w : ℕ → Ω → ℝ) (r : ℕ → Ω → Vec d)
    (a : Vec d) (N n : ℕ) (ω : Ω) :
    a ⬝ᵥauxiliaryScoreIncrement E F c w r N n ω=
      ∑ i ∈ Finset.range n,(a ⬝ᵥidealRegressor E F c w r (N+i) ω)*w (N+i) ω := by
  rw [auxiliaryScoreIncrement,dotProduct_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [dotProduct_smul,smul_eq_mul,mul_comm]

theorem actual_score_projection_lower {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
    (fun _ => ((n-b:ℕ):ℝ)*(v^2*κ*‖WithLp.toLp 2 (Eᵀ *ᵥa)‖^2))≤ᵐ[μ]
      μ[(fun ω => (a ⬝ᵥauxiliaryScoreIncrement E F c w r N n ω)^2)|ℱ N] := by
  have hi := GramCov.AuxiliaryScore.predictable_square_isometry μ (shiftedFiltration ℱ N)
    (fun i ω => a ⬝ᵥidealRegressor E F c w r (N+i) ω) (fun i => w (N+i))
    (fun i => ideal_projection_predictable ℱ E F c w hw r hr a (N+i))
    (fun i => ideal_projection_memLp μ E F c w hw2 r hr2 a (N+i))
    (fun i => by simpa only [shiftedFiltration,Nat.add_assoc] using hw (N+i))
    (fun i => hw2 (N+i)) (fun i => hmean (N+i)) v (fun i => hvar (N+i)) n
  simp only [shiftedFiltration,Nat.add_zero] at hi
  have hlower := ideal_conditional_projection_energy_lower μ ℱ E F c w hw hw2 hmean v hv hvar r hr hr2 b κ hgram a N n
  have he : (fun ω => (a ⬝ᵥauxiliaryScoreIncrement E F c w r N n ω)^2)=
      fun ω => (∑ i ∈ Finset.range n,(a ⬝ᵥidealRegressor E F c w r (N+i) ω)*w (N+i) ω)^2 := by
    funext ω
    rw [actual_score_projection]
  rw [he]
  filter_upwards [hi,hlower] with ω he hlower
  rw [he]
  have hs := mul_le_mul_of_nonneg_left hlower hv
  nlinarith only [hs]

end GramCov.AuxiliaryCovariance
namespace GramCov.AuxiliaryCovariance
open Real Matrix RLS MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory BigOperators MatrixOrder Matrix.Norms.Operator

theorem actual_score_projection_memLp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (F : Mat m) (c : Vec m)
    (w : ℕ → Ω → ℝ) (hw : ∀ i,StronglyMeasurable[ℱ (i+1)] (w i)) (hw2 : ∀ i,MemLp (w i) 2 μ)
    (v : ℝ) (hvar : ∀ i,μ[(fun ω => w i ω*w i ω)|ℱ i]=ᵐ[μ] fun _ => v)
    (r : ℕ → Ω → Vec d) (hr : ∀ j i,Measurable[ℱ 0] (fun ω => r j ω i))
    (hr2 : ∀ j i,MemLp (fun ω => r j ω i) 2 μ) (a : Vec d) (N n : ℕ) :
    MemLp (fun ω => a ⬝ᵥauxiliaryScoreIncrement E F c w r N n ω) 2 μ := by
  have he : (fun ω => a ⬝ᵥauxiliaryScoreIncrement E F c w r N n ω)=
      fun ω => ∑ i ∈ Finset.range n,(a ⬝ᵥidealRegressor E F c w r (N+i) ω)*w (N+i) ω := by
    funext ω
    exact actual_score_projection E F c w r a N n ω
  rw [he]
  apply memLp_finset_sum
  intro i hi
  exact GramCov.AuxiliaryScore.predictable_noise_product_L2 (ℱ (N+i)) μ (ℱ.le (N+i))
    (fun ω => a ⬝ᵥidealRegressor E F c w r (N+i) ω) (w (N+i))
    (ideal_projection_predictable ℱ E F c w hw r hr a (N+i)).measurable
    ((hw (N+i)).mono (ℱ.le (N+i+1))).measurable
    (ideal_projection_memLp μ E F c w hw2 r hr2 a (N+i)) (hw2 (N+i)) v
    (by simpa only [pow_two] using hvar (N+i))

theorem actual_score_coordinate_memLp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (F : Mat m) (c : Vec m)
    (w : ℕ → Ω → ℝ) (hw : ∀ i,StronglyMeasurable[ℱ (i+1)] (w i)) (hw2 : ∀ i,MemLp (w i) 2 μ)
    (v : ℝ) (hvar : ∀ i,μ[(fun ω => w i ω*w i ω)|ℱ i]=ᵐ[μ] fun _ => v)
    (r : ℕ → Ω → Vec d) (hr : ∀ j i,Measurable[ℱ 0] (fun ω => r j ω i))
    (hr2 : ∀ j i,MemLp (fun ω => r j ω i) 2 μ) (N n : ℕ) (i : Fin d) :
    MemLp (fun ω => auxiliaryScoreIncrement E F c w r N n ω i) 2 μ := by
  have h := actual_score_projection_memLp μ ℱ E F c w hw hw2 v hvar r hr hr2 (Pi.single i 1) N n
  simpa [dotProduct,Pi.single_apply] using h

theorem embedding_gram_quadratic {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ) (a : Vec d) :
    a ⬝ᵥ((E*Eᵀ) *ᵥa)=‖WithLp.toLp 2 (Eᵀ *ᵥa)‖^2 := by
  rw [← Matrix.mulVec_mulVec,dotProduct_mulVec,Matrix.mulVec_transpose]
  rw [← Paper002.coordinate_square_euclidean]
  simp only [dotProduct,Paper002.coordinateSquare,pow_two]

theorem conditional_outer_hermitian {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ} (X : Ω → Vec d) (ω : Ω) :
    (conditionalMatrix m μ (fun ω => vecMulVec (X ω) (X ω)) ω).IsHermitian := by
  ext i j
  change (μ[(fun η => X η j*X η i)|m]) ω=(μ[(fun η => X η i*X η j)|m]) ω
  have he : (fun η => X η j*X η i)=(fun η => X η i*X η j) := by funext η;ring
  rw [he]

theorem actual_score_covariance_lower {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
        (auxiliaryScoreIncrement E F c w r N n ω) (auxiliaryScoreIncrement E F c w r N n ω)) ω := by
  let S := auxiliaryScoreIncrement E F c w r N n
  let C : ℝ := ((n-b:ℕ):ℝ)*(v^2*κ)
  let Q : Mat d := C • (E*Eᵀ)
  let A := conditionalMatrix (ℱ N) μ (fun ω => vecMulVec (S ω) (S ω))
  have hSi (i : Fin d) : MemLp (fun ω => S ω i) 2 μ := actual_score_coordinate_memLp μ ℱ E F c w hw hw2 v hvar r hr hr2 N n i
  have houteri (i j : Fin d) : Integrable (fun ω => vecMulVec (S ω) (S ω) i j) μ := (hSi i).integrable_mul (hSi j)
  have hquad (a : Vec d) : (fun _ => a ⬝ᵥ(Q *ᵥa))≤ᵐ[μ] fun ω => a ⬝ᵥ(A ω *ᵥa) := by
    have he := conditional_quadratic (ℱ N) μ (fun ω => vecMulVec (S ω) (S ω)) houteri a
    have hb := actual_score_projection_lower μ ℱ E F c w hw hw2 hmean v hv hvar r hr hr2 b κ hgram a N n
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

end GramCov.AuxiliaryCovariance
namespace GramCov.AuxiliaryCovariance
open Real Matrix RLS MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory BigOperators MatrixOrder Matrix.Norms.Operator

theorem bounded_initial_reference_memLp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) {d : ℕ}
    (r : ℕ → Ω → Vec d) (hr : ∀ j i,Measurable[ℱ 0] (fun ω => r j ω i))
    (hb : ∀ j i,∃ D : ℝ,∀ ω,‖r j ω i‖≤D) (j : ℕ) (i : Fin d) :
    MemLp (fun ω => r j ω i) 2 μ := by
  obtain ⟨D,hD⟩ := hb j i
  exact (memLp_top_of_bound ((hr j i).mono (ℱ.le 0) le_rfl).aestronglyMeasurable D
    (ae_of_all μ hD)).mono_exponent (by simp)

theorem source_auxiliary_covariance_constants (m d : ℕ) (hm : 0<m)
    (F : Mat m) (c : Vec m) (E : Matrix (Fin d) (Fin m) ℝ) (b : ℕ)
    (hreach : ∀ x : Vec m,(∀ a<b,x ⬝ᵥ((F^a) *ᵥc)=0) → x=0)
    (v : ℝ) (hv : 0<v) :
    ∃ c₀ : ℝ,0<c₀ ∧ ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (ℱ : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
      (hw : ∀ i,StronglyMeasurable[ℱ (i+1)] (w i)) (hw2 : ∀ i,MemLp (w i) 2 μ)
      (hmean : ∀ i,μ[w i|ℱ i]=ᵐ[μ] fun _ => 0)
      (hvar : ∀ i,μ[(fun ω => w i ω*w i ω)|ℱ i]=ᵐ[μ] fun _ => v)
      (r : ℕ → Ω → Vec d) (hr : ∀ j i,Measurable[ℱ 0] (fun ω => r j ω i))
      (hrbound : ∀ j i,∃ D : ℝ,∀ ω,‖r j ω i‖≤D) (N t : ℕ),N+b≤t →
      ∀ᵐ ω ∂μ,(c₀*((t:ℝ)-(N:ℝ)-(b:ℝ))) • (E*Eᵀ)≤
        conditionalMatrix (ℱ N) μ (fun ω => vecMulVec
          (auxiliaryScore E F c w r t ω-auxiliaryScore E F c w r N ω)
          (auxiliaryScore E F c w r t ω-auxiliaryScore E F c w r N ω)) ω := by
  obtain ⟨κ,hκ,hgram⟩ := reachable_gram_uniform_lower hm F c b hreach
  refine ⟨v^2*κ,mul_pos (sq_pos_of_pos hv) hκ,?_⟩
  intro Ω mΩ μ inst ℱ w hw hw2 hmean hvar r hr hrbound N t hNt
  have hN : N≤t := by omega
  have h := actual_score_covariance_lower μ ℱ E F c w hw hw2 hmean v hv.le hvar r hr
    (bounded_initial_reference_memLp μ ℱ r hr hrbound) b κ hκ.le hgram N (t-N)
  have hinc (ω : Ω) : auxiliaryScoreIncrement E F c w r N (t-N) ω=
      auxiliaryScore E F c w r t ω-auxiliaryScore E F c w r N ω := by
    rw [← actual_score_increment,Nat.add_sub_of_le hN]
  have he : (fun ω => vecMulVec (auxiliaryScoreIncrement E F c w r N (t-N) ω)
      (auxiliaryScoreIncrement E F c w r N (t-N) ω))=
      (fun ω => vecMulVec (auxiliaryScore E F c w r t ω-auxiliaryScore E F c w r N ω)
        (auxiliaryScore E F c w r t ω-auxiliaryScore E F c w r N ω)) := by
    funext ω
    rw [hinc]
  rw [he] at h
  have hcast : ((t-N-b:ℕ):ℝ)=(t:ℝ)-(N:ℝ)-(b:ℝ) := by
    rw [Nat.cast_sub (by omega : b≤t-N),Nat.cast_sub hN]
  simpa only [hcast,mul_comm] using h

end GramCov.AuxiliaryCovariance
