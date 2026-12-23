import Paper.AuxiliaryRestart

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.AuxiliaryScore

theorem euclidean_operator_continuous (d : ℕ) :
    Continuous (fun M : GramCov.RLS.Mat d => euclideanOperator M) := by
  let f : GramCov.RLS.Mat d →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    { toFun := euclideanOperator
      map_add' := euclidean_operator_add
      map_smul' := euclidean_operator_smul }
  exact f.continuous_of_finiteDimensional

theorem initial_prior_clock_measurable {Ω : Type*} (mΩ : MeasurableSpace Ω) {d : ℕ}
    (M : Ω → GramCov.RLS.Mat d) (hM : Measurable M) :
    Measurable (fun ω => 1+‖euclideanOperator (M ω)‖) :=
  measurable_const.add ((euclidean_operator_continuous d).measurable.comp hM).norm

theorem initial_prior_clock_quadratic {d : ℕ} (M : GramCov.RLS.Mat d)
    (x : GramCov.RLS.Vec d) :
    x ⬝ᵥ (M *ᵥ x)≤(1+‖euclideanOperator M‖)*‖WithLp.toLp 2 x‖^2 := by
  simpa only [euclidean_inner_action] using euclidean_inner_operator_bound M
    (1+‖euclideanOperator M‖) (by linarith) (WithLp.toLp 2 x)

theorem source_initial_dyadic_base_lower (b : ℕ) (H : ℝ) (hH : 1≤H) :
    4*b≤Nat.ceil (((4*b+1 : ℕ) : ℝ)*H) ∧
      H≤(Nat.ceil (((4*b+1 : ℕ) : ℝ)*H) : ℝ) := by
  have hc : (1 : ℝ)≤(4*b+1 : ℕ) := by exact_mod_cast (by omega : 1≤4*b+1)
  have hh : H≤((4*b+1 : ℕ) : ℝ)*H := by nlinarith
  have hceil := Nat.le_ceil (((4*b+1 : ℕ) : ℝ)*H)
  refine ⟨?_,hh.trans hceil⟩
  have hb : ((4*b : ℕ) : ℝ)≤((4*b+1 : ℕ) : ℝ)*H := by
    have hcast : ((4*b : ℕ) : ℝ)≤(4*b+1 : ℕ) := by exact_mod_cast (by omega : 4*b≤4*b+1)
    nlinarith
  exact_mod_cast hb.trans hceil

theorem source_auxiliary_log_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (m d : ℕ) (hm : 0<m) (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (b : ℕ) (hreach : ∀ x : GramCov.RLS.Vec m,(∀ a<b,x ⬝ᵥ ((F^a) *ᵥ c)=0) → x=0)
    (hs : ∀ r,Summable (fun j => |((F^j) *ᵥ c) r|))
    (p v K R η : ℝ) (hp : 2<p) (hp4 : p≤4) (hv : 0<v) (hK : 0≤K)
    (hR : 0≤R) (hη : 0<η) :
    ∃ c0 R0 : ℝ,0<c0 ∧ 0≤R0 ∧
      ∀ (fil : Filtration ℕ mΩ) (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1)
      (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[fil (j+1)] (w j))
      (hmean : ∀ j,μ[w j|fil j]=ᵐ[μ] fun _ => 0)
      (hvar : ∀ j,μ[(fun ω => w j ω*w j ω)|fil j]=ᵐ[μ] fun _ => v)
      (hhigh : ∀ j,positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (|w j ω|^p))≤ᵐ[μ]
        fun _ => ENNReal.ofReal K)
      (r : ℕ → Ω → GramCov.RLS.Vec d) (hr : ∀ j,Measurable[fil 0] (r j))
      (hrbound : ∀ j ω,‖WithLp.toLp 2 (r j ω)‖≤R)
      (M : Ω → GramCov.RLS.Mat d) (hMm : Measurable[fil 0] M) (hM : ∀ ω,(M ω).PosDef)
      (hLower : ∀ ω x,‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ (M ω *ᵥ x))
      (H : Ω → ℝ) (hH : Measurable[fil 0] H) (hHone : ∀ ω,1≤H ω)
      (hUpper : ∀ ω x,x ⬝ᵥ (M ω *ᵥ x)≤H ω*‖WithLp.toLp 2 x‖^2),
      μ[({ω | ∃ T : ℕ,(∑ t ∈ Finset.range T,
        ‖WithLp.toLp 2 (projectedAuxiliaryScore E F c M w r t ω)‖^2)<
          c0*Real.log (1+(T : ℝ)/H ω)-R0}).indicator (fun _ => (1 : ℝ))|fil 0]≤ᵐ[μ]
        fun _ => η := by
  classical
  let C : ℝ := (4*b+1 : ℕ)
  have hC : 0<C := by dsimp [C]; positivity
  obtain ⟨c0,R0,hc0,hR0,happly⟩ := auxiliary_random_base_probability μ m d hm F c b hreach hs
    p v K R η (C+1) hp hp4 hv hK hR hη (by positivity)
  refine ⟨c0,R0,hc0,hR0,?_⟩
  intro fil E hE w hw hmean hvar hhigh r hr hrbound M hMm hM hLower H hH hHone hUpper
  let N : Ω → ℕ := fun ω => Nat.ceil (C*H ω)
  have hn (ω : Ω) := GramCov.BlockLower.dyadic_base_ceiling C (H ω) hC (hHone ω)
  have hlo (ω : Ω) := source_initial_dyadic_base_lower b (H ω) (hHone ω)
  apply happly fil E hE w hw hmean hvar hhigh r hr hrbound N
    (GramCov.BlockLower.dyadic_base_ceiling_measurable (fil 0) H hH C)
    (fun ω => (hn ω).1) (fun ω => (hlo ω).1) M hMm hM hLower
    (fun ω x => (hUpper ω x).trans (mul_le_mul_of_nonneg_right (hlo ω).2 (sq_nonneg _)))
    H hH (fun ω => lt_of_lt_of_le zero_lt_one (hHone ω)) (fun ω => (hn ω).2)

theorem original_auxiliary_log_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (m d : ℕ) (hm : 0<m) (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (b : ℕ) (hreach : ∀ x : GramCov.RLS.Vec m,(∀ a<b,x ⬝ᵥ ((F^a) *ᵥ c)=0) → x=0)
    (hs : ∀ r,Summable (fun j => |((F^j) *ᵥ c) r|))
    (p v K R η : ℝ) (hp : 2<p) (hp4 : p≤4) (hv : 0<v) (hK : 0≤K)
    (hR : 0≤R) (hη : 0<η) :
    ∃ c0 R0 : ℝ,0<c0 ∧ 0≤R0 ∧
      ∀ (fil : Filtration ℕ mΩ) (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1)
      (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[fil (j+1)] (w j))
      (hmean : ∀ j,μ[w j|fil j]=ᵐ[μ] fun _ => 0)
      (hvar : ∀ j,μ[(fun ω => w j ω*w j ω)|fil j]=ᵐ[μ] fun _ => v)
      (hhigh : ∀ j,positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (|w j ω|^p))≤ᵐ[μ]
        fun _ => ENNReal.ofReal K)
      (r : ℕ → Ω → GramCov.RLS.Vec d) (hr : ∀ j,Measurable[fil 0] (r j))
      (hrbound : ∀ j ω,‖WithLp.toLp 2 (r j ω)‖≤R)
      (M : Ω → GramCov.RLS.Mat d) (hMm : Measurable[fil 0] M) (hM : ∀ ω,(M ω).PosDef)
      (hLower : ∀ ω x,‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ (M ω *ᵥ x)),
      μ[({ω | ∃ T : ℕ,(∑ t ∈ Finset.range T,
        ‖WithLp.toLp 2 (projectedAuxiliaryScore E F c M w r t ω)‖^2)<
          c0*Real.log (1+(T : ℝ)/(1+‖euclideanOperator (M ω)‖))-R0}).indicator (fun _ => (1 : ℝ))|fil 0]≤ᵐ[μ]
        fun _ => η := by
  obtain ⟨c0,R0,hc0,hR0,happly⟩ := source_auxiliary_log_probability μ m d hm F c b hreach hs
    p v K R η hp hp4 hv hK hR hη
  refine ⟨c0,R0,hc0,hR0,?_⟩
  intro fil E hE w hw hmean hvar hhigh r hr hrbound M hMm hM hLower
  exact happly fil E hE w hw hmean hvar hhigh r hr hrbound M hMm hM hLower
    (fun ω => 1+‖euclideanOperator (M ω)‖) (initial_prior_clock_measurable (fil 0) M hMm)
    (fun ω => le_add_of_nonneg_right (norm_nonneg _))
    (fun ω x => initial_prior_clock_quadratic (M ω) x)

end GramCov.AuxiliaryScore
