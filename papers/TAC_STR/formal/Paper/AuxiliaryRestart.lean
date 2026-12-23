import Paper.AuxiliaryLog
import Paper.AuxiliarySelection

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.AuxiliaryScore

noncomputable def patchedPrior {Ω : Type*} {d : ℕ} (M : Ω → GramCov.RLS.Mat d)
    (N : Ω → ℕ) (n : ℕ) (ω : Ω) : GramCov.RLS.Mat d :=
  if N ω=n then M ω else 1

theorem patched_prior_measurable {Ω : Type*} (mΩ : MeasurableSpace Ω) {d : ℕ}
    (M : Ω → GramCov.RLS.Mat d) (hM : Measurable M) (N : Ω → ℕ) (hN : Measurable N) (n : ℕ) :
    Measurable (patchedPrior M N n) := by
  classical
  exact hM.ite (hN (measurableSet_singleton n)) measurable_const

theorem patched_prior_positive {Ω : Type*} {d : ℕ} (M : Ω → GramCov.RLS.Mat d)
    (hM : ∀ ω,(M ω).PosDef) (N : Ω → ℕ) (n : ℕ) (ω : Ω) :
    (patchedPrior M N n ω).PosDef := by
  classical
  dsimp only [patchedPrior]
  split_ifs
  · exact hM ω
  · exact Matrix.PosDef.one

theorem unit_prior_quadratic {d : ℕ} (x : GramCov.RLS.Vec d) :
    x ⬝ᵥ ((1 : GramCov.RLS.Mat d) *ᵥ x)=‖WithLp.toLp 2 x‖^2 := by
  rw [Matrix.one_mulVec,←coordinate_square_euclidean]
  simp only [coordinateSquare,dotProduct,pow_two]

theorem patched_prior_unit_lower {Ω : Type*} {d : ℕ} (M : Ω → GramCov.RLS.Mat d)
    (hM : ∀ ω x,‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ (M ω *ᵥ x))
    (N : Ω → ℕ) (n : ℕ) (ω : Ω) (x : GramCov.RLS.Vec d) :
    ‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ (patchedPrior M N n ω *ᵥ x) := by
  classical
  dsimp only [patchedPrior]
  split_ifs
  · exact hM ω x
  · exact (unit_prior_quadratic x).ge

theorem patched_prior_finite_upper {Ω : Type*} {d : ℕ} (M : Ω → GramCov.RLS.Mat d)
    (N : Ω → ℕ) (hM : ∀ ω x,x ⬝ᵥ (M ω *ᵥ x)≤(N ω : ℝ)*‖WithLp.toLp 2 x‖^2)
    (n : ℕ) (hn : 0<n) (ω : Ω) (x : GramCov.RLS.Vec d) :
    x ⬝ᵥ (patchedPrior M N n ω *ᵥ x)≤(n : ℝ)*‖WithLp.toLp 2 x‖^2 := by
  classical
  dsimp only [patchedPrior]
  split_ifs with h
  · simpa only [h] using hM ω x
  · rw [unit_prior_quadratic]
    have hn' : (1 : ℝ)≤n := by exact_mod_cast hn
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hn' (sq_nonneg ‖WithLp.toLp 2 x‖)

theorem patched_projected_score_agrees {Ω : Type*} {m d : ℕ}
    (E : Matrix (Fin d) (Fin m) ℝ) (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (M : Ω → GramCov.RLS.Mat d) (N : Ω → ℕ) (n : ℕ)
    (w : ℕ → Ω → ℝ) (r : ℕ → Ω → GramCov.RLS.Vec d) (t : ℕ) (ω : Ω) (h : N ω=n) :
    projectedAuxiliaryScore E F c (patchedPrior M N n) w r t ω=
      projectedAuxiliaryScore E F c M w r t ω := by
  classical
  simp only [projectedAuxiliaryScore,patchedPrior,if_pos h]

theorem capped_initial_clock_bound (N : ℕ) (H B : ℝ) (hB : 0<B) :
    (N : ℝ)≤B*max H ((N : ℝ)/B) := by
  have h := mul_le_mul_of_nonneg_left (le_max_right H ((N : ℝ)/B)) hB.le
  rw [mul_div_cancel₀ _ hB.ne'] at h
  exact h

theorem capped_initial_clock_agrees (N : ℕ) (H B : ℝ) (hB : 0<B) (hN : (N : ℝ)≤B*H) :
    max H ((N : ℝ)/B)=H := by
  apply max_eq_left
  exact (div_le_iff₀ hB).mpr (by simpa only [mul_comm] using hN)

theorem auxiliary_energy_failure_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (β : ℕ → Ω → GramCov.RLS.Vec d) (hβ : ∀ t,Measurable (β t))
    (H : Ω → ℝ) (hH : Measurable H) (c R : ℝ) :
    MeasurableSet {ω | ∃ T : ℕ,(∑ t ∈ Finset.range T,‖WithLp.toLp 2 (β t ω)‖^2)<
      c*Real.log (1+(T : ℝ)/H ω)-R} := by
  simp only [Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro T
  exact measurableSet_lt
    (Finset.measurable_sum _ fun t _ => (euclidean_norm_measurable _ (hβ t)).pow_const 2)
    ((measurable_const.mul ((measurable_const.add (measurable_const.div hH)).log)).sub measurable_const)


theorem auxiliary_random_base_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (m d : ℕ) (hm : 0<m) (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (b : ℕ) (hreach : ∀ x : GramCov.RLS.Vec m,(∀ a<b,x ⬝ᵥ ((F^a) *ᵥ c)=0) → x=0)
    (hs : ∀ r,Summable (fun j => |((F^j) *ᵥ c) r|))
    (p v K R η B : ℝ) (hp : 2<p) (hp4 : p≤4) (hv : 0<v) (hK : 0≤K)
    (hR : 0≤R) (hη : 0<η) (hB : 0<B) :
    ∃ c0 R0 : ℝ,0<c0 ∧ 0≤R0 ∧
      ∀ (fil : Filtration ℕ mΩ) (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1)
      (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[fil (j+1)] (w j))
      (hmean : ∀ j,μ[w j|fil j]=ᵐ[μ] fun _ => 0)
      (hvar : ∀ j,μ[(fun ω => w j ω*w j ω)|fil j]=ᵐ[μ] fun _ => v)
      (hhigh : ∀ j,positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (|w j ω|^p))≤ᵐ[μ]
        fun _ => ENNReal.ofReal K)
      (r : ℕ → Ω → GramCov.RLS.Vec d) (hr : ∀ j,Measurable[fil 0] (r j))
      (hrbound : ∀ j ω,‖WithLp.toLp 2 (r j ω)‖≤R)
      (N : Ω → ℕ) (hN : Measurable[fil 0] N) (hNpos : ∀ ω,0<N ω) (hb : ∀ ω,4*b≤N ω)
      (M : Ω → GramCov.RLS.Mat d) (hMm : Measurable[fil 0] M) (hM : ∀ ω,(M ω).PosDef)
      (hLower : ∀ ω x,‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ (M ω *ᵥ x))
      (hUpper : ∀ ω x,x ⬝ᵥ (M ω *ᵥ x)≤(N ω : ℝ)*‖WithLp.toLp 2 x‖^2)
      (H : Ω → ℝ) (hH : Measurable[fil 0] H) (hHpos : ∀ ω,0<H ω)
      (hNH : ∀ ω,(N ω : ℝ)≤B*H ω),
      μ[({ω | ∃ T : ℕ,(∑ t ∈ Finset.range T,
        ‖WithLp.toLp 2 (projectedAuxiliaryScore E F c M w r t ω)‖^2)<
          c0*Real.log (1+(T : ℝ)/H ω)-R0}).indicator (fun _ => (1 : ℝ))|fil 0]≤ᵐ[μ]
        fun _ => η := by
  classical
  obtain ⟨c0,R0,hc0,hR0,hfixed⟩ := auxiliary_fixed_base_probability μ m d hm F c b hreach hs
    p v K R η B hp hp4 hv hK hR hη hB.le
  refine ⟨c0,R0,hc0,hR0,?_⟩
  intro fil E hE w hw hmean hvar hhigh r hr hrbound N hN hNpos hb M hMm hM hLower hUpper H hH hHpos hNH
  let cap : ℕ → Ω → ℝ := fun n ω => max (H ω) ((n : ℝ)/B)
  let Bad : ℕ → Set Ω := fun n => if 0<n ∧ 4*b≤n then
    {ω | ∃ T : ℕ,(∑ t ∈ Finset.range T,
      ‖WithLp.toLp 2 (projectedAuxiliaryScore E F c (patchedPrior M N n) w r t ω)‖^2)<
        c0*Real.log (1+(T : ℝ)/cap n ω)-R0} else ∅
  have hpatch (n : ℕ) : Measurable[fil 0] (patchedPrior M N n) :=
    patched_prior_measurable (fil 0) M hMm N hN n
  have hcap (n : ℕ) : Measurable[fil 0] (cap n) := hH.max measurable_const
  have hBad (n : ℕ) : MeasurableSet (Bad n) := by
    dsimp only [Bad]
    split_ifs
    · exact auxiliary_energy_failure_measurable _
        (fun t => (projected_auxiliary_score_measurable fil E F c _ (hpatch n) r hr w hw t).mono (fil.le t) le_rfl)
        (cap n) ((hcap n).mono (fil.le 0) le_rfl) c0 R0
    · exact MeasurableSet.empty
  have hprob (n : ℕ) : μ[(Bad n).indicator (fun _ => (1 : ℝ))|fil 0]≤ᵐ[μ] fun _ => η := by
    by_cases hn : 0<n ∧ 4*b≤n
    · have h := hfixed fil E hE w hw hmean hvar hhigh r hr hrbound n hn.1 hn.2
        (patchedPrior M N n) (hpatch n) (patched_prior_positive M hM N n)
        (patched_prior_unit_lower M hLower N n) (patched_prior_finite_upper M N hUpper n hn.1)
        (cap n) (hcap n) (fun ω => (hHpos ω).trans_le (le_max_left _ _))
        (fun ω => capped_initial_clock_bound n (H ω) B hB)
      simpa only [Bad,if_pos hn] using h
    · simpa only [Bad,if_neg hn,Set.indicator_empty,condExp_const (fil.le 0),Pi.zero_apply] using
        (ae_of_all μ fun _ => hη.le)
  have hselected := initial_selection_conditional_probability (fil 0) μ (fil.le 0) Bad hBad N hN η hη.le hprob
  let Original := {ω | ∃ T : ℕ,(∑ t ∈ Finset.range T,
    ‖WithLp.toLp 2 (projectedAuxiliaryScore E F c M w r t ω)‖^2)<
      c0*Real.log (1+(T : ℝ)/H ω)-R0}
  have hmember (ω : Ω) : ω ∈ Bad (N ω) ↔ ω ∈ Original := by
    have hp : 0<N ω ∧ 4*b≤N ω := ⟨hNpos ω,hb ω⟩
    have hb (t : ℕ) := patched_projected_score_agrees E F c M N (N ω) w r t ω rfl
    have hc : cap (N ω) ω=H ω := capped_initial_clock_agrees (N ω) (H ω) B hB (hNH ω)
    simp only [Bad,Original,if_pos hp,Set.mem_setOf_eq]
    simp_rw [hb]
    rw [hc]
  have hi : (fun ω => (Bad (N ω)).indicator (fun _ => (1 : ℝ)) ω)=
      Original.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases he : ω ∈ Original
    · rw [Set.indicator_of_mem ((hmember ω).mpr he),Set.indicator_of_mem he]
    · have hn : ω ∉ Bad (N ω) := fun h => he ((hmember ω).mp h)
      rw [Set.indicator_of_notMem hn,Set.indicator_of_notMem he]
  rw [hi] at hselected
  exact hselected

end GramCov.AuxiliaryScore
