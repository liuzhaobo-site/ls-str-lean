import Paper.NoiseSquareLaw
import Paper.ScoreIsometry
set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology BigOperators
namespace Paper002.Moment.BurstWindow
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- Source: latex/main.tex:144-180,280-291,988. Finite lag cross terms
-- need only the constant conditional second moment, not a fourth moment.
def shiftedFiltration (F : Filtration ℕ mΩ) (k : ℕ) : Filtration ℕ mΩ where
  seq n := F (n+k)
  mono' := fun _ _ h => F.mono (Nat.add_le_add_right h k)
  le' n := F.le (n+k)

theorem noise_second_moment (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (v : ℝ) (hvar : ∀ n,μ[(fun ω => w n ω^2)|F n]=ᵐ[μ]fun _ => v) (n : ℕ) :
    (∫ ω,w n ω^2 ∂μ)=v := by
  calc
    _=∫ ω,μ[(fun ω => w n ω^2)|F n] ω ∂μ := (integral_condExp (F.le n)).symm
    _=∫ _ : Ω,v ∂μ := integral_congr_ae (hvar n)
    _=v := by simp

theorem noise_cross_product_integrable (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (v : ℝ) (hv : 0<v) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hvar : ∀ n,μ[(fun ω => w n ω^2)|F n]=ᵐ[μ]fun _ => v)
    (i j : ℕ) (hij : i<j) :
    MemLp (fun ω => w i ω*w j ω) 2 μ := by
  have hI := GramCov.NoiseSquare.square_integrable_of_positive_conditional_variance F w v hv hvar
  have hL (n : ℕ) : MemLp (w n) 2 μ :=
    (memLp_two_iff_integrable_sq ((hw n).mono (F.le (n+1)) le_rfl).aestronglyMeasurable).mpr (hI n)
  exact GramCov.AuxiliaryScore.predictable_noise_product_L2 (F j) μ (F.le j) (w i) (w j)
    ((hw i).mono (F.mono (by omega)) le_rfl) ((hw j).mono (F.le (j+1)) le_rfl)
    (hL i) (hL j) v (hvar j)

theorem noise_cross_second_moment (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (v : ℝ) (hv : 0<v) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hvar : ∀ n,μ[(fun ω => w n ω^2)|F n]=ᵐ[μ]fun _ => v)
    (i j : ℕ) (hij : i<j) :
    (∫ ω,(w i ω*w j ω)^2 ∂μ)=v^2 := by
  have hI := GramCov.NoiseSquare.square_integrable_of_positive_conditional_variance F w v hv hvar
  have hprod := (noise_cross_product_integrable F w v hv hw hvar i j hij).integrable_sq
  have hcoef : StronglyMeasurable[F j] (fun ω => w i ω^2) :=
    (((hw i).mono (F.mono (by omega)) le_rfl).pow_const 2).stronglyMeasurable
  have hprod' : Integrable (fun ω => w i ω^2*w j ω^2) μ := by
    simpa only [mul_pow] using hprod
  have hce : μ[(fun ω => (w i ω*w j ω)^2)|F j]=ᵐ[μ]fun ω => w i ω^2*v := by
    have heq : (fun ω => (w i ω*w j ω)^2)=(fun ω => w i ω^2*w j ω^2) := by
      funext ω; ring
    rw [heq]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hcoef hprod' (hI j),hvar j] with ω hp hv
    simpa only [Pi.mul_apply,hv] using hp
  calc
    _=∫ ω,μ[(fun ω => (w i ω*w j ω)^2)|F j] ω ∂μ := (integral_condExp (F.le j)).symm
    _=∫ ω,w i ω^2*v ∂μ := integral_congr_ae hce
    _=(∫ ω,w i ω^2 ∂μ)*v := integral_mul_const _ _
    _=v^2 := by rw [noise_second_moment F w v hvar i]; ring

theorem noise_cross_conditional_mean (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (v : ℝ) (hv : 0<v) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hvar : ∀ n,μ[(fun ω => w n ω^2)|F n]=ᵐ[μ]fun _ => v)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ]fun _ => 0)
    (i j : ℕ) (hij : i<j) :
    μ[(fun ω => w i ω*w j ω)|F j]=ᵐ[μ]fun _ => 0 := by
  have hI := GramCov.NoiseSquare.square_integrable_of_positive_conditional_variance F w v hv hvar
  have hL : MemLp (w j) 2 μ :=
    (memLp_two_iff_integrable_sq ((hw j).mono (F.le (j+1)) le_rfl).aestronglyMeasurable).mpr (hI j)
  have hprod := (noise_cross_product_integrable F w v hv hw hvar i j hij).integrable (by norm_num)
  have hc : StronglyMeasurable[F j] (w i) :=
    ((hw i).mono (F.mono (by omega)) le_rfl).stronglyMeasurable
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hc hprod (hL.integrable (by norm_num)),hmean j] with ω hp hm
  simpa only [Pi.mul_apply,hm,mul_zero] using hp

theorem forward_noise_cross_mean (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (v : ℝ) (hv : 0<v) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hvar : ∀ n,μ[(fun ω => w n ω^2)|F n]=ᵐ[μ]fun _ => v)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ]fun _ => 0)
    (i j : ℕ) (hij : i<j) :
    ∀ᵐ ω ∂μ,Tendsto (fun N => (∑ n∈Finset.range N,w (n+i) ω*w (n+j) ω)/N) atTop (𝓝 0) := by
  let G := shiftedFiltration F j
  refine GramCov.NoiseSquare.martingale_mean_zero_of_uniform_moment
    (F:=G) (D:=fun n ω => w (n+i) ω*w (n+j) ω) (p:=2) (by norm_num) le_rfl
    ?_ ?_ ?_ (v^2) (sq_nonneg v) ?_
  · intro n
    exact ((hw (n+i)).mono (F.mono (by omega)) le_rfl).mul
      (by simpa only [G,shiftedFiltration,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hw (n+j))
  · intro n
    simpa only [ENNReal.ofReal_ofNat] using noise_cross_product_integrable F w v hv hw hvar (n+i) (n+j) (by omega)
  · intro n
    exact noise_cross_conditional_mean F w v hv hw hvar hmean (n+i) (n+j) (by omega)
  · intro n
    have he := noise_cross_second_moment F w v hv hw hvar (n+i) (n+j) (by omega)
    simpa only [Real.rpow_two, sq_abs] using he.le

theorem forward_noise_square_mean (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (v ν : ℝ) (hv : 0<v) (hν : 2<ν) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hvar : ∀ n,μ[(fun ω => w n ω^2)|F n]=ᵐ[μ]fun _ => v)
    (c : ℕ → Ω → ℝ≥0∞) (hc : ∀ n,Measurable[F n] (c n))
    (hcond : ∀ n S,MeasurableSet[F n] S →
      (∫⁻ ω in S,ENNReal.ofReal (|w n ω|^ν) ∂μ)≤∫⁻ ω in S,c n ω ∂μ)
    (hbounded : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,c n ω≤ENNReal.ofReal K) (i : ℕ) :
    ∀ᵐ ω ∂μ,Tendsto (fun N => (∑ n∈Finset.range N,w (n+i) ω^2)/N) atTop (𝓝 v) := by
  refine GramCov.NoiseSquare.noise_square_strong_law (shiftedFiltration F i)
    (fun n => w (n+i)) v ν hv hν ?_ (fun n => hvar (n+i))
    (fun n => c (n+i)) (fun n => hc (n+i)) (fun n => hcond (n+i)) ?_
  · intro n
    simpa only [shiftedFiltration,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hw (n+i)
  · filter_upwards [hbounded] with ω hω
    obtain ⟨K,hK,hall⟩ := hω
    exact ⟨K,hK,fun n => hall (n+i)⟩

theorem forward_noise_covariance (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (v ν : ℝ) (hv : 0<v) (hν : 2<ν) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hvar : ∀ n,μ[(fun ω => w n ω^2)|F n]=ᵐ[μ]fun _ => v)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ]fun _ => 0)
    (c : ℕ → Ω → ℝ≥0∞) (hc : ∀ n,Measurable[F n] (c n))
    (hcond : ∀ n S,MeasurableSet[F n] S →
      (∫⁻ ω in S,ENNReal.ofReal (|w n ω|^ν) ∂μ)≤∫⁻ ω in S,c n ω ∂μ)
    (hbounded : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,c n ω≤ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ,∀ i j : ℕ,Tendsto
      (fun N => (∑ n∈Finset.range N,w (n+i) ω*w (n+j) ω)/N)
      atTop (𝓝 (if i=j then v else 0)) := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  rcases lt_trichotomy i j with hij|hij|hij
  · simpa only [ne_of_lt hij,if_false] using forward_noise_cross_mean F w v hv hw hvar hmean i j hij
  · subst j
    simpa only [if_true,pow_two] using forward_noise_square_mean F w v ν hv hν hw hvar c hc hcond hbounded i
  · simpa only [ne_of_gt hij,if_false,mul_comm] using forward_noise_cross_mean F w v hv hw hvar hmean j i hij

end Paper002.Moment.BurstWindow
