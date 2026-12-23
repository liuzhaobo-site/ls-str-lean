import Paper.DriftLower
import Paper.PredictableScoreSeries
import LegacyPaper002.VectorMoment
set_option autoImplicit false
namespace GramCov.ScoreComparison
open Real Matrix RLS MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory BigOperators MatrixOrder

noncomputable def retainedEnergy {Ω : Type*} {d : ℕ} (rows : ℕ → Ω → Vec d)
    (budget : ℕ → Ω → ℝ) (keep : ℕ → Ω → Prop) (n : ℕ) (ω : Ω) : ℝ := by
  classical
  exact Nat.rec 0 (fun j S=>if keep j ω ∧ S+‖WithLp.toLp 2 (rows j ω)‖^2≤budget j ω
    then S+‖WithLp.toLp 2 (rows j ω)‖^2 else S) n

noncomputable def retainedRow {Ω : Type*} {d : ℕ} (rows : ℕ → Ω → Vec d)
    (budget : ℕ → Ω → ℝ) (keep : ℕ → Ω → Prop) (n : ℕ) (ω : Ω) : Vec d := by
  classical
  exact if keep n ω ∧ retainedEnergy rows budget keep n ω+‖WithLp.toLp 2 (rows n ω)‖^2≤budget n ω
    then rows n ω else 0

theorem retained_energy_step {Ω : Type*} {d : ℕ} (rows : ℕ → Ω → Vec d)
    (budget : ℕ → Ω → ℝ) (keep : ℕ → Ω → Prop) (n : ℕ) (ω : Ω) :
    retainedEnergy rows budget keep (n+1) ω=retainedEnergy rows budget keep n ω+
      ‖WithLp.toLp 2 (retainedRow rows budget keep n ω)‖^2 := by
  classical
  simp only [retainedEnergy,retainedRow,Nat.rec_add_one]
  split_ifs <;> simp

theorem retained_energy_nonnegative {Ω : Type*} {d : ℕ} (rows : ℕ → Ω → Vec d)
    (budget : ℕ → Ω → ℝ) (keep : ℕ → Ω → Prop) (n : ℕ) (ω : Ω) :
    0≤retainedEnergy rows budget keep n ω := by
  induction n with
  | zero => simp [retainedEnergy]
  | succ n ih => rw [retained_energy_step];exact add_nonneg ih (sq_nonneg _)

theorem retained_energy_sum {Ω : Type*} {d : ℕ} (rows : ℕ → Ω → Vec d)
    (budget : ℕ → Ω → ℝ) (keep : ℕ → Ω → Prop) (n : ℕ) (ω : Ω) :
    retainedEnergy rows budget keep n ω=∑j∈Finset.range n,
      ‖WithLp.toLp 2 (retainedRow rows budget keep j ω)‖^2 := by
  induction n with
  | zero => simp [retainedEnergy]
  | succ n ih => rw [retained_energy_step,Finset.sum_range_succ,ih]

theorem retained_energy_budget {Ω : Type*} {d : ℕ} (rows : ℕ → Ω → Vec d)
    (budget : ℕ → Ω → ℝ) (keep : ℕ → Ω → Prop)
    (hb : ∀ n ω, 0≤budget n ω) (hmono : ∀ n ω, budget n ω≤budget (n+1) ω) (n : ℕ) (ω : Ω) :
    retainedEnergy rows budget keep n ω≤budget n ω := by
  classical
  induction n with
  | zero => simpa only [retainedEnergy,Nat.rec_zero] using hb 0 ω
  | succ n ih =>
    change (if keep n ω ∧ retainedEnergy rows budget keep n ω+‖WithLp.toLp 2 (rows n ω)‖^2≤budget n ω
      then retainedEnergy rows budget keep n ω+‖WithLp.toLp 2 (rows n ω)‖^2
      else retainedEnergy rows budget keep n ω)≤budget (n+1) ω
    split_ifs with h
    · exact h.2.trans (hmono n ω)
    · exact ih.trans (hmono n ω)

theorem retained_energy_budget_last {Ω : Type*} {d : ℕ} (rows : ℕ → Ω → Vec d)
    (budget : ℕ → Ω → ℝ) (keep : ℕ → Ω → Prop)
    (hb : ∀ n ω, 0≤budget n ω) (hmono : ∀ n ω, budget n ω≤budget (n+1) ω) (n : ℕ) (ω : Ω) :
    (∑j∈Finset.range (n+1),‖WithLp.toLp 2 (retainedRow rows budget keep j ω)‖^2)≤budget n ω := by
  classical
  rw [←retained_energy_sum]
  have hh:=retained_energy_budget rows budget keep hb hmono n ω
  change (if keep n ω ∧ retainedEnergy rows budget keep n ω+‖WithLp.toLp 2 (rows n ω)‖^2≤budget n ω
    then retainedEnergy rows budget keep n ω+‖WithLp.toLp 2 (rows n ω)‖^2
    else retainedEnergy rows budget keep n ω)≤budget n ω
  split_ifs with h
  · exact h.2
  · exact hh

theorem retained_row_agrees {Ω : Type*} {d : ℕ} (rows : ℕ → Ω → Vec d)
    (budget : ℕ → Ω → ℝ) (keep : ℕ → Ω → Prop) (ω : Ω) (n : ℕ)
    (hkeep : ∀ j ≤n,keep j ω)
    (hbudget : ∀ j ≤n,(∑i∈Finset.range (j+1),‖WithLp.toLp 2 (rows i ω)‖^2)≤budget j ω) :
    retainedRow rows budget keep n ω=rows n ω := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he:retainedEnergy rows budget keep n ω=∑i∈Finset.range n,‖WithLp.toLp 2 (rows i ω)‖^2:=by
      rw [retained_energy_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hin:i<n:=Finset.mem_range.mp hi
      rw [ih i hin (fun j hj=>hkeep j (hj.trans hin.le)) (fun j hj=>hbudget j (hj.trans hin.le))]
    unfold retainedRow
    rw [if_pos ⟨hkeep n le_rfl,by rw [he,←Finset.sum_range_succ];exact hbudget n le_rfl⟩]



theorem retained_energy_predictable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) {d : ℕ} (rows : ℕ → Ω → Vec d)
    (budget : ℕ → Ω → ℝ) (keep : ℕ → Ω → Prop)
    (hrows : ∀ n, Measurable[ℱ n] (rows n)) (hbudget : ∀ n, Measurable[ℱ n] (budget n))
    (hkeep : ∀ n, MeasurableSet[ℱ n] {ω|keep n ω}) (n : ℕ) :
    Measurable[ℱ n] (retainedEnergy rows budget keep n) := by
  classical
  induction n with
  | zero => change Measurable[ℱ 0] (fun _=> (0:ℝ));exact measurable_const
  | succ n ih =>
    letI : MeasurableSpace Ω:=ℱ n
    have hQ:Measurable (fun ω=>‖WithLp.toLp 2 (rows n ω)‖^2):=
      (Paper002.Moment.euclidean_norm_measurable (rows n) (hrows n)).pow_const 2
    have hc:MeasurableSet {ω|keep n ω ∧ retainedEnergy rows budget keep n ω+
        ‖WithLp.toLp 2 (rows n ω)‖^2≤budget n ω}:=
      (hkeep n).inter (measurableSet_le (ih.add hQ) (hbudget n))
    have hm:Measurable (fun ω=>if keep n ω ∧ retainedEnergy rows budget keep n ω+
        ‖WithLp.toLp 2 (rows n ω)‖^2≤budget n ω
        then retainedEnergy rows budget keep n ω+‖WithLp.toLp 2 (rows n ω)‖^2
        else retainedEnergy rows budget keep n ω):=(ih.add hQ).ite hc ih
    exact hm.mono (ℱ.mono (Nat.le_succ n)) le_rfl

theorem retained_row_predictable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) {d : ℕ} (rows : ℕ → Ω → Vec d)
    (budget : ℕ → Ω → ℝ) (keep : ℕ → Ω → Prop)
    (hrows : ∀ n, Measurable[ℱ n] (rows n)) (hbudget : ∀ n, Measurable[ℱ n] (budget n))
    (hkeep : ∀ n, MeasurableSet[ℱ n] {ω|keep n ω}) (n : ℕ) :
    Measurable[ℱ n] (retainedRow rows budget keep n) := by
  classical
  have hE:=retained_energy_predictable ℱ rows budget keep hrows hbudget hkeep n
  letI : MeasurableSpace Ω:=ℱ n
  have hQ:Measurable (fun ω=>‖WithLp.toLp 2 (rows n ω)‖^2):=
    (Paper002.Moment.euclidean_norm_measurable (rows n) (hrows n)).pow_const 2
  have hc:MeasurableSet {ω|keep n ω ∧ retainedEnergy rows budget keep n ω+
      ‖WithLp.toLp 2 (rows n ω)‖^2≤budget n ω}:=
    (hkeep n).inter (measurableSet_le (hE.add hQ) (hbudget n))
  exact (hrows n).ite hc measurable_const



noncomputable def logarithmicBudget {Ω : Type*} (H D : Ω → ℝ) (C : ℝ) (j : ℕ) (ω : Ω) : ℝ:=
  C*(D ω+Real.log (1+((j+1:ℕ):ℝ)/H ω))

theorem retained_logarithmic_budget {Ω : Type*} {d : ℕ} (rows : ℕ → Ω → Vec d)
    (H D : Ω → ℝ) (C : ℝ) (hH : ∀ ω, 0<H ω) (hD : ∀ ω, 0≤D ω) (hC : 0≤C)
    (keep : ℕ → Ω → Prop) (t : ℕ) (ω : Ω) :
    (∑j∈Finset.range t,‖WithLp.toLp 2 (retainedRow rows (logarithmicBudget H D C) keep j ω)‖^2)≤
      C*(D ω+Real.log (1+(t:ℝ)/H ω)) := by
  have hb (n : ℕ) (ω : Ω) : 0≤logarithmicBudget H D C n ω:=by
    dsimp only [logarithmicBudget]
    exact mul_nonneg hC (add_nonneg (hD ω) (Real.log_nonneg
      (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (hH ω).le))))
  have hm (n : ℕ) (ω : Ω) : logarithmicBudget H D C n ω≤logarithmicBudget H D C (n+1) ω:=by
    dsimp only [logarithmicBudget]
    apply mul_le_mul_of_nonneg_left _ hC
    apply add_le_add_left
    apply Real.log_le_log (by have hh:=hH ω;positivity)
    apply add_le_add_left
    apply div_le_div_of_nonneg_right _ (hH ω).le
    exact_mod_cast Nat.le_succ (n+1)
  cases t with
  | zero => simp only [Finset.range_zero,Finset.sum_empty,Nat.cast_zero,zero_div,add_zero,Real.log_one]
            exact mul_nonneg hC (hD ω)
  | succ n => exact retained_energy_budget_last rows (logarithmicBudget H D C) keep hb hm n ω

theorem logarithmic_budget_predictable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) (H D : Ω → ℝ) (C : ℝ)
    (hH : Measurable[ℱ 0] H) (hD : Measurable[ℱ 0] D) (j : ℕ) :
    Measurable[ℱ j] (logarithmicBudget H D C j) := by
  letI : MeasurableSpace Ω:=ℱ 0
  have hh:Measurable (logarithmicBudget H D C j):=
    (hD.add ((measurable_const.div hH).const_add 1).log).const_mul C
  exact hh.mono (ℱ.mono (Nat.zero_le j)) le_rfl

theorem retained_operator_coordinate_budget {Ω : Type*} {d a : ℕ} (rows : ℕ → Ω → Vec d)
    (H D : Ω → ℝ) (C : ℝ) (hH : ∀ ω, 0<H ω) (hD : ∀ ω, 0≤D ω) (hC : 0≤C)
    (keep : ℕ → Ω → Prop) (t : ℕ) (ω : Ω) (R : Matrix (Fin a) (Fin d) ℝ) (K L : ℝ)
    (hL : 0<L) (hR : ∀ x : Vec d,‖WithLp.toLp 2 (R *ᵥx)‖^2≤
      K^2/(L+t)^2*‖WithLp.toLp 2 x‖^2) (i : Fin a) :
    (∑j∈Finset.range t,((R *ᵥretainedRow rows (logarithmicBudget H D C) keep j ω) i)^2)≤
      K^2*C*(D ω+Real.log (1+(t:ℝ)/H ω))/(L+t)^2 := by
  have hb:=retained_logarithmic_budget rows H D C hH hD hC keep t ω
  calc _≤∑j∈Finset.range t,K^2/(L+t)^2*
          ‖WithLp.toLp 2 (retainedRow rows (logarithmicBudget H D C) keep j ω)‖^2:=by
         apply Finset.sum_le_sum
         intro j hj
         exact (AuxiliaryDrift.euclidean_coordinate_square _ i).trans (hR _)
       _=K^2/(L+t)^2*(∑j∈Finset.range t,
          ‖WithLp.toLp 2 (retainedRow rows (logarithmicBudget H D C) keep j ω)‖^2):=by rw [Finset.mul_sum]
       _≤K^2/(L+t)^2*(C*(D ω+Real.log (1+(t:ℝ)/H ω))):=
         mul_le_mul_of_nonneg_left hb (by positivity)
       _=_:=by ring



theorem logarithmic_ratio_uniform (L H D Z : ℝ) (t : ℕ)
    (hL : 1≤L) (hH : L≤H) (hZ : 0≤Z) (hD : D≤Z*L) :
    (D+Real.log (1+(t:ℝ)/H))/(L+t)^2≤Z+t := by
  have hLp:0<L:=by linarith
  have hHp:0<H:=hLp.trans_le hH
  have ht:0≤(t:ℝ):=Nat.cast_nonneg t
  have hell:Real.log (1+(t:ℝ)/H)≤(t:ℝ):=by
    have hh:=Real.log_le_sub_one_of_pos (by positivity:0<1+(t:ℝ)/H)
    have hd:(t:ℝ)/H≤t:=(div_le_self ht (by linarith:1≤H))
    linarith
  have hpow:L≤(L+(t:ℝ))^2:=by nlinarith
  have h1:=mul_le_mul_of_nonneg_left hpow (add_nonneg hZ ht)
  have h2:0≤(t:ℝ)*(L-1):=mul_nonneg ht (by linarith)
  apply (div_le_iff₀ (by positivity:(0:ℝ)<(L+t)^2)).mpr
  nlinarith



noncomputable def retainedCoefficient {Ω : Type*} {d a : ℕ}
    (R : ℕ → Ω → Matrix (Fin a) (Fin d) ℝ) (rows : ℕ → Ω → Vec d)
    (H D : Ω → ℝ) (C : ℝ) (keep : ℕ → Ω → Prop) (i : Fin a) (t j : ℕ) (ω : Ω) : ℝ:=
  if j<t then (R t ω *ᵥretainedRow rows (logarithmicBudget H D C) keep j ω) i else 0

theorem retained_coefficient_predictable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) {d a : ℕ} (R : ℕ → Ω → Matrix (Fin a) (Fin d) ℝ)
    (hR : ∀ t i k, Measurable[ℱ 0] (fun ω=>R t ω i k)) (rows : ℕ → Ω → Vec d) (hrows : ∀ j, Measurable[ℱ j] (rows j))
    (H D : Ω → ℝ) (C : ℝ) (hH : Measurable[ℱ 0] H) (hD : Measurable[ℱ 0] D)
    (keep : ℕ → Ω → Prop) (hkeep : ∀ j, MeasurableSet[ℱ j] {ω|keep j ω}) (i : Fin a) (t j : ℕ) :
    StronglyMeasurable[ℱ j] (retainedCoefficient R rows H D C keep i t j) := by
  change StronglyMeasurable[ℱ j] (fun ω=>if j<t then (R t ω *ᵥretainedRow rows (logarithmicBudget H D C) keep j ω) i else 0)
  by_cases hj:j<t
  · have hd:=retained_row_predictable ℱ rows (logarithmicBudget H D C) keep hrows
      (logarithmic_budget_predictable ℱ H D C hH hD) hkeep j
    have hr (k : Fin d):Measurable[ℱ j] (fun ω=>R t ω i k):=(hR t i k).mono (ℱ.mono (Nat.zero_le j)) le_rfl
    letI : MeasurableSpace Ω:=ℱ j
    have hm:Measurable (fun ω=>(R t ω *ᵥretainedRow rows (logarithmicBudget H D C) keep j ω) i):=by
      change Measurable (fun ω=>∑k,R t ω i k*retainedRow rows (logarithmicBudget H D C) keep j ω k)
      exact Finset.measurable_sum Finset.univ (fun k _=>(hr k).mul ((measurable_pi_apply k).comp hd))
    simpa only [retainedCoefficient,if_pos hj] using hm.stronglyMeasurable
  · simpa only [retainedCoefficient,if_neg hj] using
      (stronglyMeasurable_const:StronglyMeasurable[ℱ j] (fun _ : Ω=>(0:ℝ)))

theorem retained_coefficient_energy {Ω : Type*} {d a : ℕ}
    (R : ℕ → Ω → Matrix (Fin a) (Fin d) ℝ) (rows : ℕ → Ω → Vec d)
    (L H D : Ω → ℝ) (C K : ℝ) (hL : ∀ ω, 1≤L ω) (hH : ∀ ω, L ω≤H ω)
    (hD : ∀ ω, 0≤D ω) (hC : 0≤C) (keep : ℕ → Ω → Prop)
    (hR : ∀ t ω, ∀ x : Vec d,‖WithLp.toLp 2 (R t ω *ᵥx)‖^2≤
      K^2/(L ω+t)^2*‖WithLp.toLp 2 x‖^2) (i : Fin a) (t : ℕ) (ω : Ω) :
    (∑j∈Finset.range t,(retainedCoefficient R rows H D C keep i t j ω)^2)≤
      K^2*C*(D ω+Real.log (1+(t:ℝ)/H ω))/(L ω+t)^2 := by
  have he:(∑j∈Finset.range t,(retainedCoefficient R rows H D C keep i t j ω)^2)=
      ∑j∈Finset.range t,((R t ω *ᵥretainedRow rows (logarithmicBudget H D C) keep j ω) i)^2:=by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [retainedCoefficient,if_pos (Finset.mem_range.mp hj)]
  rw [he]
  exact retained_operator_coordinate_budget rows H D C (fun ω=>by linarith [hL ω,hH ω]) hD hC
    keep t ω (R t ω) K (L ω) (by linarith [hL ω]) (hR t ω) i

theorem retained_coefficient_uniform_bound {Ω : Type*} {d a : ℕ}
    (R : ℕ → Ω → Matrix (Fin a) (Fin d) ℝ) (rows : ℕ → Ω → Vec d)
    (L H D : Ω → ℝ) (C K Z : ℝ) (hL : ∀ ω, 1≤L ω) (hH : ∀ ω, L ω≤H ω)
    (hD : ∀ ω, 0≤D ω) (hC : 0≤C) (hZ : 0≤Z) (hDZ : ∀ ω, D ω≤Z*L ω) (keep : ℕ → Ω → Prop)
    (hR : ∀ t ω, ∀ x : Vec d,‖WithLp.toLp 2 (R t ω *ᵥx)‖^2≤
      K^2/(L ω+t)^2*‖WithLp.toLp 2 x‖^2) (i : Fin a) (t j : ℕ) :
    ∀ ω, ‖retainedCoefficient R rows H D C keep i t j ω‖≤Real.sqrt (K^2*C*(Z+t)) := by
  intro ω
  by_cases hj:j<t
  · have hsingle:=Finset.single_le_sum (fun k (_:k∈Finset.range t)=>
      sq_nonneg (retainedCoefficient R rows H D C keep i t k ω)) (Finset.mem_range.mpr hj)
    have henergy:=retained_coefficient_energy R rows L H D C K hL hH hD hC keep hR i t ω
    have hratio:=mul_le_mul_of_nonneg_left (logarithmic_ratio_uniform (L ω) (H ω) (D ω) Z t
      (hL ω) (hH ω) hZ (hDZ ω)) (mul_nonneg (sq_nonneg K) hC)
    have hsq:(retainedCoefficient R rows H D C keep i t j ω)^2≤K^2*C*(Z+t):=by
      have he:K^2*C*((D ω+Real.log (1+(t:ℝ)/H ω))/(L ω+t)^2)=
          K^2*C*(D ω+Real.log (1+(t:ℝ)/H ω))/(L ω+t)^2:=by ring
      rw [he] at hratio
      exact hsingle.trans (henergy.trans hratio)
    rw [Real.norm_eq_abs]
    have hs:=Real.sq_sqrt (show 0≤K^2*C*(Z+t) by positivity)
    nlinarith [sq_abs (retainedCoefficient R rows H D C keep i t j ω),
      abs_nonneg (retainedCoefficient R rows H D C keep i t j ω),Real.sqrt_nonneg (K^2*C*(Z+t))]
  · simp only [retainedCoefficient,if_neg hj,norm_zero]
    exact Real.sqrt_nonneg _



noncomputable def retainedScore {Ω : Type*} {d a : ℕ}
    (R : ℕ → Ω → Matrix (Fin a) (Fin d) ℝ) (rows : ℕ → Ω → Vec d)
    (H D : Ω → ℝ) (C : ℝ) (keep : ℕ → Ω → Prop) (w : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : Vec a:=
  R t ω *ᵥ(∑j∈Finset.range t,w j ω • retainedRow rows (logarithmicBudget H D C) keep j ω)

theorem retained_score_projection {Ω : Type*} {d a : ℕ}
    (R : ℕ → Ω → Matrix (Fin a) (Fin d) ℝ) (rows : ℕ → Ω → Vec d)
    (H D : Ω → ℝ) (C : ℝ) (keep : ℕ → Ω → Prop) (w : ℕ → Ω → ℝ)
    (i : Fin a) (t : ℕ) (ω : Ω) :
    retainedScore R rows H D C keep w t ω i=
      ∑j∈Finset.range t,retainedCoefficient R rows H D C keep i t j ω*w j ω := by
  rw [retainedScore,Matrix.mulVec_sum]
  simp only [Finset.sum_apply,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [retainedCoefficient,if_pos (Finset.mem_range.mp hj),mul_comm]

theorem retained_coordinate_conditional_square {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) {d a : ℕ}
    (R : ℕ → Ω → Matrix (Fin a) (Fin d) ℝ) (hRm : ∀ t i k, Measurable[ℱ 0] (fun ω=>R t ω i k))
    (rows : ℕ → Ω → Vec d) (hrows : ∀ j, Measurable[ℱ j] (rows j))
    (L H D : Ω → ℝ) (hLm : Measurable[ℱ 0] L) (hHm : Measurable[ℱ 0] H) (hDm : Measurable[ℱ 0] D)
    (C K Z : ℝ) (hL : ∀ ω, 1≤L ω) (hH : ∀ ω, L ω≤H ω) (hD : ∀ ω, 0≤D ω)
    (hC : 0≤C) (hZ : 0≤Z) (hDZ : ∀ ω, D ω≤Z*L ω)
    (keep : ℕ → Ω → Prop) (hkeep : ∀ j, MeasurableSet[ℱ j] {ω|keep j ω})
    (hR : ∀ t ω, ∀ x : Vec d,‖WithLp.toLp 2 (R t ω *ᵥx)‖^2≤K^2/(L ω+t)^2*‖WithLp.toLp 2 x‖^2)
    (w : ℕ → Ω → ℝ) (hw : ∀ j, StronglyMeasurable[ℱ (j+1)] (w j)) (hw2 : ∀ j, MemLp (w j) 2 μ)
    (hmean : ∀ j, μ[w j|ℱ j]=ᵐ[μ] fun _=>0) (v : ℝ) (hv : 0≤v)
    (hvar : ∀ j, μ[(fun ω=>w j ω*w j ω)|ℱ j]=ᵐ[μ] fun _=>v) (i : Fin a) (t : ℕ) :
    Integrable (fun ω=>(retainedScore R rows H D C keep w t ω i)^2) μ ∧
    μ[(fun ω=>(retainedScore R rows H D C keep w t ω i)^2)|ℱ 0]≤ᵐ[μ]
      fun ω=>v*K^2*C*(D ω+Real.log (1+(t:ℝ)/H ω))/(L ω+t)^2 := by
  let coeff:=retainedCoefficient R rows H D C keep i t
  let B:Ω→ℝ:=fun ω=>K^2*C*(D ω+Real.log (1+(t:ℝ)/H ω))/(L ω+t)^2
  have ha (j : ℕ) : StronglyMeasurable[ℱ j] (coeff j):=
    retained_coefficient_predictable ℱ R hRm rows hrows H D C hHm hDm keep hkeep i t j
  have hab (j : ℕ) : ∀ ω, ‖coeff j ω‖≤Real.sqrt (K^2*C*(Z+t)):=
    retained_coefficient_uniform_bound R rows L H D C K Z hL hH hD hC hZ hDZ keep hR i t j
  have ha2 (j : ℕ) : MemLp (coeff j) 2 μ:=
    MemLp.of_bound ((ha j).mono (ℱ.le j)).aestronglyMeasurable _ (Eventually.of_forall (hab j))
  have hp2 (j : ℕ) : MemLp (fun ω=>coeff j ω*w j ω) 2 μ:=
    AuxiliaryScore.predictable_noise_product_L2 (ℱ j) μ (ℱ.le j) (coeff j) (w j)
      (ha j).measurable ((hw j).mono (ℱ.le (j+1))).measurable (ha2 j) (hw2 j) v
      (by simpa only [pow_two] using hvar j)
  have hs2 : MemLp (fun ω=>∑j∈Finset.range t,coeff j ω*w j ω) 2 μ:=
    memLp_finset_sum _ (fun j _=>hp2 j)
  have hAint:Integrable (fun ω=>∑j∈Finset.range t,(coeff j ω)^2) μ:=
    integrable_finset_sum _ (fun j _=>(ha2 j).integrable_sq)
  have hBm:Measurable[ℱ 0] B:=by
    letI : MeasurableSpace Ω:=ℱ 0
    dsimp only [B]
    fun_prop
  have hB0 (ω : Ω) : 0≤B ω:=by
    have hh:0<H ω:=by linarith [hL ω,hH ω]
    have hl:0≤Real.log (1+(t:ℝ)/H ω):=Real.log_nonneg
      (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg t) hh.le))
    have hd:=hD ω
    dsimp only [B]
    positivity
  have hBbound (ω : Ω) : B ω≤K^2*C*(Z+t):=by
    have h:=mul_le_mul_of_nonneg_left
      (logarithmic_ratio_uniform (L ω) (H ω) (D ω) Z t (hL ω) (hH ω) hZ (hDZ ω))
      (mul_nonneg (sq_nonneg K) hC)
    dsimp only [B]
    convert h using 1 <;> ring
  have hBint:Integrable B μ:=
    (MemLp.of_bound (p:=1) ((hBm.mono (ℱ.le 0) le_rfl).stronglyMeasurable).aestronglyMeasurable
      (K^2*C*(Z+t)) (Eventually.of_forall (fun ω=>by rw [Real.norm_of_nonneg (hB0 ω)];exact hBbound ω))).integrable (by norm_num)
  have hmono:=condExp_mono hAint hBint (Eventually.of_forall
    (retained_coefficient_energy R rows L H D C K hL hH hD hC keep hR i t)) (m:=ℱ 0)
  have hBknown:μ[B|ℱ 0]=B:=condExp_of_stronglyMeasurable (ℱ.le 0) hBm.stronglyMeasurable hBint
  rw [hBknown] at hmono
  have hiso:=AuxiliaryScore.predictable_square_isometry μ ℱ coeff w ha ha2 hw hw2 hmean v hvar t
  have he:(fun ω=>(retainedScore R rows H D C keep w t ω i)^2)=
      (fun ω=>(∑j∈Finset.range t,coeff j ω*w j ω)^2):=by
    funext ω
    rw [retained_score_projection]
  rw [he]
  refine ⟨hs2.integrable_sq,?_⟩
  filter_upwards [hiso,hmono] with ω hi hm
  rw [hi]
  have h:=mul_le_mul_of_nonneg_left hm hv
  convert h using 1 <;> dsimp only [B] <;> ring


theorem retained_coordinate_series {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) {d a : ℕ}
    (R : ℕ → Ω → Matrix (Fin a) (Fin d) ℝ) (hRm : ∀ t i k, Measurable[ℱ 0] (fun ω=>R t ω i k))
    (rows : ℕ → Ω → Vec d) (hrows : ∀ j, Measurable[ℱ j] (rows j))
    (L H D : Ω → ℝ) (hLm : Measurable[ℱ 0] L) (hHm : Measurable[ℱ 0] H) (hDm : Measurable[ℱ 0] D)
    (C K Z : ℝ) (hL : ∀ ω, 1≤L ω) (hH : ∀ ω, L ω≤H ω) (hD : ∀ ω, 0≤D ω)
    (hC : 0≤C) (hZ : 0≤Z) (hDZ : ∀ ω, D ω≤Z*L ω)
    (keep : ℕ → Ω → Prop) (hkeep : ∀ j, MeasurableSet[ℱ j] {ω|keep j ω})
    (hR : ∀ t ω, ∀ x : Vec d,‖WithLp.toLp 2 (R t ω *ᵥx)‖^2≤K^2/(L ω+t)^2*‖WithLp.toLp 2 x‖^2)
    (w : ℕ → Ω → ℝ) (hw : ∀ j, StronglyMeasurable[ℱ (j+1)] (w j)) (hw2 : ∀ j, MemLp (w j) 2 μ)
    (hmean : ∀ j, μ[w j|ℱ j]=ᵐ[μ] fun _=>0) (v : ℝ) (hv : 0≤v)
    (hvar : ∀ j, μ[(fun ω=>w j ω*w j ω)|ℱ j]=ᵐ[μ] fun _=>v) (i : Fin a) :
    (∀ᵐω∂μ,Summable (fun t=>(retainedScore R rows H D C keep w t ω i)^2)) ∧
    Integrable (fun ω=>∑'t,(retainedScore R rows H D C keep w t ω i)^2) μ ∧
    μ[(fun ω=>∑'t,(retainedScore R rows H D C keep w t ω i)^2)|ℱ 0]≤ᵐ[μ]
      fun ω=>2*v*K^2*C*(D ω+1)/L ω := by
  let f:ℕ→Ω→ℝ:=fun t ω=>(retainedScore R rows H D C keep w t ω i)^2
  let b:ℕ→Ω→ℝ:=fun t ω=>v*K^2*C*(D ω+Real.log (1+(t:ℝ)/H ω))/(L ω+t)^2
  have hfixed (t : ℕ):=retained_coordinate_conditional_square μ ℱ R hRm rows hrows L H D hLm hHm hDm
    C K Z hL hH hD hC hZ hDZ keep hkeep hR w hw hw2 hmean v hv hvar i t
  have hf (t : ℕ):Integrable (f t) μ:=(hfixed t).1
  have hfn (t : ℕ):0≤ᵐ[μ] f t:=Eventually.of_forall (fun _=>sq_nonneg _)
  have hbm (t : ℕ):Measurable (b t):=by
    have hm:Measurable[ℱ 0] (b t):=by
      letI : MeasurableSpace Ω:=ℱ 0
      dsimp only [b]
      fun_prop
    exact hm.mono (ℱ.le 0) le_rfl
  have hbn (t : ℕ) (ω : Ω):0≤b t ω:=by
    have hh:0<H ω:=by linarith [hL ω,hH ω]
    have hl:0≤Real.log (1+(t:ℝ)/H ω):=Real.log_nonneg
      (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg t) hh.le))
    have hd:=hD ω
    dsimp only [b]
    positivity
  have hbdom (t : ℕ) (ω : Ω):b t ω≤v*K^2*C*(Z+t):=by
    have hh:=mul_le_mul_of_nonneg_left
      (logarithmic_ratio_uniform (L ω) (H ω) (D ω) Z t (hL ω) (hH ω) hZ (hDZ ω))
      (show 0≤v*K^2*C by positivity)
    convert hh using 1 <;> dsimp only [b] <;> ring
  have hbi (t : ℕ):Integrable (b t) μ:=
    (MemLp.of_bound (p:=1) (hbm t).stronglyMeasurable.aestronglyMeasurable (v*K^2*C*(Z+t))
      (Eventually.of_forall (fun ω=>by rw [Real.norm_of_nonneg (hbn t ω)];exact hbdom t ω))).integrable (by norm_num)
  have hbs (ω : Ω):Summable (fun t=>b t ω):=by
    have hh:=((cross_series_bound (L ω) (H ω) (D ω) (hL ω) (hH ω) (hD ω)).1).mul_left (v*K^2*C)
    convert hh using 1
    funext t
    dsimp only [b]
    ring
  have hsum (ω : Ω):(∑'t,b t ω)≤2*v*K^2*C*(D ω+1)/L ω:=by
    have hh:=mul_le_mul_of_nonneg_left
      (cross_series_bound (L ω) (H ω) (D ω) (hL ω) (hH ω) (hD ω)).2
      (show 0≤v*K^2*C by positivity)
    have he:(fun t=>b t ω)=(fun t : ℕ=>(v*K^2*C)*((D ω+Real.log (1+(t:ℝ)/H ω))/(L ω+t)^2)):=by
      funext t
      dsimp only [b]
      ring
    rw [he,tsum_mul_left]
    convert hh using 1 <;> ring
  have hsumdom (ω : Ω):(∑'t,b t ω)≤2*v*K^2*C*(Z+1):=by
    have hratio:(D ω+1)/L ω≤Z+1:=by
      apply (div_le_iff₀ (by linarith [hL ω]:0<L ω)).mpr
      nlinarith [hDZ ω,hL ω]
    have hh:=mul_le_mul_of_nonneg_left hratio (show 0≤2*v*K^2*C by positivity)
    exact (hsum ω).trans (by convert hh using 1 <;> ring)
  have hbsmeas:AEStronglyMeasurable (fun ω=>∑'t,b t ω) μ:=by
    apply aestronglyMeasurable_of_tendsto_ae (Filter.atTop:Filter ℕ)
      (fun N=>Finset.aestronglyMeasurable_fun_sum (Finset.range N) (fun t _=>(hbi t).1))
    exact Eventually.of_forall (fun ω=>(hbs ω).hasSum.tendsto_sum_nat)
  have hbsint:Integrable (fun ω=>∑'t,b t ω) μ:=
    (MemLp.of_bound (p:=1) hbsmeas (2*v*K^2*C*(Z+1)) (Eventually.of_forall (fun ω=>by
      rw [Real.norm_of_nonneg (tsum_nonneg (fun t=>hbn t ω))]
      exact hsumdom ω))).integrable (by norm_num)
  have hce (t : ℕ):μ[f t|ℱ 0]≤ᵐ[μ] b t:=(hfixed t).2
  have hdom:=conditional_series_domination (ℱ 0) μ (ℱ.le 0) f b hf hfn hbi
    (fun t=>Eventually.of_forall (hbn t)) (Eventually.of_forall hbs) hbsint hce
  have hIb:=nonnegative_series_integrals_summable μ b hbi
    (fun t=>Eventually.of_forall (hbn t)) (Eventually.of_forall hbs) hbsint
  have hIf:Summable (fun t=>∫ω,f t ω ∂μ):=by
    apply Summable.of_nonneg_of_le (fun t=>integral_nonneg_of_ae (hfn t)) _ hIb
    intro t
    rw [←integral_condExp (ℱ.le 0)]
    exact integral_mono_ae integrable_condExp (hbi t) (hce t)
  have hIfnorm:Summable (fun t=>∫ω,‖f t ω‖ ∂μ):=by
    have he (t : ℕ):(fun ω=>‖f t ω‖)=f t:=by
      funext ω
      exact Real.norm_of_nonneg (sq_nonneg _)
    simpa only [he] using hIf
  refine ⟨(summable_integral_norm_series μ f hf hIfnorm).1,hdom.1,?_⟩
  filter_upwards [hdom.2] with ω hω
  exact hω.trans (hsum ω)


theorem retained_score_series {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) {d a : ℕ}
    (R : ℕ → Ω → Matrix (Fin a) (Fin d) ℝ) (hRm : ∀ t i k, Measurable[ℱ 0] (fun ω=>R t ω i k))
    (rows : ℕ → Ω → Vec d) (hrows : ∀ j, Measurable[ℱ j] (rows j))
    (L H D : Ω → ℝ) (hLm : Measurable[ℱ 0] L) (hHm : Measurable[ℱ 0] H) (hDm : Measurable[ℱ 0] D)
    (C K Z : ℝ) (hL : ∀ ω, 1≤L ω) (hH : ∀ ω, L ω≤H ω) (hD : ∀ ω, 0≤D ω)
    (hC : 0≤C) (hZ : 0≤Z) (hDZ : ∀ ω, D ω≤Z*L ω)
    (keep : ℕ → Ω → Prop) (hkeep : ∀ j, MeasurableSet[ℱ j] {ω|keep j ω})
    (hR : ∀ t ω, ∀ x : Vec d,‖WithLp.toLp 2 (R t ω *ᵥx)‖^2≤K^2/(L ω+t)^2*‖WithLp.toLp 2 x‖^2)
    (w : ℕ → Ω → ℝ) (hw : ∀ j, StronglyMeasurable[ℱ (j+1)] (w j)) (hw2 : ∀ j, MemLp (w j) 2 μ)
    (hmean : ∀ j, μ[w j|ℱ j]=ᵐ[μ] fun _=>0) (v : ℝ) (hv : 0≤v)
    (hvar : ∀ j, μ[(fun ω=>w j ω*w j ω)|ℱ j]=ᵐ[μ] fun _=>v) :
    (∀ᵐω∂μ,Summable (fun t=>‖WithLp.toLp 2 (retainedScore R rows H D C keep w t ω)‖^2)) ∧
    Integrable (fun ω=>∑'t,‖WithLp.toLp 2 (retainedScore R rows H D C keep w t ω)‖^2) μ ∧
    μ[(fun ω=>∑'t,‖WithLp.toLp 2 (retainedScore R rows H D C keep w t ω)‖^2)|ℱ 0]≤ᵐ[μ]
      fun ω=>2*v*(a:ℝ)*K^2*C*(D ω+1)/L ω := by
  let f:Fin a→ℕ→Ω→ℝ:=fun i t ω=>(retainedScore R rows H D C keep w t ω i)^2
  let g:ℕ→Ω→ℝ:=fun t ω=>‖WithLp.toLp 2 (retainedScore R rows H D C keep w t ω)‖^2
  have hc (i : Fin a):=retained_coordinate_series μ ℱ R hRm rows hrows L H D hLm hHm hDm
    C K Z hL hH hD hC hZ hDZ keep hkeep hR w hw hw2 hmean v hv hvar i
  have hall:∀ᵐω∂μ,∀ i, Summable (fun t=>f i t ω):=ae_all_iff.mpr (fun i=>(hc i).1)
  have hsum (t : ℕ) (ω : Ω):∑i,f i t ω=g t ω:=by
    dsimp only [f,g]
    rw [←Paper002.coordinate_square_euclidean]
    rfl
  have he:(fun ω=>∑i,∑'t,f i t ω)=ᵐ[μ] fun ω=>∑'t,g t ω:=by
    filter_upwards [hall] with ω hω
    rw [←Summable.tsum_finsetSum (fun i _=>hω i)]
    simp only [hsum]
  have hi:Integrable (fun ω=>∑i,∑'t,f i t ω) μ:=integrable_finset_sum _ (fun i _=>(hc i).2.1)
  have hig:Integrable (fun ω=>∑'t,g t ω) μ:=hi.congr he
  have hs:=condExp_finset_sum (μ:=μ) (s:=Finset.univ) (fun i _=>(hc i).2.1) (ℱ 0)
  have hsfun:(∑i,fun ω=>∑'t,f i t ω)=(fun ω=>∑i,∑'t,f i t ω):=by funext ω;simp only [Finset.sum_apply]
  rw [hsfun] at hs
  have hce:=condExp_congr_ae (μ:=μ) (m:=ℱ 0) he
  have hbounds:=ae_all_iff.mpr (fun i=>(hc i).2.2)
  refine ⟨?_,hig,?_⟩
  · filter_upwards [hall] with ω hω
    have h:=summable_sum (s:=Finset.univ) (fun i _=>hω i)
    simpa only [hsum] using h
  · filter_upwards [hs,hce,hbounds] with ω hs he hb
    rw [←he,hs]
    simp only [Finset.sum_apply]
    calc _≤∑_i : Fin a,2*v*K^2*C*(D ω+1)/L ω:=Finset.sum_le_sum (fun i _=>hb i)
         _=_:=by simp;ring



theorem retained_score_agrees {Ω : Type*} {d a : ℕ}
    (R : ℕ → Ω → Matrix (Fin a) (Fin d) ℝ) (rows : ℕ → Ω → Vec d)
    (H D : Ω → ℝ) (C : ℝ) (keep : ℕ → Ω → Prop) (w : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) (hkeep : ∀ j < t, keep j ω)
    (hbudget : ∀ j < t, (∑k∈Finset.range (j+1),‖WithLp.toLp 2 (rows k ω)‖^2)≤
      C*(D ω+Real.log (1+((j+1:ℕ):ℝ)/H ω))) :
    retainedScore R rows H D C keep w t ω=R t ω *ᵥ(∑j∈Finset.range t,w j ω • rows j ω) := by
  unfold retainedScore
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjt:j<t:=Finset.mem_range.mp hj
  have he:=retained_row_agrees rows (logarithmicBudget H D C) keep ω j
    (fun k hk=>hkeep k (hk.trans_lt hjt)) (fun k hk=>hbudget k (hk.trans_lt hjt))
  rw [he]

end GramCov.ScoreComparison
