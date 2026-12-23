import LegacyPaper002.CompanionStability
import LegacyPaper002.ClosedLoop
import Mathlib.Tactic.Positivity
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace GramCov.GrowthState
open Real Matrix Paper002 Paper002.Moment
open scoped BigOperators

noncomputable def weightedHistory {p : ℕ} (x : Vec p) : ℝ :=
  ∑ i : Fin p,(1/2:ℝ)^i.val*|x i|

noncomputable def historyNext {p : ℕ} (x : Vec p) (y : ℝ) : Vec p :=
  fun i => if h : i.val=0 then y else x ⟨i.val-1,by omega⟩

theorem weighted_history_nonnegative {p : ℕ} (x : Vec p) : 0≤weightedHistory x := by
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (abs_nonneg _))

theorem weighted_history_sum {p : ℕ} (x : Vec (p+1)) :
    weightedHistory x=|x 0|+(1/2:ℝ)*weightedHistory (Fin.tail x) := by
  simp only [weightedHistory,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,
    Fin.val_succ,pow_succ,Fin.tail,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem weighted_history_prefix {p : ℕ} (x : Vec (p+1)) :
    weightedHistory (Fin.init x)≤weightedHistory x := by
  unfold weightedHistory
  rw [Fin.sum_univ_castSucc]
  change (∑ i : Fin p,(1/2:ℝ)^i.val*|x i.castSucc|)≤
    (∑ i : Fin p,(1/2:ℝ)^i.val*|x i.castSucc|)+(1/2:ℝ)^p*|x (Fin.last p)|
  exact le_add_of_nonneg_right (by positivity)

theorem weighted_history_next {p : ℕ} (x : Vec p) (y : ℝ) :
    weightedHistory (historyNext x y)≤(1/2:ℝ)*weightedHistory x+|y| := by
  cases p with
  | zero => simp [weightedHistory]
  | succ p =>
    have he : historyNext x y=Fin.cons y (Fin.init x) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [historyNext]
      · simp [historyNext,Fin.init]
        rfl
    rw [he,weighted_history_sum]
    simp only [Fin.cons_zero,Fin.tail_cons]
    linarith [weighted_history_prefix x]

theorem coordinate_abs_weighted_history {p : ℕ} (x : Vec p) :
    coordinateAbs x≤(2:ℝ)^p*weightedHistory x := by
  unfold coordinateAbs weightedHistory
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hp : (1:ℝ)≤(2:ℝ)^p*(1/2:ℝ)^i.val := by
    have hpow : (2:ℝ)^i.val≤(2:ℝ)^p := pow_le_pow_right₀ (by norm_num) i.isLt.le
    have hpos : 0<(2:ℝ)^i.val := by positivity
    have he : (1/2:ℝ)^i.val=((2:ℝ)^i.val)⁻¹ := by simp only [one_div,inv_pow]
    rw [he]
    exact (le_mul_inv_iff₀ hpos).2 (by simpa only [one_mul] using hpow)
  nlinarith [mul_le_mul_of_nonneg_right hp (abs_nonneg (x i))]

theorem history_next_coordinates {p q : ℕ} (truth : Vec (p+(q+1)))
    (s : ClosedState p q) (r w : ℝ) :
    (fun i : Fin p => (closedStep p q truth s r w).2.1 i)=
      historyNext (fun i : Fin p => s.2.1 i) (closedPhi p q s r ⬝ᵥtruth+w) ∧
    (fun i : Fin (q+1) => (closedStep p q truth s r w).2.2 i)=
      Fin.cons (closedInput p q s r) (Fin.init (fun i : Fin (q+1) => s.2.2 i)) := by
  constructor
  · ext i
    dsimp only [closedStep,Paper002.pushHistory,historyNext]
    cases hi : i.val with
    | zero => simp [hi]
    | succ n => simp [hi]
  · ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem input_next_affine {q : ℕ} (b x : Vec (q+1)) (f : ℝ) :
    inputNext b f x=inputCompanion b x+(f/b 0) • (Pi.single 0 (1:ℝ):Vec (q+1)) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [inputNext,inputCompanion]
    ring
  · simp [inputNext,inputCompanion,Fin.cons_succ]

end GramCov.GrowthState

namespace GramCov.GrowthState
open Real Matrix Paper002 Paper002.Moment
open scoped BigOperators

theorem abs_dot_le_coordinates {p : ℕ} (a x : Vec p) :
    |a ⬝ᵥx|≤coordinateAbs a*coordinateAbs x := by
  unfold dotProduct coordinateAbs
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)) (abs_nonneg _)

theorem abs_dot_le_weighted_history {p : ℕ} (a x : Vec p) :
    |a ⬝ᵥx|≤(coordinateAbs a*(2:ℝ)^p)*weightedHistory x := by
  have h := mul_le_mul_of_nonneg_left (coordinate_abs_weighted_history x)
    (show 0≤coordinateAbs a from Finset.sum_nonneg (fun i _ => abs_nonneg _))
  exact (abs_dot_le_coordinates a x).trans (by simpa only [mul_assoc] using h)

noncomputable def plantStateSize {p q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0)
    (M : ℝ) (y : Vec p) (x : Vec (q+1)) : ℝ := companionNorm b hB x+M*weightedHistory y

theorem stable_plant_state_contraction {p q : ℕ} (a : Vec p) (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0) :
    ∃ M D ρ : ℝ,1≤M ∧ 0<D ∧ 0<ρ ∧ ρ<1 ∧
      ∀ (y : Vec p) (x : Vec (q+1)) (e r w : ℝ),
        plantStateSize b hB M (historyNext y (e+r+w)) (inputNext b (e+r+a ⬝ᵥy) x)≤
          ρ*plantStateSize b hB M y x+D*(|e|+|r|+|w|) := by
  obtain ⟨C,κ,hC,hκ,hκ1,hlower,hupper,hcontract⟩ := companion_strict_norm b hB
  let U : ℝ := companionNorm b hB (Pi.single 0 (1:ℝ):Vec (q+1))/|b 0|
  let A : ℝ := coordinateAbs a*(2:ℝ)^p
  let M : ℝ := 4*U*A+1
  let D : ℝ := U+M+1
  let ρ : ℝ := max κ (3/4)
  have hU : 0≤U := div_nonneg (apply_nonneg _ _) (abs_nonneg _)
  have hA : 0≤A := mul_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg _)) (by positivity)
  have hM : 1≤M := by dsimp only [M];nlinarith
  have hM0 : 0≤M := zero_le_one.trans hM
  have hD : 0<D := by dsimp only [D];linarith
  have hρ : 0<ρ := lt_max_of_lt_left hκ
  have hρ1 : ρ<1 := max_lt hκ1 (by norm_num)
  refine ⟨M,D,ρ,hM,hD,hρ,hρ1,?_⟩
  intro y x e r w
  have hy : 0≤weightedHistory y := weighted_history_nonnegative y
  have hx : 0≤companionNorm b hB x := apply_nonneg _ _
  have hinput : companionNorm b hB (inputNext b (e+r+a ⬝ᵥy) x)≤
      κ*companionNorm b hB x+U*(|e|+|r|+A*weightedHistory y) := by
    rw [input_next_affine]
    have hh : companionNorm b hB (inputCompanion b x+((e+r+a ⬝ᵥy)/b 0) •
        (Pi.single 0 (1:ℝ):Vec (q+1)))≤κ*companionNorm b hB x+
        companionNorm b hB (((e+r+a ⬝ᵥy)/b 0) • (Pi.single 0 (1:ℝ):Vec (q+1))) :=
      (map_add_le_add (companionNorm b hB) _ _).trans (add_le_add (hcontract x) (le_refl _))
    rw [map_smul_eq_mul,Real.norm_eq_abs,abs_div] at hh
    have hdot := abs_dot_le_weighted_history a y
    have habs : |e+r+a ⬝ᵥy|≤|e|+|r|+A*weightedHistory y :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _)) hdot)
    have hmul := mul_le_mul_of_nonneg_left habs hU
    dsimp only [U] at hh hmul ⊢
    have heq : abs (e+r+a ⬝ᵥy) / abs (b 0) * companionNorm b hB (Pi.single 0 (1:ℝ):Vec (q+1))=
        (companionNorm b hB (Pi.single 0 (1:ℝ):Vec (q+1)) / abs (b 0)) * abs (e+r+a ⬝ᵥy) := by ring
    rw [heq] at hh
    exact hh.trans (add_le_add_left hmul _)
  have houtput := weighted_history_next y (e+r+w)
  have habs : |e+r+w|≤|e|+|r|+|w| :=
    (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
  have hscaled := mul_le_mul_of_nonneg_left (houtput.trans (add_le_add_left habs _)) hM0
  have hk : κ≤ρ := le_max_left _ _
  have ht : (3/4:ℝ)≤ρ := le_max_right _ _
  have hcx := mul_le_mul_of_nonneg_right hk hx
  have hcy := mul_le_mul_of_nonneg_right ht (mul_nonneg hM0 hy)
  have hMA : U*A≤M/4 := by dsimp only [M];linarith
  have hMAy := mul_le_mul_of_nonneg_right hMA hy
  have hnoise : 0≤|e|+|r|+|w| := by positivity
  dsimp only [plantStateSize,D] at *
  nlinarith [mul_nonneg hU (abs_nonneg w)]

end GramCov.GrowthState
namespace GramCov.GrowthState
open Real Matrix Paper002 Paper002.Moment
open scoped BigOperators

theorem plant_state_size_nonnegative {p q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0)
    (M : ℝ) (hM : 0≤M) (y : Vec p) (x : Vec (q+1)) :
    0≤plantStateSize b hB M y x :=
  add_nonneg (apply_nonneg _ _) (mul_nonneg hM (weighted_history_nonnegative _))

theorem coordinate_abs_prefix {q : ℕ} (x : Vec (q+1)) : coordinateAbs (Fin.init x)≤coordinateAbs x := by
  unfold coordinateAbs
  rw [Fin.sum_univ_castSucc]
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem physical_history_state_bound {p q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0)
    (M : ℝ) (hM : 1≤M) (y : Vec p) (x : Vec (q+1)) :
    ‖WithLp.toLp 2 (Fin.append y (Fin.init x))‖^2≤((2:ℝ)^p)^2*(plantStateSize b hB M y x)^2 := by
  have hcoord : coordinateAbs (Fin.append y (Fin.init x))=coordinateAbs y+coordinateAbs (Fin.init x) := by
    simp only [coordinateAbs,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
  have hs := (euclidean_norm_le_coordinate_abs (Fin.append y (Fin.init x)))
  rw [hcoord] at hs
  have hy := coordinate_abs_weighted_history y
  have hx := (coordinate_abs_prefix x).trans (companion_norm_lower b hB x)
  have hp : (1:ℝ)≤(2:ℝ)^p := one_le_pow₀ (by norm_num)
  have hM0 : 0≤M := zero_le_one.trans hM
  have hnonneg := plant_state_size_nonnegative b hB M hM0 y x
  have h0 := weighted_history_nonnegative y
  have h1 : 0≤companionNorm b hB x := apply_nonneg _ _
  have hMbound := mul_le_mul_of_nonneg_right hM h0
  have hpowbound := mul_le_mul_of_nonneg_right hp h1
  have hbound : ‖WithLp.toLp 2 (Fin.append y (Fin.init x))‖≤(2:ℝ)^p*plantStateSize b hB M y x := by
    dsimp only [plantStateSize]
    nlinarith
  have hsq := mul_self_le_mul_self (norm_nonneg _) hbound
  convert hsq using 1 <;> ring

theorem scalar_contraction_square (ρ D x z f : ℝ) (hρ : 0<ρ) (hρ1 : ρ<1)
    (hD : 0<D) (hx : 0≤x) (hz : 0≤z) (hf : 0≤f) (hbound : z≤ρ*x+D*f) :
    z^2≤ρ*x^2+(D^2/(1-ρ))*f^2 := by
  have hg : 0<1-ρ := by linarith
  have hs := mul_self_le_mul_self hz hbound
  have he : (1-ρ)*(D^2/(1-ρ))=D^2 := by field_simp
  have hpos := mul_nonneg hρ.le (sq_nonneg ((1-ρ)*x-D*f))
  have hsq : (ρ*x+D*f)^2≤ρ*x^2+(D^2/(1-ρ))*f^2 := by
    apply (mul_le_mul_left hg).mp
    nlinarith only [he,hpos]
  have hs' : z^2≤(ρ*x+D*f)^2 := by simpa only [pow_two] using hs
  exact hs'.trans hsq

theorem three_absolute_squares (e r w : ℝ) : (|e|+|r|+|w|)^2≤3*(e^2+r^2+w^2) := by
  nlinarith [sq_nonneg (|e|-|r|),sq_nonneg (|e|-|w|),sq_nonneg (|r|-|w|),
    sq_abs e,sq_abs r,sq_abs w]

theorem stable_plant_state_energy {p q : ℕ} (a : Vec p) (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0) :
    ∃ M C ρ : ℝ,1≤M ∧ 0<C ∧ 0<ρ ∧ ρ<1 ∧
      ∀ (y : Vec p) (x : Vec (q+1)) (e r w : ℝ),
        (plantStateSize b hB M (historyNext y (e+r+w)) (inputNext b (e+r+a ⬝ᵥy) x))^2≤
          ρ*(plantStateSize b hB M y x)^2+C*(e^2+r^2+w^2) := by
  obtain ⟨M,D,ρ,hM,hD,hρ,hρ1,hbound⟩ := stable_plant_state_contraction a b hB
  let C : ℝ := 3*(D^2/(1-ρ))
  have hg : 0<1-ρ := by linarith
  have hC : 0<C := by dsimp only [C];positivity
  refine ⟨M,C,ρ,hM,hC,hρ,hρ1,?_⟩
  intro y x e r w
  have h := scalar_contraction_square ρ D _ _ (|e|+|r|+|w|) hρ hρ1 hD
    (plant_state_size_nonnegative b hB M (zero_le_one.trans hM) y x)
    (plant_state_size_nonnegative b hB M (zero_le_one.trans hM) _ _) (by positivity) (hbound y x e r w)
  have hh := mul_le_mul_of_nonneg_left (three_absolute_squares e r w) (show 0≤D^2/(1-ρ) by positivity)
  dsimp only [C]
  nlinarith only [h,hh]

noncomputable def trueInputCoefficients (p q : ℕ) (truth : Vec (p+(q+1))) : Vec (q+1) :=
  fun i => truth (Fin.natAdd p i)
noncomputable def trueOutputCoefficients (p q : ℕ) (truth : Vec (p+(q+1))) : Vec p :=
  fun i => -truth (Fin.castAdd (q+1) i)

theorem trueplant_history_one_step (p q : ℕ) (truth : Vec (p+(q+1)))
    (hb : trueInputCoefficients p q truth 0≠0) (s : ClosedState p q) (r w : ℝ) :
    (fun i : Fin p => (closedStep p q truth s r w).2.1 i)=
      historyNext (fun i : Fin p => s.2.1 i) ((closedPhi p q s r ⬝ᵥtruth-r)+r+w) ∧
    (fun i : Fin (q+1) => (closedStep p q truth s r w).2.2 i)=
      inputNext (trueInputCoefficients p q truth)
        ((closedPhi p q s r ⬝ᵥtruth-r)+r+
          trueOutputCoefficients p q truth ⬝ᵥ(fun i : Fin p => s.2.1 i))
        (fun i : Fin (q+1) => s.2.2 i) := by
  have hh := history_next_coordinates truth s r w
  refine ⟨by simpa only [sub_add_cancel] using hh.1,?_⟩
  rw [hh.2]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change closedInput p q s r=(_-_) / _
    apply (eq_div_iff hb).mpr
    have hp := closed_regressor_dot p q s (closedInput p q s r) truth
    have ho : trueOutputCoefficients p q truth ⬝ᵥ(fun i : Fin p => s.2.1 i)=
        -(∑ i : Fin p,s.2.1 i*truth (Fin.castAdd (q+1) i)) := by
      simp [trueOutputCoefficients,dotProduct,mul_comm]
    have hu : Fin.tail (trueInputCoefficients p q truth) ⬝ᵥFin.init (fun i : Fin (q+1) => s.2.2 i)=
        ∑ j : Fin q,s.2.2 j*truth (Fin.natAdd p j.succ) := by
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Fin.tail,Fin.init,trueInputCoefficients,Fin.coe_castSucc]
      ring
    rw [ho,hu]
    change _*truth (Fin.natAdd p 0)=_
    dsimp only [closedPhi]
    linarith
  · rfl

end GramCov.GrowthState

namespace GramCov.GrowthState
open Real Matrix Paper002 Paper002.Moment
open scoped BigOperators

noncomputable def physicalHistory (p q : ℕ) (s : ClosedState p q) : Vec (p+q) :=
  Fin.append (fun i : Fin p => s.2.1 i) (fun j : Fin q => s.2.2 j)

noncomputable def trueplantStateEnergy (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (M : ℝ) (s : ClosedState p q) : ℝ :=
  (plantStateSize (trueInputCoefficients p q truth) hB M
    (fun i : Fin p => s.2.1 i) (fun i : Fin (q+1) => s.2.2 i))^2

theorem trueplant_energy_nonnegative (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (M : ℝ) (s : ClosedState p q) : 0≤trueplantStateEnergy p q truth hB M s := sq_nonneg _

theorem trueplant_energy_exists (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0) :
    ∃ M C ρ : ℝ,1≤M ∧ 0<C ∧ 0<ρ ∧ ρ<1 ∧
      (∀ (s : ClosedState p q),‖WithLp.toLp 2 (physicalHistory p q s)‖^2≤
        ((2:ℝ)^p)^2*trueplantStateEnergy p q truth hB M s) ∧
      ∀ (s : ClosedState p q) (r w : ℝ),
        trueplantStateEnergy p q truth hB M (closedStep p q truth s r w)≤
          ρ*trueplantStateEnergy p q truth hB M s+
            C*((closedPhi p q s r ⬝ᵥtruth-r)^2+r^2+w^2) := by
  obtain ⟨M,C,ρ,hM,hC,hρ,hρ1,hbound⟩ := stable_plant_state_energy
    (trueOutputCoefficients p q truth) (trueInputCoefficients p q truth) hB
  have hb : trueInputCoefficients p q truth 0≠0 := by
    have hz := hB 0 (by simp)
    simpa [← Polynomial.coeff_zero_eq_eval_zero] using hz
  refine ⟨M,C,ρ,hM,hC,hρ,hρ1,?_,?_⟩
  · intro s
    exact physical_history_state_bound (p := p) (q := q) (trueInputCoefficients p q truth) hB M hM
      (fun i : Fin p => s.2.1 i) (fun i : Fin (q+1) => s.2.2 i)
  · intro s r w
    have hs := trueplant_history_one_step p q truth hb s r w
    have h := hbound (fun i : Fin p => s.2.1 i) (fun i : Fin (q+1) => s.2.2 i)
      (closedPhi p q s r ⬝ᵥtruth-r) r w
    rw [← hs.1,← hs.2] at h
    exact h

theorem trueplant_closed_run_energy (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0) :
    ∃ M C ρ : ℝ,1≤M ∧ 0<C ∧ 0<ρ ∧ ρ<1 ∧
      ∀ (s₀ : ClosedState p q) (r w : ℕ → ℝ),
        (∀ n,0≤trueplantStateEnergy p q truth hB M (closedRun p q truth s₀ r w n)) ∧
        (∀ n,‖WithLp.toLp 2 (physicalHistory p q (closedRun p q truth s₀ r w n))‖^2≤
          ((2:ℝ)^p)^2*trueplantStateEnergy p q truth hB M (closedRun p q truth s₀ r w n)) ∧
        ∀ n,trueplantStateEnergy p q truth hB M (closedRun p q truth s₀ r w (n+1))≤
          ρ*trueplantStateEnergy p q truth hB M (closedRun p q truth s₀ r w n)+
            C*((closedResidual p q truth s₀ r w n)^2+(r n)^2+(w n)^2) := by
  obtain ⟨M,C,ρ,hM,hC,hρ,hρ1,hlow,hstep⟩ := trueplant_energy_exists p q truth hB
  refine ⟨M,C,ρ,hM,hC,hρ,hρ1,?_⟩
  intro s₀ r w
  exact ⟨fun n => trueplant_energy_nonnegative p q truth hB M _,
    fun n => hlow _,fun n => hstep _ (r n) (w n)⟩

end GramCov.GrowthState
