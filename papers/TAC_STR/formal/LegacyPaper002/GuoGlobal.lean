import LegacyPaper002.FirGuoApplication
import LegacyPaper002.GuoRegularizedStatement

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ENNReal ProbabilityTheory Topology MatrixOrder
namespace Paper002.Moment.GuoGlobal
open FirStoppedScore
universe u

theorem information_upper_identity {d : ℕ} (A : Mat d) (φ : ℕ → Vec d) (n : ℕ) (x : Vec d) :
    x ⬝ᵥ (information A φ n *ᵥ x) ≤
      max 1 (matrixAbsSum A)*(x ⬝ᵥ (information 1 φ n *ᵥ x)) := by
  have ha := quadratic_coordinate_bound A x
  have hx : 0 ≤ coordinateSquare x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : 0 ≤ ∑ j ∈ Finset.range n, (φ j ⬝ᵥ x)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc := le_max_left (1:ℝ) (matrixAbsSum A)
  have hA := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (matrixAbsSum A)) hx
  have he : x ⬝ᵥ x = coordinateSquare x := by simp [coordinateSquare,dotProduct,pow_two]
  rw [information_quadratic,information_quadratic,one_mulVec,he]
  nlinarith

theorem inverse_reverse_comparison {d : ℕ} (S T : Mat d) (hS : S.PosDef) (hT : T.PosDef)
    (C : ℝ) (hC : 0 ≤ C)
    (hupper : ∀ x : Vec d, x ⬝ᵥ(S*ᵥx) ≤ C*(x ⬝ᵥ(T*ᵥx))) (x : Vec d) :
    x ⬝ᵥ (T⁻¹*ᵥx) ≤ C*(x ⬝ᵥ(S⁻¹*ᵥx)) := by
  let v := T⁻¹*ᵥx
  let a := x ⬝ᵥ(T⁻¹*ᵥx)
  let b := x ⬝ᵥ(S⁻¹*ᵥx)
  have ha : 0 ≤ a := by simpa only [a,star_trivial] using hT.inv.posSemidef.2 x
  have hb : 0 ≤ b := by simpa only [b,star_trivial] using hS.inv.posSemidef.2 x
  have hp := inverse_weighted_pairing S x v b hS le_rfl
  have hv := hupper v
  change v ⬝ᵥ(S*ᵥv) ≤ C*(v ⬝ᵥ(T*ᵥ(T⁻¹*ᵥx))) at hv
  rw [inverse_action T x hT,dotProduct_comm v x] at hv
  have hm := mul_le_mul_of_nonneg_left hv hb
  change (x ⬝ᵥv)^2 ≤ b*(v ⬝ᵥ(S*ᵥv)) at hp
  change a^2 ≤ b*(v ⬝ᵥ(S*ᵥv)) at hp
  change a ≤ C*b
  by_cases haz : a=0
  · rw [haz];exact mul_nonneg hC hb
  · by_contra hh
    have hp' : 0 < a*(a-C*b) := mul_pos (lt_of_le_of_ne ha (Ne.symm haz)) (sub_pos.mpr (lt_of_not_ge hh))
    nlinarith

theorem weighted_prefix_prior_comparison {d : ℕ} (A : Mat d) (φ : ℕ → Vec d)
    (ε : ℕ → ℝ) (hA : A.PosDef) (N : ℕ) :
    (∑ j ∈ Finset.range N, ε j^2/(1+leverage (information A φ j) (φ j))) ≤
      max 1 (matrixAbsSum A)*
        ∑ j ∈ Finset.range N, ε j^2/(1+leverage (information 1 φ j) (φ j)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hc : 1 ≤ max (1:ℝ) (matrixAbsSum A) := le_max_left _ _
  have h := inverse_reverse_comparison (information A φ j) (information 1 φ j)
    (information_positive_all A φ hA j) (information_positive_all 1 φ Matrix.PosDef.one j)
    (max 1 (matrixAbsSum A)) (zero_le_one.trans hc) (information_upper_identity A φ j) (φ j)
  change leverage (information 1 φ j) (φ j) ≤ max 1 (matrixAbsSum A)*leverage (information A φ j) (φ j) at h
  have ha := denominator_positive (information A φ j) (φ j) (information_positive_all A φ hA j)
  have ht := denominator_positive (information 1 φ j) (φ j) (information_positive_all 1 φ Matrix.PosDef.one j)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ ha ht).2
  nlinarith [mul_le_mul_of_nonneg_left (show 1+leverage (information 1 φ j) (φ j) ≤
    max 1 (matrixAbsSum A)*(1+leverage (information A φ j) (φ j)) by nlinarith) (sq_nonneg (ε j))]

theorem inverse_perturbation_weighted_rate {d : ℕ} (A : Mat d) (φ u : ℕ → Vec d)
    (hA : A.PosDef) (K : ℝ) (hK : 0 ≤ K) (g : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) (hgm : Monotone g)
    (hu : ∀ n, coordinateSquare (u n) ≤ K*g n) :
    (fun N => ∑ j ∈ Finset.range N,
      (φ j ⬝ᵥ ((information A φ j)⁻¹*ᵥu j))^2 /
        (1+leverage (information A φ j) (φ j))) =O[atTop] g := by
  apply IsBigO.of_bound (K*Matrix.trace A⁻¹)
  apply Eventually.of_forall
  intro N
  have hd (j : ℕ) : 0 < 1+leverage (information A φ j) (φ j) :=
    denominator_positive _ _ (information_positive_all A φ hA j)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hd j).le),
    Real.norm_of_nonneg (hg N)]
  have hp (j : ℕ) : (φ j ⬝ᵥ ((information A φ j)⁻¹*ᵥu j))^2 ≤
      coordinateSquare ((information A φ j)⁻¹*ᵥφ j)*coordinateSquare (u j) := by
    have hh := dot_product_abs_le_euclidean ((information A φ j)⁻¹*ᵥφ j) (u j)
    rw [symmetric_action _ _ _ (information_positive_all A φ hA j).inv,dotProduct_comm (u j)]
    rw [←sq_abs,coordinate_square_euclidean,coordinate_square_euclidean]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
    nlinarith
  calc
    _ ≤ ∑ j ∈ Finset.range N,
        coordinateSquare ((information A φ j)⁻¹*ᵥφ j)*(K*g N) /
          (1+leverage (information A φ j) (φ j)) := by
      apply Finset.sum_le_sum
      intro j hj
      apply div_le_div_of_nonneg_right _ (hd j).le
      exact (hp j).trans (mul_le_mul_of_nonneg_left ((hu j).trans
        (mul_le_mul_of_nonneg_left (hgm (Finset.mem_range.mp hj).le) hK))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = (K*g N)*∑ j ∈ Finset.range N,
        coordinateSquare ((information A φ j)⁻¹*ᵥφ j)/(1+leverage (information A φ j) (φ j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ (K*g N)*Matrix.trace A⁻¹ := mul_le_mul_of_nonneg_left
      (inverse_gain_square_sum A φ hA N) (mul_nonneg hK (hg N))
    _ = _ := by ring

theorem weighted_square_sum_perturbation (a b d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n) (N : ℕ) :
    (∑ j ∈ Finset.range N, (a j+b j)^2/d j) ≤
      2*((∑ j ∈ Finset.range N, a j^2/d j)+(∑ j ∈ Finset.range N, b j^2/d j)) := by
  rw [mul_add,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  have hs : (a j+b j)^2 ≤ 2*((a j)^2+(b j)^2) := add_sq_le
  have h := div_le_div_of_nonneg_right hs (hd j)
  convert h using 1 <;> ring

theorem initial_perturbation_profile {d : ℕ} (A : Mat d) (e₀ truth : Vec d)
    (φ f : ℕ → Vec d) (g : ℕ → ℝ) (hg : ∀ n, 1 ≤ g n)
    (hfenergy : (fun n => energy (information 1 φ n) (f n)) =O[atTop] g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      coordinateSquare ((A*ᵥe₀+truth)+(1-A)*ᵥf n) ≤ K*g n := by
  obtain ⟨D,hD,hef⟩ := isBigO_global_bound _ g hg hfenergy
  let C : Mat d := 1-A
  let v : Vec d := A*ᵥe₀+truth
  let a : ℝ := matrixAbsSum (Cᵀ*C)
  let K : ℝ := 2*(coordinateSquare v+a*D)
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hv : 0 ≤ coordinateSquare v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨K,by dsimp [K];positivity,fun n => ?_⟩
  have hfn : coordinateSquare (f n) ≤ D*g n := (identity_information_lower φ n (f n)).trans
    ((le_abs_self _).trans (hef n))
  have hC := coordinate_square_matrix_bound C (f n)
  have hsum := coordinate_square_add_bound v (C*ᵥf n)
  have hDg := mul_le_mul_of_nonneg_left hfn ha
  dsimp [K,a,C,v] at *
  nlinarith [hg n]

theorem weighted_initial_prior_transfer {d : ℕ} (A : Mat d) (φ : ℕ → Vec d)
    (e f z : ℕ → Vec d) (e₀ truth : Vec d) (hA : A.PosDef)
    (he : ∀ n, information A φ n *ᵥe n = A*ᵥe₀+z n)
    (hf : ∀ n, information 1 φ n *ᵥf n = z n-truth)
    (g : ℕ → ℝ) (hg : ∀ n, 1 ≤ g n) (hgm : Monotone g)
    (hfloss : (fun N => ∑ j ∈ Finset.range N,
      (φ j ⬝ᵥf j)^2/(1+leverage (information 1 φ j) (φ j))) =O[atTop] g)
    (hfenergy : (fun n => energy (information 1 φ n) (f n)) =O[atTop] g) :
    (fun N => ∑ j ∈ Finset.range N,
      (φ j ⬝ᵥe j)^2/(1+leverage (information A φ j) (φ j))) =O[atTop] g := by
  let u := fun n => (A*ᵥe₀+truth)+(1-A)*ᵥf n
  obtain ⟨K,hK,hu⟩ := initial_perturbation_profile A e₀ truth φ f g hg hfenergy
  have hp := inverse_perturbation_weighted_rate A φ u hA K hK g
    (fun n => zero_le_one.trans (hg n)) hgm hu
  have hd (j : ℕ) : 0 < 1+leverage (information A φ j) (φ j) :=
    denominator_positive _ _ (information_positive_all A φ hA j)
  have ht (j : ℕ) : 0 < 1+leverage (information 1 φ j) (φ j) :=
    denominator_positive _ _ (information_positive_all 1 φ Matrix.PosDef.one j)
  have hcompare : (fun N => ∑ j ∈ Finset.range N,
      (φ j ⬝ᵥf j)^2/(1+leverage (information A φ j) (φ j))) =O[atTop]
      (fun N => ∑ j ∈ Finset.range N,
        (φ j ⬝ᵥf j)^2/(1+leverage (information 1 φ j) (φ j))) := by
    apply IsBigO.of_bound (max 1 (matrixAbsSum A))
    apply Eventually.of_forall
    intro N
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hd j).le),
      Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (ht j).le)]
    exact weighted_prefix_prior_comparison A φ (fun j => φ j ⬝ᵥf j) hA N
  have hsum : (fun N => ∑ j ∈ Finset.range N,
      (φ j ⬝ᵥe j)^2/(1+leverage (information A φ j) (φ j))) =O[atTop]
      (fun N => (∑ j ∈ Finset.range N,
        (φ j ⬝ᵥf j)^2/(1+leverage (information A φ j) (φ j)))+
        ∑ j ∈ Finset.range N, (φ j ⬝ᵥ((information A φ j)⁻¹*ᵥu j))^2 /
          (1+leverage (information A φ j) (φ j))) := by
    apply IsBigO.of_bound 2
    apply Eventually.of_forall
    intro N
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hd j).le),
      Real.norm_of_nonneg (add_nonneg
        (Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hd j).le)
        (Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hd j).le))]
    have hEq (j : ℕ) : φ j ⬝ᵥe j = (φ j ⬝ᵥf j)+(φ j ⬝ᵥ((information A φ j)⁻¹*ᵥu j)) := by
      rw [prior_difference_normal A φ e f z e₀ truth hA he hf j,dotProduct_add]
    simp_rw [hEq]
    exact weighted_square_sum_perturbation _ _ _ (fun j => (hd j).le) N
  exact hsum.trans ((hcompare.trans hfloss).add hp)

theorem energy_add_bound {d : ℕ} (A : Mat d) (hA : A.PosDef) (x y : Vec d) :
    energy A (x+y) ≤ 2*(energy A x+energy A y) := by
  have hp := hA.posSemidef.2 (x-y)
  simp only [star_trivial,mulVec_sub,sub_dotProduct,dotProduct_sub] at hp
  simp only [energy,mulVec_add,add_dotProduct,dotProduct_add]
  nlinarith

theorem coordinate_square_energy_bound {d : ℕ} (A : Mat d) (hA : A.PosDef) (x : Vec d) :
    coordinateSquare x ≤ matrixAbsSum A⁻¹*energy A x := by
  have hx : 0 ≤ coordinateSquare x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hAinv : 0 ≤ matrixAbsSum A⁻¹ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have henergy : 0 ≤ energy A x := by simpa only [energy,star_trivial] using hA.posSemidef.2 x
  have hh := inverse_weighted_pairing A x x (x ⬝ᵥ(A⁻¹*ᵥx)) hA le_rfl
  have hm := mul_le_mul_of_nonneg_right (quadratic_coordinate_bound A⁻¹ x) henergy
  have heq : x ⬝ᵥx=coordinateSquare x := by simp [coordinateSquare,dotProduct,pow_two]
  rw [heq] at hh
  change (coordinateSquare x)^2 ≤ (x ⬝ᵥ(A⁻¹*ᵥx))*energy A x at hh
  by_cases hz : coordinateSquare x=0
  · rw [hz];exact mul_nonneg hAinv henergy
  · by_contra hbad
    have hpos : 0 < coordinateSquare x*(coordinateSquare x-matrixAbsSum A⁻¹*energy A x) :=
      mul_pos (lt_of_le_of_ne hx (Ne.symm hz)) (sub_pos.mpr (lt_of_not_ge hbad))
    nlinarith

theorem energy_initial_prior_transfer {d : ℕ} (A : Mat d) (φ : ℕ → Vec d)
    (e f z : ℕ → Vec d) (e₀ truth : Vec d) (hA : A.PosDef)
    (he : ∀ n, information A φ n *ᵥe n = A*ᵥe₀+z n)
    (hf : ∀ n, information 1 φ n *ᵥf n = z n-truth)
    (g : ℕ → ℝ) (hg : ∀ n, 1 ≤ g n)
    (hfenergy : (fun n => energy (information 1 φ n) (f n)) =O[atTop] g) :
    (fun n => energy (information A φ n) (e n)) =O[atTop] g := by
  obtain ⟨D,hD,hfbound⟩ := isBigO_global_bound _ g hg hfenergy
  obtain ⟨K,hK,hprofile⟩ := initial_perturbation_profile A e₀ truth φ f g hg hfenergy
  let C : ℝ := max 1 (matrixAbsSum A)
  let M : ℝ := matrixAbsSum A⁻¹
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  apply IsBigO.of_bound (2*(C*D+M*K))
  apply Eventually.of_forall
  intro n
  let u := (A*ᵥe₀+truth)+(1-A)*ᵥf n
  have hS := information_positive_all A φ hA n
  have hV : 0 ≤ energy (information A φ n) (e n) := by
    simpa only [energy,star_trivial] using hS.posSemidef.2 (e n)
  rw [Real.norm_of_nonneg hV,Real.norm_of_nonneg (zero_le_one.trans (hg n))]
  have hE := energy_add_bound (information A φ n) hS (f n) ((information A φ n)⁻¹*ᵥu)
  have hvec := prior_difference_normal A φ e f z e₀ truth hA he hf n
  rw [hvec]
  have hfS := information_upper_identity A φ n (f n)
  change energy (information A φ n) (f n) ≤ C*energy (information 1 φ n) (f n) at hfS
  have hfe : energy (information 1 φ n) (f n) ≤ D*g n := (le_abs_self _).trans (hfbound n)
  have hu : energy (information A φ n) ((information A φ n)⁻¹*ᵥu) ≤ M*(K*g n) := by
    rw [energy,inverse_action _ _ hS,dotProduct_comm]
    have hmono : ∀ x : Vec d, x ⬝ᵥ(A*ᵥx) ≤ x ⬝ᵥ(information A φ n*ᵥx) := by
      intro x
      rw [information_quadratic]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hInv := Paper002.inverse_quadratic_antitone A (information A φ n) hA hS hmono u
    exact hInv.trans ((quadratic_coordinate_bound A⁻¹ u).trans
      (mul_le_mul_of_nonneg_left (hprofile n) hM))
  have h1 := mul_le_mul_of_nonneg_left hfe hC
  nlinarith

theorem energy_and_estimate_rate {d : ℕ} (A : Mat d) (φ estimate : ℕ → Vec d) (truth : Vec d)
    (hA : A.PosDef) (g : ℕ → ℝ) (hg : ∀ n, 1 ≤ g n)
    (henergy : (fun n => energy (information A φ n) (estimate n-truth)) =O[atTop] g) :
    (fun n => energy (information A φ n) (estimate n-truth)+coordinateSquare (estimate n)) =O[atTop] g := by
  obtain ⟨D,hD,hbound⟩ := isBigO_global_bound _ g hg henergy
  let M : ℝ := matrixAbsSum A⁻¹
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have htruth : 0 ≤ coordinateSquare truth := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply IsBigO.of_bound ((1+2*M)*D+2*coordinateSquare truth)
  apply Eventually.of_forall
  intro n
  have hS := information_positive_all A φ hA n
  have hV : 0 ≤ energy (information A φ n) (estimate n-truth) := by
    simpa only [energy,star_trivial] using hS.posSemidef.2 (estimate n-truth)
  have hθ : 0 ≤ coordinateSquare (estimate n) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_of_nonneg (add_nonneg hV hθ),Real.norm_of_nonneg (zero_le_one.trans (hg n))]
  have he := coordinate_square_energy_bound A hA (estimate n-truth)
  have hm : energy A (estimate n-truth) ≤ energy (information A φ n) (estimate n-truth) := by
    rw [energy,energy,information_quadratic]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsquare := coordinate_square_add_bound (estimate n-truth) truth
  rw [sub_add_cancel] at hsquare
  have hn := (le_abs_self _).trans (hbound n)
  have h1 := mul_le_mul_of_nonneg_left hm hM
  have h2 := mul_le_mul_of_nonneg_left hn hM
  nlinarith [hg n]

noncomputable def Guo95OriginalCorollary31 : Prop :=
  ∀ (d : ℕ) (Ω : Type u) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (φ : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ)
    (truth : Vec d) (σ ν : ℝ), 0 < d → 0 < σ^2 → 2 < ν →
    (∀ n, Measurable[F n] (φ n)) → (∀ n, Measurable[F (n+1)] (w n)) →
    (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
    (∀ n, positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2)) =ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2)) →
    (∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω ≤ ENNReal.ofReal K) →
    ∀ᵐ ω ∂μ,
      let v := fun n => φ n ω
      let e := fun n => estimates (1 : Mat d) v (fun j => v j ⬝ᵥtruth+w j ω) 0 n-truth
      ((fun n => ∑ j ∈ Finset.range n, (v (j+1) ⬝ᵥe (j+1))^2 /
        (1+leverage (information 1 v (j+1)) (v (j+1)))) =O[atTop]
        (fun n => Real.log (regressorEnergy v (n+1)))) ∧
      ((fun n => energy (information 1 v (n+1)) (e (n+1))) =O[atTop]
        (fun n => Real.log (regressorEnergy v (n+1))))

theorem closed_full_guo_bounds (guo : GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Vec (p+(q+1)))
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState p q) (hs₀ : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ)
    (hr : ∀ n, Measurable[F 0] (r n)) (hw : ∀ n, Measurable[F (n+1)] (w n))
    (hS : ∀ ω, (s₀ ω).1.2.PosDef) (σ ν : ℝ) (hσ : 0 < σ^2) (hν : 2 < ν)
    (hmean : ∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0)
    (hvar : ∀ n, positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2)) =ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω ≤ ENNReal.ofReal K)
    (hdefined : ∀ᵐ ω ∂μ, ∀ n, closedGain p q
      (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) ≠ 0) :
    let run := fun n ω => closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
    let v := fun ω => closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω)
    let ε := fun ω => closedResidual p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω)
    ∀ᵐ ω ∂μ,
      ((fun n => energy (run n ω).1.2 ((run n ω).1.1-truth)+coordinateSquare (run n ω).1.1) =O[atTop]
        (fun n => Real.log (Real.exp 1+regressorEnergy (v ω) n))) ∧
      ((fun N => ∑ j ∈ Finset.range N, ε ω j^2 /
        (1+leverage (run j ω).1.2 (v ω j))) =O[atTop]
        (fun n => Real.log (Real.exp 1+regressorEnergy (v ω) n))) := by
  intro run v ε
  let Φ : ℕ → Ω → Vec (p+(q+1)) := fun n ω => v ω n
  have hΦ (n : ℕ) : Measurable[F n] (Φ n) := by
    have hsrun := closed_run_initial_adapted F p q truth s₀ hs₀ r w hr hw n
    exact @measurable_closed_phi Ω (F n) p q _ (r n) hsrun
      ((hr n).mono (F.mono (Nat.zero_le n)) le_rfl)
  have hg := guo (p+(q+1)) Ω μ F Φ w truth σ ν (by omega) hσ hν hΦ hw hmean hvar hhigh
  filter_upwards [hg,hdefined] with ω hguo hgain
  let φ := v ω
  let e := fun n => (run n ω).1.1-truth
  let f := fun n => estimates (1 : Mat (p+(q+1))) φ (fun j => φ j ⬝ᵥtruth+w j ω) 0 n-truth
  let z := fun n => ∑ j ∈ Finset.range n, w j ω • φ j
  let A := (s₀ ω).1.2
  let g := fun n => Real.log (Real.exp 1+regressorEnergy φ n)
  have hloss := hguo.1
  have henergy := hguo.2
  have hInfo (n : ℕ) : (run n ω).1.2 = information A φ n :=
    closed_information p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  have he (n : ℕ) : information A φ n *ᵥe n = A*ᵥ((s₀ ω).1.1-truth)+z n := by
    have h := closed_normal_equation p q truth (s₀ ω) (hS ω)
      (fun j => r j ω) (fun j => w j ω) n
    rw [closed_information] at h
    exact h
  have hf (n : ℕ) : information 1 φ n *ᵥf n = z n-truth := by
    have h := normal_equation (1 : Mat (p+(q+1))) φ (fun j => w j ω) 0 truth Matrix.PosDef.one n
    simpa only [one_mulVec,zero_sub,neg_add_eq_sub] using h
  have hweighted := weighted_initial_prior_transfer A φ e f z ((s₀ ω).1.1-truth) truth (hS ω)
    he hf g (log_energy_one φ) (log_energy_monotone φ) hloss henergy
  have hV := energy_initial_prior_transfer A φ e f z ((s₀ ω).1.1-truth) truth (hS ω)
    he hf g (log_energy_one φ) henergy
  have htotal := energy_and_estimate_rate A φ (fun n => (run n ω).1.1) truth (hS ω) g
    (log_energy_one φ) hV
  constructor
  · simpa only [hInfo] using htotal
  · have hsq (j : ℕ) : ε ω j^2 = (φ j ⬝ᵥe j)^2 :=
      closed_residual_prediction_square p q truth (s₀ ω)
        (fun j => r j ω) (fun j => w j ω) j (hgain j)
    simpa only [hsq,hInfo] using hweighted

theorem closed_full_reference_guo_bounds (guo : GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : ClosedState p q) (hS : s₀.1.2.PosDef)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r w : ℕ → Ω → ℝ) (hr : ∀ n, Measurable (r n)) (hw : ∀ n, Measurable (w n))
    (σ ν : ℝ) (hσ : 0 < σ^2) (hν : 2 < ν)
    (hmean : ∀ n, μ[w n | fullReferenceFiltration r w hr hw n] =ᵐ[μ] fun _ => 0)
    (hvar : ∀ n, positiveConditionalMoment (fullReferenceFiltration r w hr hw n) μ
      (fun ω => ENNReal.ofReal (w n ω^2)) =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      positiveConditionalMoment (fullReferenceFiltration r w hr hw n) μ
        (fun x => ENNReal.ofReal (|w n x|^ν)) ω ≤ ENNReal.ofReal K)
    (hdefined : ∀ᵐ ω ∂μ, ∀ n, closedGain p q
      (closedRun p q truth s₀ (fun j => r j ω) (fun j => w j ω) n) ≠ 0) :
    let run := fun n ω => closedRun p q truth s₀ (fun j => r j ω) (fun j => w j ω) n
    let v := fun ω => closedTrajectory p q truth s₀ (fun j => r j ω) (fun j => w j ω)
    let ε := fun ω => closedResidual p q truth s₀ (fun j => r j ω) (fun j => w j ω)
    ∀ᵐ ω ∂μ,
      ((fun n => energy (run n ω).1.2 ((run n ω).1.1-truth)+coordinateSquare (run n ω).1.1) =O[atTop]
        (fun n => Real.log (Real.exp 1+regressorEnergy (v ω) n))) ∧
      ((fun N => ∑ j ∈ Finset.range N, ε ω j^2 /
        (1+leverage (run j ω).1.2 (v ω j))) =O[atTop]
        (fun n => Real.log (Real.exp 1+regressorEnergy (v ω) n))) := by
  exact closed_full_guo_bounds guo p q truth μ (fullReferenceFiltration r w hr hw)
    (fun _ => s₀) measurable_const r w
    (fun n => full_reference_measurable r w hr hw n 0)
    (full_reference_innovation_measurable r w hr hw) (fun _ => hS)
    σ ν hσ hν hmean hvar hhigh hdefined

end Paper002.Moment.GuoGlobal
