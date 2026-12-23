import Paper.LocalInformation
import Paper.RLSDeterminant
import Paper.LocalNoiseEnvelope
import Paper.ProjectionGain
import Paper.LogWeightedLoss

set_option autoImplicit false
open Real Matrix Paper002 Paper002.Moment
open scoped BigOperators MatrixOrder
namespace GramCov.LocalEnergy

noncomputable def geometricPrefix (ρ : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0
  | n+1 => a (n+1)+ρ*geometricPrefix ρ a n

theorem geometric_prefix_nonnegative (ρ : ℝ) (a : ℕ → ℝ) (hρ : 0≤ρ)
    (ha : ∀ n,0≤a n) (n : ℕ) : 0≤geometricPrefix ρ a n := by
  induction n with
  | zero => exact ha 0
  | succ n ih => exact add_nonneg (ha _) (mul_nonneg hρ ih)

theorem geometric_prefix_formula (ρ : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    geometricPrefix ρ a n=∑ j ∈ Finset.range (n+1),ρ^(n-j)*a j := by
  induction n with
  | zero => simp [geometricPrefix]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self,pow_zero,one_mul]
    rw [geometricPrefix,ih,Finset.mul_sum,add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have he : n+1-j=(n-j)+1 := by have hjn := Finset.mem_range.mp hj;omega
    rw [he,pow_succ]
    ring

theorem geometric_prefix_total (ρ : ℝ) (a : ℕ → ℝ) (hρ : 0≤ρ) (hρ1 : ρ<1)
    (ha : ∀ n,0≤a n) (N : ℕ) :
    (∑ j ∈ Finset.range N,geometricPrefix ρ a j)≤
      (1-ρ)⁻¹*(∑ j ∈ Finset.range N,a j) := by
  have he (n : ℕ) : (∑ j ∈ Finset.range (n+1),geometricPrefix ρ a j)=
      (∑ j ∈ Finset.range (n+1),a j)+ρ*(∑ j ∈ Finset.range n,geometricPrefix ρ a j) := by
    induction n with
    | zero => simp [geometricPrefix]
    | succ n ih =>
      calc
        _ = (∑ j ∈ Finset.range (n+1),geometricPrefix ρ a j)+geometricPrefix ρ a (n+1) := Finset.sum_range_succ _ _
        _ = ((∑ j ∈ Finset.range (n+1),a j)+ρ*(∑ j ∈ Finset.range n,geometricPrefix ρ a j))+
            (a (n+1)+ρ*geometricPrefix ρ a n) := by
          rw [ih,show geometricPrefix ρ a (n+1)=a (n+1)+ρ*geometricPrefix ρ a n from rfl]
        _ = _ := by simp only [Finset.sum_range_succ];ring
  cases N with
  | zero => simp
  | succ n =>
    have hlast : (∑ j ∈ Finset.range n,geometricPrefix ρ a j)≤
        ∑ j ∈ Finset.range (n+1),geometricPrefix ρ a j := by
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (geometric_prefix_nonnegative ρ a hρ ha n)
    have hh := mul_le_mul_of_nonneg_left hlast hρ
    have hi := he n
    rw [mul_comm (1-ρ)⁻¹,←div_eq_mul_inv]
    apply (le_div_iff₀ (sub_pos.mpr hρ1)).mpr
    nlinarith only [hh,hi]

theorem bounded_reference_leverage {d : ℕ} (A : Mat d) (hA : A.PosDef)
    (r : ℕ → Vec d) (L B : ℝ) (hL : 0<L) (hB : 0≤B)
    (hprior : ∀x : Vec d,L*coordinateSquare x≤x ⬝ᵥ (A *ᵥ x))
    (hr : ∀n,coordinateSquare (r n)≤B) (n : ℕ) :
    0≤Paper002.leverage (Paper002.information A r n) (r n) ∧
      Paper002.leverage (Paper002.information A r n) (r n)≤B/L := by
  refine ⟨Paper002.leverage_nonnegative _ _ (Paper002.information_positive_all A r hA n),?_⟩
  exact (Paper002.leverage_initial_bound A r hA n).trans
    ((Paper002.Moment.inverse_quadratic_lower_bound A hA L hL hprior (r n)).trans
      (div_le_div_of_nonneg_right (hr n) hL.le))

theorem reference_leverage_log_prefix {d : ℕ} (A : Mat d) (hA : A.PosDef)
    (r : ℕ → Vec d) (L B : ℝ) (hL : 0<L) (hB : 0≤B)
    (hAL : L • (1 : Mat d)≤A)
    (hprior : ∀x : Vec d,L*coordinateSquare x≤x ⬝ᵥ (A *ᵥ x))
    (hr : ∀n,coordinateSquare (r n)≤B) (N : ℕ) :
    (∑ j ∈ Finset.range N,Paper002.leverage (Paper002.information A r j) (r j))≤
      (1+B/L)*(d:ℝ)*Real.log (1+B*(N:ℝ)/L) := by
  have hh := GramCov.RLS.leverage_sum_log_determinant A r hA N
  have hsum : (∑ j ∈ Finset.range N,Paper002.leverage (Paper002.information A r j) (r j))≤
      (1+B/L)*(∑ j ∈ Finset.range N,Paper002.leverage (Paper002.information A r j) (r j)/
        (1+Paper002.leverage (Paper002.information A r j) (r j))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hn := bounded_reference_leverage A hA r L B hL hB hprior hr j
    have hd : 0<1+Paper002.leverage (Paper002.information A r j) (r j) := by linarith [hn.1]
    have hm := mul_le_mul_of_nonneg_right (add_le_add_left hn.2 1) (div_nonneg hn.1 hd.le)
    simpa only [mul_div_cancel₀ _ hd.ne'] using hm
  have henergy : (∑ j ∈ Finset.range N,coordinateSquare (r j))≤B*(N:ℝ) := by
    exact (Finset.sum_le_sum (fun j hj => hr j)).trans_eq (by simp [mul_comm])
  have hl := information_log_energy_bound A hA r N L (B*(N:ℝ)) hL (mul_nonneg hB (Nat.cast_nonneg _)) hAL henergy
  have hm := mul_le_mul_of_nonneg_left (hh.trans hl) (show 0≤1+B/L by positivity)
  exact hsum.trans (by simpa only [mul_assoc] using hm)


noncomputable def referenceEnvelope {d : ℕ} (A P : Mat d) (r : ℕ → Vec d) (H : ℝ) (n : ℕ) : Mat d :=
  GramCov.initialReferenceEnvelope A P r n+Real.log (1+(n:ℝ)/H) • (1-P)

noncomputable def referenceLeverage {d : ℕ} (A P : Mat d) (r : ℕ → Vec d) (H ρ : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1),ρ^(n-j)*(r j ⬝ᵥ ((referenceEnvelope A P r H n)⁻¹ *ᵥ r j))

theorem reference_envelope_positive {d : ℕ} (A P : Mat d) (hA : A.PosDef)
    (hPs : Pᵀ=P) (hPi : P*P=P) (r : ℕ → Vec d) (H : ℝ) (hH : 0<H) (n : ℕ) :
    (referenceEnvelope A P r H n).PosDef := by
  have hws : (1-P)ᵀ=1-P := by rw [Matrix.transpose_sub,Matrix.transpose_one,hPs]
  have hwi : (1-P)*(1-P)=1-P := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hPi]
    abel
  exact (GramCov.initial_reference_envelope_positive A P r hA hPs hPi n).add_posSemidef
    ((GramCov.orthogonal_projection_positive (1-P) hws hwi).smul
      (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hH.le))))

theorem reference_envelope_history_domination {d : ℕ} (A P : Mat d)
    (hPs : Pᵀ=P) (hPi : P*P=P) (r : ℕ → Vec d) (H : ℝ) (hH : 0<H)
    (j n : ℕ) (hjn : j≤n) (x : Vec d) :
    x ⬝ᵥ (Paper002.information A r j *ᵥ x)≤x ⬝ᵥ (referenceEnvelope A P r H n *ᵥ x) := by
  have hpart := projection_pair_energy P hPs hPi x
  have hlog : 0≤Real.log (1+(n:ℝ)/H) := Real.log_nonneg
    (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hH.le))
  have hj : x ⬝ᵥ (Paper002.information A r j *ᵥ x)≤x ⬝ᵥ (Paper002.information A r n *ᵥ x) := by
    rw [Paper002.information_quadratic,Paper002.information_quadratic]
    exact add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjn)
      (fun i hi hin => sq_nonneg _)) _
  apply hj.trans
  have he : referenceEnvelope A P r H n=Paper002.information A r n+
      (n:ℝ) • P+Real.log (1+(n:ℝ)/H) • (1-P) := by
    dsimp only [referenceEnvelope,GramCov.initialReferenceEnvelope,Paper002.information]
    abel
  rw [he]
  simp only [Matrix.add_mulVec,dotProduct_add,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hpart.1,mul_nonneg hlog hpart.2.1]

theorem actual_reference_leverage_domination {d : ℕ} (A P : Mat d) (hA : A.PosDef)
    (hPs : Pᵀ=P) (hPi : P*P=P) (r : ℕ → Vec d) (H ρ : ℝ)
    (hH : 0<H) (hρ : 0≤ρ) (n : ℕ) :
    referenceLeverage A P r H ρ n≤geometricPrefix ρ
      (fun j => Paper002.leverage (Paper002.information A r j) (r j)) n := by
  rw [geometric_prefix_formula]
  apply Finset.sum_le_sum
  intro j hj
  have hjn : j≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact mul_le_mul_of_nonneg_left
    (Paper002.inverse_quadratic_antitone (Paper002.information A r j) (referenceEnvelope A P r H n)
      (Paper002.information_positive_all A r hA j) (reference_envelope_positive A P hA hPs hPi r H hH n)
      (reference_envelope_history_domination A P hPs hPi r H hH j n hjn) (r j)) (pow_nonneg hρ _)

theorem actual_reference_leverage_prefix {d : ℕ} (A P : Mat d) (hA : A.PosDef)
    (hPs : Pᵀ=P) (hPi : P*P=P) (r : ℕ → Vec d) (H ρ L B : ℝ)
    (hH : 0<H) (hρ : 0≤ρ) (hρ1 : ρ<1) (hL : 0<L) (hB : 0≤B)
    (hAL : L • (1 : Mat d)≤A)
    (hprior : ∀x : Vec d,L*coordinateSquare x≤x ⬝ᵥ (A *ᵥ x))
    (hr : ∀n,coordinateSquare (r n)≤B) (N : ℕ) :
    (∑ j ∈ Finset.range N,referenceLeverage A P r H ρ j)≤
      (1-ρ)⁻¹*((1+B/L)*(d:ℝ)*Real.log (1+B*(N:ℝ)/L)) := by
  have hdom := Finset.sum_le_sum (s:=Finset.range N) (fun j hj => actual_reference_leverage_domination A P hA hPs hPi r H ρ hH hρ j)
  have hsum := geometric_prefix_total ρ (fun j => Paper002.leverage (Paper002.information A r j) (r j)) hρ hρ1
    (fun j => (bounded_reference_leverage A hA r L B hL hB hprior hr j).1) N
  exact hdom.trans (hsum.trans (mul_le_mul_of_nonneg_left (reference_leverage_log_prefix A hA r L B hL hB hAL hprior hr N)
    (inv_nonneg.mpr (sub_nonneg.mpr hρ1.le))))


theorem actual_reference_leverage_nonnegative {d : ℕ} (A P : Mat d) (hA : A.PosDef)
    (hPs : Pᵀ=P) (hPi : P*P=P) (r : ℕ → Vec d) (H ρ : ℝ)
    (hH : 0<H) (hρ : 0≤ρ) (n : ℕ) : 0≤referenceLeverage A P r H ρ n := by
  apply Finset.sum_nonneg
  intro j hj
  apply mul_nonneg (pow_nonneg hρ _)
  simpa only [star_trivial] using (reference_envelope_positive A P hA hPs hPi r H hH n).inv.posSemidef.2 (r j)

theorem actual_reference_leverage_uniform {d : ℕ} (A P : Mat d) (hA : A.PosDef)
    (hPs : Pᵀ=P) (hPi : P*P=P) (r : ℕ → Vec d) (H ρ L B : ℝ)
    (hH : 0<H) (hρ : 0≤ρ) (hρ1 : ρ<1) (hL : 0<L) (hB : 0≤B)
    (hprior : ∀x : Vec d,L*coordinateSquare x≤x ⬝ᵥ (A *ᵥ x))
    (hr : ∀n,coordinateSquare (r n)≤B) (n : ℕ) :
    referenceLeverage A P r H ρ n≤(B/(1-ρ))/L := by
  have hd:=actual_reference_leverage_domination A P hA hPs hPi r H ρ hH hρ n
  have hg : (∑ j ∈ Finset.range (n+1),ρ^(n-j))≤(1-ρ)⁻¹ := by
    simpa only [Nat.add_sub_add_right,abs_pow,abs_of_nonneg hρ] using geometric_envelope_weights ρ hρ hρ1 (n+1)
  apply hd.trans
  rw [geometric_prefix_formula]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1),ρ^(n-j)*(B/L) :=
      Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left
        (bounded_reference_leverage A hA r L B hL hB hprior hr j).2 (pow_nonneg hρ _))
    _ = (∑ j ∈ Finset.range (n+1),ρ^(n-j))*(B/L) := (Finset.sum_mul _ _ _).symm
    _ ≤ (1-ρ)⁻¹*(B/L) := mul_le_mul_of_nonneg_right hg (div_nonneg hB hL.le)
    _ = _ := by ring

theorem nat_bernoulli_lower (x : ℝ) (hx : 0≤x) (n : ℕ) :
    1+(n:ℝ)*x≤(1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh:=mul_le_mul_of_nonneg_right ih (show 0≤1+x by linarith)
    rw [pow_succ]
    push_cast
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hx) hx]

theorem logarithm_scale_uniform (B : ℝ) (hB : 0≤B) :
    ∃ K : ℝ,1≤K ∧ ∀ x : ℝ,0≤x→Real.log (1+B*x)≤K*Real.log (1+x) := by
  let n : ℕ := ⌈B⌉₊+1
  have hn : B≤(n:ℝ) := (Nat.le_ceil B).trans (by dsimp only [n];push_cast;linarith)
  have hn1 : 1≤(n:ℝ) := by dsimp only [n];push_cast;have hc:=Nat.cast_nonneg (α:=ℝ) ⌈B⌉₊;linarith
  refine ⟨n,hn1,?_⟩
  intro x hx
  have hb:= (add_le_add_left (mul_le_mul_of_nonneg_right hn hx) 1).trans (nat_bernoulli_lower x hx n)
  have hp : 0<1+B*x := by nlinarith [mul_nonneg hB hx]
  simpa only [Real.log_pow] using Real.log_le_log hp hb

theorem source_reference_leverage_constants (d : ℕ) (ρ B : ℝ)
    (hρ : 0≤ρ) (hρ1 : ρ<1) (hB : 0≤B) :
    ∃ C : ℝ,0≤C ∧ ∀ (A P : Mat d),A.PosDef→Pᵀ=P→P*P=P→
      ∀ (r : ℕ → Vec d) (H L : ℝ),1≤L→L≤H→L • (1 : Mat d)≤A→
      (∀x : Vec d,L*coordinateSquare x≤x ⬝ᵥ (A *ᵥ x))→
      (∀n,coordinateSquare (r n)≤B)→∀ N : ℕ,
        (∑ j ∈ Finset.range N,referenceLeverage A P r H ρ j)≤C*Real.log (1+(N:ℝ)/L) := by
  obtain ⟨K,hK,hscale⟩:=logarithm_scale_uniform B hB
  let C:=(1-ρ)⁻¹*(1+B)*(d:ℝ)*K
  have hc : 0≤C := by dsimp only [C];have hk:=hK;have hd:=sub_pos.mpr hρ1;positivity
  refine ⟨C,hc,?_⟩
  intro A P hA hPs hPi r H L hL hH hAL hprior hr N
  have hLp : 0<L := by linarith
  have hHp : 0<H := hLp.trans_le hH
  have hp:=actual_reference_leverage_prefix A P hA hPs hPi r H ρ L B hHp hρ hρ1 hLp hB hAL hprior hr N
  have hb : 1+B/L≤1+B := add_le_add_left (div_le_self hB hL) 1
  have hl:=hscale ((N:ℝ)/L) (div_nonneg (Nat.cast_nonneg _) hLp.le)
  have hln : 0≤Real.log (1+B*(N:ℝ)/L) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hf : 0≤(1-ρ)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hρ1.le)
  have hcoef:=mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) d)
  have hprod:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef hln) hf
  have hlog:=mul_le_mul_of_nonneg_left hl (mul_nonneg hf (mul_nonneg (by linarith : 0≤1+B) (Nat.cast_nonneg (α:=ℝ) d)))
  apply hp.trans
  calc
    _ ≤ (1-ρ)⁻¹*((1+B)*(d:ℝ)*Real.log (1+B*(N:ℝ)/L)) := hprod
    _ ≤ C*Real.log (1+(N:ℝ)/L) := by
      convert hlog using 1 <;> dsimp only [C] <;> ring


theorem source_reference_weighted_series (d : ℕ) (ρ B γ : ℝ)
    (hρ : 0≤ρ) (hρ1 : ρ<1) (hB : 0≤B) (hγ : γ<1) :
    ∃ C : ℝ,0≤C ∧ ∀ (A P : Mat d),A.PosDef→Pᵀ=P→P*P=P→
      ∀ (r : ℕ → Vec d) (H L : ℝ),1≤L→L≤H→L • (1 : Mat d)≤A→
      (∀x : Vec d,L*coordinateSquare x≤x ⬝ᵥ (A *ᵥ x))→
      (∀n,coordinateSquare (r n)≤B)→
        Summable (fun j : ℕ => referenceLeverage A P r H ρ j*(L+(j:ℝ))^(γ-1)) ∧
        (∑' j : ℕ,referenceLeverage A P r H ρ j*(L+(j:ℝ))^(γ-1))≤C*L^(γ-1) := by
  obtain ⟨C0,hC0,hprefix⟩ := source_reference_leverage_constants d ρ B hρ hρ1 hB
  let α:=1-γ
  let r0:=α/2
  let C:=C0*(1+1/r0)*(1+(2:ℝ)^r0*α*(1+1/(α-r0)))
  have hα : 0<α := by dsimp only [α];linarith
  have hr0 : 0<r0 := by dsimp only [r0];positivity
  have hrα : r0<α := by dsimp only [r0];linarith
  have hC : 0≤C := by
    dsimp only [C]
    have hg : 0<α-r0 := by linarith
    positivity
  refine ⟨C,hC,?_⟩
  intro A P hA hPs hPi r H L hL hH hAL hprior hr
  have hLp : 0<L := by linarith
  have hn (j : ℕ) : 0≤referenceLeverage A P r H ρ j*(L+(j:ℝ))^(γ-1) :=
    mul_nonneg (actual_reference_leverage_nonnegative A P hA hPs hPi r H ρ (hLp.trans_le hH) hρ j)
      (Real.rpow_nonneg (by positivity) _)
  have hb (N : ℕ) : (∑ j ∈ Finset.range N,referenceLeverage A P r H ρ j*(L+(j:ℝ))^(γ-1))≤C*L^(γ-1) := by
    have hh:=logarithmic_weighted_loss L L α r0 C0 0 hL le_rfl hα hr0 hrα hC0 le_rfl
      (referenceLeverage A P r H ρ) N
      (fun j hj => by simpa only [zero_add] using hprefix A P hA hPs hPi r H L hL hH hAL hprior hr j)
    simpa only [zero_add,show -α=γ-1 by dsimp only [α];ring,mul_one,C] using hh
  exact ⟨summable_of_sum_range_le hn hb,Real.tsum_le_of_sum_range_le hn hb⟩


theorem reference_leverage_zero_prehistory {d : ℕ} (A P : Mat d) (r : ℕ → Vec d)
    (H ρ : ℝ) (n : ℕ) :
    (∑' a : ℕ,ρ^a*((if a≤n then r (n-a) else (0 : Vec d)) ⬝ᵥ
      ((referenceEnvelope A P r H n)⁻¹ *ᵥ (if a≤n then r (n-a) else (0 : Vec d)))))=
      referenceLeverage A P r H ρ n := by
  rw [tsum_eq_sum (s:=Finset.range (n+1)) (fun a ha => by
    have hn : ¬a≤n := by
      have hh : n+1≤a := by simpa only [Finset.mem_range,not_lt] using ha
      omega
    simp only [hn,↓reduceIte,Matrix.mulVec_zero,dotProduct_zero,mul_zero])]
  have he : (∑ a ∈ Finset.range (n+1),ρ^a*((if a≤n then r (n-a) else (0 : Vec d)) ⬝ᵥ
      ((referenceEnvelope A P r H n)⁻¹ *ᵥ (if a≤n then r (n-a) else (0 : Vec d)))))=
      ∑ a ∈ Finset.range (n+1),ρ^a*(r (n-a) ⬝ᵥ ((referenceEnvelope A P r H n)⁻¹ *ᵥ r (n-a))) := by
    apply Finset.sum_congr rfl
    intro a ha
    have hn : a≤n := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    simp only [hn,↓reduceIte]
  rw [he]
  have href:=Finset.sum_range_reflect (fun a => ρ^a*(r (n-a) ⬝ᵥ ((referenceEnvelope A P r H n)⁻¹ *ᵥ r (n-a)))) (n+1)
  simp only [Nat.add_sub_cancel] at href
  rw [←href]
  apply Finset.sum_congr rfl
  intro j hj
  have he : n-(n-j)=j := by have hh:=Finset.mem_range.mp hj;omega
  rw [he]

theorem reference_leverage_initial_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (A : Ω → Mat d) (P : Mat d) (r : ℕ → Ω → Vec d) (H : Ω → ℝ) (ρ : ℝ)
    (hA : Measurable A) (hr : ∀ j,Measurable (r j)) (hH : Measurable H) (n : ℕ) :
    Measurable (fun ω => referenceLeverage (A ω) P (fun j => r j ω) (H ω) ρ n) := by
  have hs (i j : Fin d) : Measurable (fun ω => ∑ k ∈ Finset.range n,r k ω i*r k ω j) :=
    Finset.measurable_sum _ (fun k hk => ((measurable_pi_apply i).comp (hr k)).mul
      ((measurable_pi_apply j).comp (hr k)))
  have hlog : Measurable (fun ω => Real.log (1+(n:ℝ)/H ω)) :=
    (measurable_const.add (measurable_const.div hH)).log
  have hb : Measurable (fun ω => referenceEnvelope (A ω) P (fun j => r j ω) (H ω) n) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    simp only [referenceEnvelope,GramCov.initialReferenceEnvelope,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Matrix.vecMulVec_apply]
    exact ((((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).add measurable_const).add
      (hs i j)).add (hlog.mul_const ((1-P) i j))
  have hi := (Paper002.measurable_matrix_inverse d).comp hb
  apply Finset.measurable_sum
  intro j hj
  exact measurable_const.mul (Paper002.measurable_dot_product d _ _ (hr j)
    (Paper002.measurable_matrix_mulVec d _ _ hi (hr j)))

end GramCov.LocalEnergy
