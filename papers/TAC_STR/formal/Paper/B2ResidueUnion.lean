import Paper.B2Innovation
import Paper.LSProbability

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ProbabilityTheory MatrixOrder BigOperators
namespace GramCov.SourceWeak

theorem conditional_finset_intersection_lower {Ω ι : Type*} [Countable ι] [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m≤mΩ)
    (E : ι → Set Ω) (hE : ∀ i,MeasurableSet[mΩ] (E i)) (a : ι → ℝ) (s : Finset ι)
    (hb : ∀ i∈s,(fun _ => 1-a i)≤ᵐ[μ] μ[(E i).indicator (fun _ => (1:ℝ))|m]) :
    (fun _ => 1-∑ i∈s,a i)≤ᵐ[μ] μ[({ω | ∀ i∈s,ω∈E i}.indicator (fun _ => (1:ℝ)))|m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,Finset.not_mem_empty,IsEmpty.forall_iff,implies_true,setOf_true,Set.indicator_univ,sub_zero,condExp_const hm];exact Filter.Eventually.of_forall fun _ => le_rfl
  | @insert i s his ih =>
    have hS : MeasurableSet[mΩ] {ω | ∀ j∈s,ω∈E j} := by
      simp only [setOf_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hE j
    have hp := GramCov.PredictableClock.conditional_intersection_lower (mΩ:=mΩ) m μ hm (E i) {ω | ∀ j∈s,ω∈E j}
      (hE i) hS (a i) (∑ j∈s,a j) (hb i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hb j (Finset.mem_insert_of_mem hj)))
    simpa only [Finset.sum_insert his,Finset.mem_insert,forall_eq_or_imp,Set.setOf_and,Set.setOf_mem_eq] using hp

theorem conditional_finite_residue_intersection {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m≤mΩ)
    (b : ℕ) (hb : 0<b) (η : ℝ) (E : Fin b → Set Ω) (hE : ∀ a,MeasurableSet[mΩ] (E a))
    (hprob : ∀ a,(fun _ => 1-η/(b:ℝ))≤ᵐ[μ] μ[(E a).indicator (fun _ => (1:ℝ))|m]) :
    (fun _ => 1-η)≤ᵐ[μ] μ[({ω | ∀ a,ω∈E a}.indicator (fun _ => (1:ℝ)))|m] := by
  have hp := conditional_finset_intersection_lower (mΩ:=mΩ) μ m hm E hE (fun _ => η/(b:ℝ)) Finset.univ (fun a _ => hprob a)
  have hb0 : (b:ℝ)≠0 := by exact_mod_cast hb.ne'
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hb0,
    Finset.mem_univ,forall_true_left] using hp

def residuePrefixCount (b a N : ℕ) : ℕ := (N-1-a)/b

theorem residue_prefix_mem (b a N j : ℕ) (hb : 0<b) :
    j<residuePrefixCount b a N ↔ a+(j+1)*b<N := by
  dsimp only [residuePrefixCount]
  rw [← Nat.succ_le_iff,Nat.le_div_iff_mul_le hb]
  have hp : 0<(j+1)*b := Nat.mul_pos (Nat.succ_pos _) hb
  simp only [Nat.succ_eq_add_one]
  omega

theorem residue_prefix_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (b N : ℕ) (hb : 0<b) :
    (∑ a∈Finset.range b,∑ j∈Finset.range (residuePrefixCount b a N),f (a+(j+1)*b))=
      ∑ t∈Finset.Ico b N,f t := by
  classical
  rw [Finset.sum_sigma']
  apply Finset.sum_bij (fun v _ => v.1+(v.2+1)*b)
  · intro v hv
    obtain ⟨ha,hj⟩ := Finset.mem_sigma.mp hv
    have ht := (residue_prefix_mem b v.1 N v.2 hb).1 (Finset.mem_range.mp hj)
    have hlo : b≤v.1+(v.2+1)*b := by
      have hm : b≤(v.2+1)*b := Nat.le_mul_of_pos_left b (Nat.succ_pos _)
      omega
    exact Finset.mem_Ico.mpr ⟨hlo,ht⟩
  · intro v hv w hw heq
    obtain ⟨hva,hvj⟩ := Finset.mem_sigma.mp hv
    obtain ⟨hwa,hwj⟩ := Finset.mem_sigma.mp hw
    have hmod := congrArg (fun t => t%b) heq
    simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (Finset.mem_range.mp hva),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hwa)] at hmod
    have hmul : (v.2+1)*b=(w.2+1)*b := by omega
    have hj := Nat.eq_of_mul_eq_mul_right hb hmul
    apply Sigma.ext hmod
    apply heq_of_eq
    omega
  · intro t ht
    obtain ⟨htb,htN⟩ := Finset.mem_Ico.mp ht
    have hdiv : 1≤t/b := (Nat.le_div_iff_mul_le hb).2 (by simpa using htb)
    have heq : t%b+((t/b-1)+1)*b=t := by
      rw [Nat.sub_add_cancel hdiv,Nat.mul_comm]
      exact Nat.mod_add_div t b
    refine ⟨⟨t%b,t/b-1⟩,?_,heq⟩
    apply Finset.mem_sigma.mpr
    exact ⟨Finset.mem_range.mpr (Nat.mod_lt _ hb),Finset.mem_range.mpr ((residue_prefix_mem b (t%b) N (t/b-1) hb).2 (heq.symm ▸ htN))⟩
  · intro _ _
    rfl


theorem residue_matrix_prefix_sum {d : ℕ} (D : ℕ → RLS.Mat d) (b : ℕ) (hb : 0<b)
    (E : ℝ) (hbound : ∀ a<b,∀ n,∑ j∈Finset.range n,D (a+(j+1)*b)≤E • (1:RLS.Mat d))
    (N : ℕ) :
    (∑ t∈Finset.Ico b N,D t)≤((b:ℝ)*E) • (1:RLS.Mat d) := by
  rw [← residue_prefix_sum D b N hb]
  calc
    _ ≤ ∑ _a∈Finset.range b,E • (1:RLS.Mat d) :=
      Finset.sum_le_sum fun a ha => hbound a (Finset.mem_range.mp ha) _
    _ = _ := by
      ext i j
      by_cases hij : i=j <;> simp [Matrix.smul_apply,Matrix.one_apply,hij,smul_eq_mul,nsmul_eq_mul]

theorem conditional_residue_matrix_assembly {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m≤mΩ)
    {d : ℕ} (D : ℕ → Ω → RLS.Mat d) (hD : ∀ t,Measurable[mΩ] (D t))
    (b : ℕ) (hb : 0<b) (E η : ℝ)
    (hprob : ∀ a : Fin b,(fun _ => 1-η/(b:ℝ))≤ᵐ[μ]
      μ[({ω | ∀ n,(∑ j∈Finset.range n,D (a.val+(j+1)*b) ω)≤E • (1:RLS.Mat d)}.indicator
        (fun _ => (1:ℝ)))|m]) :
    (fun _ => 1-η)≤ᵐ[μ]
      μ[({ω | ∀ N,(∑ t∈Finset.Ico b N,D t ω)≤((b:ℝ)*E) • (1:RLS.Mat d)}.indicator
        (fun _ => (1:ℝ)))|m] := by
  letI : MeasurableSpace Ω := mΩ
  let events : Fin b → Set Ω := fun a => {ω | ∀ n,(∑ j∈Finset.range n,D (a.val+(j+1)*b) ω)≤E • (1:RLS.Mat d)}
  let total : Set Ω := {ω | ∀ N,(∑ t∈Finset.Ico b N,D t ω)≤((b:ℝ)*E) • (1:RLS.Mat d)}
  have hev : ∀ a,MeasurableSet[mΩ] (events a) := by
    intro a
    simp only [events,setOf_forall]
    apply MeasurableSet.iInter
    intro n
    exact (GramCov.matrix_order_closed (E • (1:RLS.Mat d))).measurableSet.preimage
      (by
        apply measurable_pi_lambda
        intro i
        apply measurable_pi_lambda
        intro k
        simpa only [Matrix.sum_apply,Finset.sum_apply,Function.comp_apply] using
          (Finset.measurable_fun_sum (Finset.range n) fun j _ =>
            (measurable_pi_apply k).comp ((measurable_pi_apply i).comp (hD (a.val+(j+1)*b)))))
  have htotal : MeasurableSet[mΩ] total := by
    simp only [total,setOf_forall]
    apply MeasurableSet.iInter
    intro N
    exact (GramCov.matrix_order_closed (((b:ℝ)*E) • (1:RLS.Mat d))).measurableSet.preimage
      (by
        apply measurable_pi_lambda
        intro i
        apply measurable_pi_lambda
        intro k
        simpa only [Matrix.sum_apply,Finset.sum_apply,Function.comp_apply] using
          (Finset.measurable_fun_sum (Finset.Ico b N) fun t _ =>
            (measurable_pi_apply k).comp ((measurable_pi_apply i).comp (hD t))))
  have hi : MeasurableSet[mΩ] {ω | ∀ a,ω∈events a} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun a => hev a
  have hp := conditional_finite_residue_intersection (mΩ:=mΩ) μ m hm b hb η events hev hprob
  have hsub : {ω | ∀ a,ω∈events a}⊆total := by
    intro ω hω N
    apply residue_matrix_prefix_sum (fun t => D t ω) b hb E _ N
    intro a ha n
    exact hω ⟨a,ha⟩ n
  have hmono := condExp_mono (m:=m) ((integrable_const (μ:=μ) (1:ℝ)).indicator hi)
    ((integrable_const (μ:=μ) (1:ℝ)).indicator htotal)
    (Filter.Eventually.of_forall fun ω => by
      by_cases hω : ω∈{ω | ∀ a,ω∈events a}
      · rw [Set.indicator_of_mem hω,Set.indicator_of_mem (hsub hω)]
      · rw [Set.indicator_of_notMem hω]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  exact hp.trans hmono


theorem shifted_interval_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (b r N : ℕ) (hb : 0<b) :
    (∑ t∈Finset.Ico b (N-r),f (t+r))=∑ t∈Finset.Ico (b+r) N,f t := by
  classical
  apply Finset.sum_bij (fun t _ => t+r)
  · intro t ht
    simp only [Finset.mem_Ico] at ht ⊢
    omega
  · intro t ht u hu heq
    omega
  · intro t ht
    simp only [Finset.mem_Ico] at ht
    refine ⟨t-r,?_,by omega⟩
    simp only [Finset.mem_Ico]
    omega
  · intro _ _
    rfl

theorem conditional_shifted_residue_matrix_assembly {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m≤mΩ)
    {d : ℕ} (D : ℕ → Ω → RLS.Mat d) (hD : ∀ t,Measurable[mΩ] (D t))
    (b r : ℕ) (hb : 0<b) (E η : ℝ)
    (hprob : ∀ a : Fin b,(fun _ => 1-η/(b:ℝ))≤ᵐ[μ]
      μ[({ω | ∀ n,(∑ j∈Finset.range n,D (a.val+(j+1)*b+r) ω)≤E • (1:RLS.Mat d)}.indicator
        (fun _ => (1:ℝ)))|m]) :
    (fun _ => 1-η)≤ᵐ[μ]
      μ[({ω | ∀ N,(∑ t∈Finset.Ico (b+r) N,D t ω)≤((b:ℝ)*E) • (1:RLS.Mat d)}.indicator
        (fun _ => (1:ℝ)))|m] := by
  letI : MeasurableSpace Ω := mΩ
  have hp := conditional_residue_matrix_assembly μ m hm (fun t => D (t+r))
    (fun t => hD (t+r)) b hb E η hprob
  have heq : {ω | ∀ n,(∑ t∈Finset.Ico b n,D (t+r) ω)≤((b:ℝ)*E) • (1:RLS.Mat d)}=
      {ω | ∀ N,(∑ t∈Finset.Ico (b+r) N,D t ω)≤((b:ℝ)*E) • (1:RLS.Mat d)} := by
    ext ω
    constructor
    · intro h N
      simpa only [shifted_interval_sum (fun t => D t ω) b r N hb] using h (N-r)
    · intro h n
      have hh := h (n+r)
      rw [← shifted_interval_sum (fun t => D t ω) b r (n+r) hb,Nat.add_sub_cancel] at hh
      exact hh
  rwa [heq] at hp

end GramCov.SourceWeak
