import Paper.RetainedPerturbation
import Paper.ConditionalSeries
set_option autoImplicit false
namespace GramCov.ScoreComparison
open Matrix RLS Real MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators MatrixOrder ProbabilityTheory

theorem retained_before_sum {Ω : Type*} {a d : ℕ}
    (R : ℕ → Ω → Matrix (Fin a) (Fin d) ℝ) (rows : ℕ → Ω → Vec d)
    (H D : Ω → ℝ) (C : ℝ) (τ : Ω → WithTop ℕ) (w : ℕ → Ω → ℝ)
    (ω : Ω)
    (hbudget : ∀n : ℕ,(n:WithTop ℕ)≤τ ω→
      (∑j∈Finset.range n,‖WithLp.toLp 2 (rows j ω)‖^2)≤C*(D ω+Real.log (1+(n:ℝ)/H ω)))
    (hs : Summable (fun (t : ℕ)=>‖WithLp.toLp 2
      (retainedScore R rows H D C (fun j ω=>(j:WithTop ℕ)<τ ω) w t ω)‖^2)) :
    ∀N : ℕ,(N:WithTop ℕ)≤τ ω→
      (∑t∈Finset.range N,‖WithLp.toLp 2 (R t ω *ᵥ(∑j∈Finset.range t,w j ω •rows j ω))‖^2)≤
      ∑'t : ℕ,‖WithLp.toLp 2 (retainedScore R rows H D C (fun j ω=>(j:WithTop ℕ)<τ ω) w t ω)‖^2 := by
  intro N hN
  have he (t : ℕ) (ht : t<N):
      retainedScore R rows H D C (fun j ω=>(j:WithTop ℕ)<τ ω) w t ω=
        R t ω *ᵥ(∑j∈Finset.range t,w j ω •rows j ω):=by
    apply retained_score_agrees
    · intro j hj
      have hjN:j<N:=hj.trans ht
      have hjc:(j:WithTop ℕ)<(N:WithTop ℕ):=by exact_mod_cast hjN
      exact hjc.trans_le hN
    · intro j hj
      have hjN:j+1≤N:=(Nat.succ_le_of_lt hj).trans ht.le
      exact hbudget (j+1) ((show ((j+1:ℕ):WithTop ℕ)≤(N:WithTop ℕ) by exact_mod_cast hjN).trans hN)
  calc _=∑t∈Finset.range N,‖WithLp.toLp 2 (retainedScore R rows H D C (fun j ω=>(j:WithTop ℕ)<τ ω) w t ω)‖^2:=by
         apply Finset.sum_congr rfl
         intro t ht
         rw [he t (Finset.mem_range.mp ht)]
       _≤_:=hs.sum_le_tsum (Finset.range N) (fun t _=>sq_nonneg _)

theorem stopped_before_sum {Ω : Type*} (u : ℕ → Ω → ℝ) (G : Set Ω) (τ : Ω → WithTop ℕ)
    (ω : Ω) (hG : ω∈G) (hun : ∀t,0≤u t ω)
    (hs : Summable (fun (t : ℕ)=>{ω|ω∈G ∧ (t:WithTop ℕ)<τ ω}.indicator (u t) ω)) :
    ∀N : ℕ,(N:WithTop ℕ)≤τ ω→(∑t∈Finset.range N,u t ω)≤
      ∑'t : ℕ,{ω|ω∈G ∧ (t:WithTop ℕ)<τ ω}.indicator (u t) ω := by
  classical
  intro N hN
  calc _=∑t∈Finset.range N,{ω|ω∈G ∧ (t:WithTop ℕ)<τ ω}.indicator (u t) ω:=by
         apply Finset.sum_congr rfl
         intro t ht
         have htc:(t:WithTop ℕ)<(N:WithTop ℕ):=by exact_mod_cast (Finset.mem_range.mp ht)
         rw [Set.indicator_of_mem (show ω∈{ω|ω∈G ∧ (t:WithTop ℕ)<τ ω} from ⟨hG,htc.trans_le hN⟩)]
       _≤_:=hs.sum_le_tsum (Finset.range N) (fun t _=>by
         by_cases hh:ω∈G ∧ (t:WithTop ℕ)<τ ω
         · simpa [hh] using hun t
         · simp [hh])

end GramCov.ScoreComparison
