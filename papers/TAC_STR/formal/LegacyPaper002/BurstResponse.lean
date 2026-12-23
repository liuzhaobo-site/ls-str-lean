import LegacyPaper002.BurstGram
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

theorem finite_state_response {m : ℕ} (A : Mat m) (s f : ℕ → Vec m)
    (hrec : ∀ j,s (j+1)=A*ᵥs j+f j) (n : ℕ) :
    s n=A^n*ᵥs 0+∑ i∈Finset.range n,A^(n-1-i)*ᵥf i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hrec n,ih,Matrix.mulVec_add,Matrix.mulVec_sum]
    have hfirst : A*ᵥ(A^n*ᵥs 0)=A^(n+1)*ᵥs 0 := by rw [pow_succ',←Matrix.mulVec_mulVec]
    rw [hfirst,Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,Matrix.one_mulVec]
    have hsum : (∑ i∈Finset.range n,A*ᵥ(A^(n-1-i)*ᵥf i))=
        ∑ i∈Finset.range n,A^(n-i)*ᵥf i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Matrix.mulVec_mulVec,←pow_succ']
      congr 2
      have hh := Finset.mem_range.mp hi
      omega
    rw [hsum]
    abel

noncomputable def inputImpulse {m : ℕ} (A : Mat m) (B D : Vec m) : ℕ → Vec m
  | 0 => D
  | j+1 => A^j*ᵥB

theorem finite_input_response {m : ℕ} (A : Mat m) (B D : Vec m) (s : ℕ → Vec m)
    (u : ℕ → ℝ) (f : ℕ → Vec m) (hrec : ∀ j,s (j+1)=A*ᵥs j+u j • B+f j) (n : ℕ) :
    s n+u n • D=(∑ i∈Finset.range (n+1),u i • inputImpulse A B D (n-i))+
      (A^n*ᵥs 0+∑ i∈Finset.range n,A^(n-1-i)*ᵥf i) := by
  have hs := finite_state_response A s (fun i => u i • B+f i) (by intro j;simpa only [add_assoc] using hrec j) n
  rw [hs]
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,Finset.sum_add_distrib]
  rw [Finset.sum_range_succ]
  rw [Nat.sub_self,show inputImpulse A B D 0=D from rfl]
  have he : (∑ i∈Finset.range n,u i • (A^(n-1-i)*ᵥB))=
      ∑ i∈Finset.range n,u i • inputImpulse A B D (n-i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hni : n-i=(n-1-i)+1 := by have hh := Finset.mem_range.mp hi;omega
    rw [hni,inputImpulse]
  rw [he]
  abel

end Paper002.Moment.BurstWindow
