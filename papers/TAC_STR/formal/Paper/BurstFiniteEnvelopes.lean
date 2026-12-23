import Paper.EuclideanOperator
import Mathlib.Data.Finset.Max
set_option autoImplicit false
open Real Matrix
open scoped BigOperators
namespace GramCov.RecordMeasure

theorem finite_geometric_envelope_constants {ι : Type*} [Fintype ι]
    (C ρ : ι → ℝ) (hC : ∀i,0<C i) (hρ : ∀i,0<ρ i) (hρ1 : ∀i,ρ i<1) :
    ∃ K a : ℝ,0<K ∧ 0<a ∧ a<1 ∧ ∀i,C i≤K ∧ ρ i≤a := by
  classical
  by_cases hi : Nonempty ι
  · letI : Nonempty ι:=hi
    obtain ⟨j,hj,hCmax⟩:=Finset.exists_max_image (Finset.univ : Finset ι) C Finset.univ_nonempty
    obtain ⟨k,hk,hρmax⟩:=Finset.exists_max_image (Finset.univ : Finset ι) ρ Finset.univ_nonempty
    exact ⟨C j,ρ k,hC j,hρ k,hρ1 k,fun i=>⟨hCmax i (Finset.mem_univ i),hρmax i (Finset.mem_univ i)⟩⟩
  · haveI : IsEmpty ι:=not_nonempty_iff.mp hi
    exact ⟨1,1/2,by norm_num,by norm_num,by norm_num,fun i=>isEmptyElim i⟩

theorem finite_block_norm_bound {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀i,Fintype (κ i)]
    (x : (i : ι) → κ i → ℝ) (A : ℝ) (hA : 0≤A)
    (hx : ∀i,‖WithLp.toLp 2 (x i)‖≤A) :
    ‖WithLp.toLp 2 (fun j : Σi,κ i=>x j.1 j.2)‖≤((Fintype.card ι:ℝ)+1)*A := by
  let n:ℝ:=Fintype.card ι
  have hn : 0≤n:=Nat.cast_nonneg _
  have hs : ‖WithLp.toLp 2 (fun j : Σi,κ i=>x j.1 j.2)‖^2≤n*A^2:=by
    simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_sigma]
    calc
      _≤∑ _i : ι,A^2:=by
        apply Finset.sum_le_sum
        intro i hi
        have h:=pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
        simpa only [EuclideanSpace.norm_sq_eq] using h
      _=_:=by simp [n]
  have hcoef : n≤(n+1)^2:=by nlinarith [sq_nonneg n]
  have hm:=mul_le_mul_of_nonneg_right hcoef (sq_nonneg A)
  have hp : 0≤(n+1)*A:=mul_nonneg (by linarith) hA
  nlinarith only [hs,hm,hp,norm_nonneg (WithLp.toLp 2 (fun j : Σi,κ i=>x j.1 j.2))]

theorem finite_coordinate_norm_bound {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (A : ℝ) (hA : 0≤A) (hx : ∀i,|x i|≤A) :
    ‖WithLp.toLp 2 x‖≤((Fintype.card ι:ℝ)+1)*A := by
  let n:ℝ:=Fintype.card ι
  have hn : 0≤n:=Nat.cast_nonneg _
  have hs : ‖WithLp.toLp 2 x‖^2≤n*A^2:=by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _≤∑_i : ι,A^2:=by
        apply Finset.sum_le_sum
        intro i hi
        exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      _=_:=by simp [n]
  have hcoef : n≤(n+1)^2:=by nlinarith [sq_nonneg n]
  have hm:=mul_le_mul_of_nonneg_right hcoef (sq_nonneg A)
  have hp : 0≤(n+1)*A:=mul_nonneg (by linarith) hA
  nlinarith only [hs,hm,hp,norm_nonneg (WithLp.toLp 2 x)]

end GramCov.RecordMeasure
