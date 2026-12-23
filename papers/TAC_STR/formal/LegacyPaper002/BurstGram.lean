import LegacyPaper002.BurstTriangular
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

theorem dot_square_coordinate_bound {m : ℕ} (x y : Vec m) :
    (x ⬝ᵥy)^2≤coordinateSquare x*coordinateSquare y := by
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

theorem triangular_vector_gram (d : ℕ) (C : ℝ) (hC : 0≤C) :
    ∃ D : ℝ,0<D ∧ ∀ (m : ℕ) (κ : ℝ),1≤κ → ∀ (U : ℝ) (a : ℕ → ℝ) (H X E : ℕ → Vec m),
      (∀ k,0<k → k<d → a k^2≤C*κ^k) →
      (∀ j<d,U • H j=(X j-E j)-∑ i∈Finset.range j,a (j-i) • (U • H i)) →
      ∀ v : Vec m,U^2*(∑ j∈Finset.range d,(H j ⬝ᵥv)^2)≤
        D*κ^(d-1)*((∑ j∈Finset.range d,(X j ⬝ᵥv)^2)+
          coordinateSquare v*(∑ j∈Finset.range d,coordinateSquare (E j))) := by
  obtain ⟨D,hD,hbound⟩ := triangular_inverse_energy d C hC
  refine ⟨2*D,by positivity,fun m κ hκ U a H X E ha hrec v => ?_⟩
  have hrec' : ∀ j<d,U*(H j ⬝ᵥv)=((X j-E j) ⬝ᵥv)-∑ i∈Finset.range j,a (j-i)*(U*(H i ⬝ᵥv)) := by
    intro j hj
    have hh := congrArg (fun z : Vec m => z ⬝ᵥv) (hrec j hj)
    simpa only [smul_dotProduct,sub_dotProduct,sum_dotProduct,smul_eq_mul] using hh
  have hb := hbound κ hκ a (fun j => U*(H j ⬝ᵥv)) (fun j => (X j-E j) ⬝ᵥv) ha hrec'
  have he : (∑ j∈Finset.range d,((X j-E j) ⬝ᵥv)^2)≤
      2*((∑ j∈Finset.range d,(X j ⬝ᵥv)^2)+coordinateSquare v*(∑ j∈Finset.range d,coordinateSquare (E j))) := by
    calc
      _≤∑ j∈Finset.range d,(2*(X j ⬝ᵥv)^2+2*coordinateSquare v*coordinateSquare (E j)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hcs := dot_square_coordinate_bound (E j) v
        rw [sub_dotProduct]
        nlinarith only [hcs,sq_nonneg ((X j ⬝ᵥv)+(E j ⬝ᵥv))]
      _=2*((∑ j∈Finset.range d,(X j ⬝ᵥv)^2)+coordinateSquare v*(∑ j∈Finset.range d,coordinateSquare (E j))) := by
        rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
        ring
  have hm := mul_le_mul_of_nonneg_left he (mul_nonneg hD.le (pow_nonneg (zero_le_one.trans hκ) (d-1)))
  have hleft : (∑ j∈Finset.range d,(U*(H j ⬝ᵥv))^2)=U^2*(∑ j∈Finset.range d,(H j ⬝ᵥv)^2) := by
    simp only [mul_pow,Finset.mul_sum]
  rw [hleft] at hb
  nlinarith only [hb,hm]

end Paper002.Moment.BurstWindow
