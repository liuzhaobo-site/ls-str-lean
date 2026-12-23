import Paper.BurstKernelHomogeneous
set_option autoImplicit false
open Real Matrix
open scoped BigOperators
namespace GramCov.RecordMeasure

theorem finite_geometric_lag_bound (ρ : ℝ) (hρ : 0<ρ) (d : ℕ) :
    ∃ D : ℝ,0<D ∧ ∀ N i : ℕ,i<d → i<N → ρ^(N-i-1)≤D*ρ^N := by
  let D:=1+∑j∈Finset.range d,(ρ^(j+1))⁻¹
  have hD : 0<D:=by dsimp [D];positivity
  refine ⟨D,hD,?_⟩
  intro N i hid hiN
  have hi : (ρ^(i+1))⁻¹≤D:=by
    have hh : (ρ^(i+1))⁻¹≤∑j∈Finset.range d,(ρ^(j+1))⁻¹:=
      Finset.single_le_sum (f:=fun j : ℕ=>(ρ^(j+1))⁻¹) (fun j hj=>by positivity) (Finset.mem_range.mpr hid)
    dsimp only [D]
    linarith
  have he : ρ^(N-i-1)=ρ^N/(ρ^(i+1)):=by
    apply (eq_div_iff (pow_ne_zero _ hρ.ne')).mpr
    rw [←pow_add]
    congr 1
    omega
  rw [he,div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left hi (pow_nonneg hρ.le N)).trans_eq (mul_comm _ _)

end GramCov.RecordMeasure
