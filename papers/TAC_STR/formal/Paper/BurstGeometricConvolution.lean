import Paper.BurstKernelHomogeneous
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Real Matrix
open scoped BigOperators
namespace GramCov.RecordMeasure

theorem finite_geometric_sum_bound (a : ℝ) (ha : 0≤a) (ha1 : a<1) (n : ℕ) :
    (∑j∈Finset.range (n+1),a^j)≤(1-a)⁻¹ := by
  have hs : HasSum (fun j : ℕ=>a^j) (1-a)⁻¹:=hasSum_geometric_of_abs_lt_one
    (by simpa only [abs_of_nonneg ha] using ha1)
  exact hs.summable.sum_le_tsum _ (fun j hj=>pow_nonneg ha j) |>.trans_eq hs.tsum_eq

-- latex/main.tex:1034-1055. A cascade of two actual geometric transients still has fixed geometric decay.
theorem finite_geometric_convolution_bound (a b : ℝ) (ha : 0<a) (ha1 : a<1)
    (hb : 0<b) (hb1 : b<1) :
    ∃ C ρ : ℝ,0<C ∧ 0<ρ ∧ ρ<1 ∧ ∀n : ℕ,
      (∑j∈Finset.range (n+1),a^j*b^(n-j))≤C*ρ^n := by
  let ρ:=(max a b+1)/2
  have haρ : a<ρ:=by dsimp [ρ];linarith [le_max_left a b,max_lt ha1 hb1]
  have hbρ : b<ρ:=by dsimp [ρ];linarith [le_max_right a b,max_lt ha1 hb1]
  have hρ : 0<ρ:=ha.trans haρ
  have hρ1 : ρ<1:=by dsimp [ρ];linarith [max_lt ha1 hb1]
  have hratio : a/ρ<1:=(div_lt_one hρ).mpr haρ
  let C:=(1-a/ρ)⁻¹
  have hC : 0<C:=inv_pos.mpr (by linarith)
  refine ⟨C,ρ,hC,hρ,hρ1,?_⟩
  intro n
  calc
    _≤∑j∈Finset.range (n+1),a^j*ρ^(n-j):=by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hbρ.le _) (pow_nonneg ha.le _)
    _=ρ^n*(∑j∈Finset.range (n+1),(a/ρ)^j):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j≤n:=by have hh:=Finset.mem_range.mp hj;omega
      have he : ρ^n=ρ^j*ρ^(n-j):=by rw [←pow_add,Nat.add_sub_of_le hjn]
      rw [he,div_pow]
      field_simp [hρ.ne']
      rw [←mul_pow]
      congr 1
      field_simp [hρ.ne']
    _≤ρ^n*C:=mul_le_mul_of_nonneg_left
      (finite_geometric_sum_bound (a/ρ) (div_nonneg ha.le hρ.le) hratio n) (pow_nonneg hρ.le n)
    _=C*ρ^n:=mul_comm _ _

end GramCov.RecordMeasure
