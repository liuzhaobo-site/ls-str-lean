import Paper.BurstBoundaryEndpoint
import Paper.BurstGeometricConvolution
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real Matrix Polynomial PowerSeries Paper002
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.SourceWeak

-- latex/main.tex:1034-1055. The actual stable record output preserves geometric initial decay under a physical input envelope.
theorem stable_boundary_output_envelope (P B : ℝ[X])
    (hmin : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0)
    (c : ℕ → ℝ) (hc : (B:PowerSeries ℝ)*PowerSeries.mk c=(P:PowerSeries ℝ))
    (a K b : ℝ) (ha : 0<a) (ha1 : a<1) (hK : 0≤K)
    (hcgeom : ∀j : ℕ,|c j|≤K*a^j) (hb : 0<b) (hb1 : b<1) :
    ∃ C ρ : ℝ,0<C ∧ 0<ρ ∧ ρ<1 ∧ ∀(h y : ℤ → ℝ) (H L : ℝ) (T : ℕ),
      0≤H → 0≤L →
      (∀n : ℕ,polynomialFilter B y (n:ℤ)=polynomialFilter P h (n:ℤ)) →
      (∀n<T,|h (n:ℤ)|≤H*b^n+L) → ∀n<T,
      |y (n:ℤ)|≤C*ρ^n*(‖WithLp.toLp 2 (boundaryState P B h y 0)‖+H)+C*L := by
  obtain ⟨C₀,ρ₀,hC₀,hρ₀,hρ₀1,hout⟩:=stable_boundary_output_endpoint P B hmin
  obtain ⟨C₁,ρ₁,hC₁,hρ₁,hρ₁1,hconv⟩:=finite_geometric_convolution_bound a b ha ha1 hb hb1
  let ρ:=max ρ₀ ρ₁
  let C:=1+C₀+K*C₁+K*(1-a)⁻¹
  have hρ : 0<ρ:=hρ₀.trans_le (le_max_left _ _)
  have hρ1 : ρ<1:=max_lt hρ₀1 hρ₁1
  have hinv : 0<(1-a)⁻¹:=inv_pos.mpr (by linarith)
  have hC : 0<C:=by dsimp [C];positivity
  have hC0 : C₀≤C:=by dsimp [C];nlinarith [mul_nonneg hK hC₁.le,mul_nonneg hK hinv.le]
  have hC1 : K*C₁≤C:=by dsimp [C];nlinarith [mul_nonneg hK hinv.le]
  have hC2 : K*(1-a)⁻¹≤C:=by dsimp [C];nlinarith [mul_nonneg hK hC₁.le]
  refine ⟨C,ρ,hC,hρ,hρ1,?_⟩
  intro h y H L T hH hL heq hh n hn
  have hs : |∑j∈Finset.range (n+1),c j*h ((n-j:ℕ):ℤ)|≤
      K*H*C₁*ρ₁^n+K*L*(1-a)⁻¹ := by
    calc
      _≤∑j∈Finset.range (n+1),|c j| * |h ((n-j:ℕ):ℤ)|:=by
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j=>c j*h ((n-j:ℕ):ℤ)) (Finset.range (n+1))
      _≤∑j∈Finset.range (n+1),(K*a^j)*(H*b^(n-j)+L):=by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul (hcgeom j) (hh (n-j) (by omega)) (abs_nonneg _) (mul_nonneg hK (pow_nonneg ha.le _))
      _=K*H*(∑j∈Finset.range (n+1),a^j*b^(n-j))+K*L*(∑j∈Finset.range (n+1),a^j):=by
        rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _≤K*H*(C₁*ρ₁^n)+K*L*(1-a)⁻¹:=add_le_add
        (mul_le_mul_of_nonneg_left (hconv n) (mul_nonneg hK hH))
        (mul_le_mul_of_nonneg_left (finite_geometric_sum_bound a ha.le ha1 n) (mul_nonneg hK hL))
      _=_:=by ring
  have hb₀:=hout c hc h y heq n
  have hp₀:=pow_le_pow_left₀ hρ₀.le (le_max_left ρ₀ ρ₁) n
  have hp₁:=pow_le_pow_left₀ hρ₁.le (le_max_right ρ₀ ρ₁) n
  let I:=‖WithLp.toLp 2 (boundaryState P B h y 0)‖
  have hI : 0≤I:=norm_nonneg _
  have hh₀ : C₀*ρ₀^n*I≤C*ρ^n*I:=by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hC0 hp₀ (pow_nonneg hρ₀.le n) hC.le) hI
  have hh₁ : K*H*C₁*ρ₁^n≤C*ρ^n*H:=by
    have hg:=mul_le_mul (show K*C₁≤C from hC1) hp₁ (pow_nonneg hρ₁.le n) hC.le
    have hm:=mul_le_mul_of_nonneg_right hg hH
    nlinarith only [hm]
  have hh₂:=mul_le_mul_of_nonneg_right hC2 hL
  nlinarith only [hb₀,hs,hh₀,hh₁,hh₂]

end GramCov.RecordMeasure
