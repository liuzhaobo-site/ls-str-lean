import Paper.BurstKernelInformation
import LegacyPaper002.BurstOrthogonal
import Paper.InitialEnergy
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

theorem projection_norm_partition {d : ℕ} (P : Mat d) (hPs : Pᵀ=P) (hPi : P*P=P) (x : Vec d) :
    ‖WithLp.toLp 2 (x-P*ᵥx)‖^2+‖WithLp.toLp 2 (P*ᵥx)‖^2=‖WithLp.toLp 2 x‖^2 := by
  have hs : (1-P)ᵀ=1-P := by rw [Matrix.transpose_sub,Matrix.transpose_one,hPs]
  have hi : (1-P)*(1-P)=1-P := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hPi]
    abel
  have he := GramCov.projection_squared_norm (1-P) hs hi x
  simp only [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub] at he
  rw [he,GramCov.projection_squared_norm P hPs hPi]
  have hx : x ⬝ᵥx=‖WithLp.toLp 2 x‖^2 := by
    rw [←Paper002.coordinate_square_euclidean]
    simp only [coordinateSquare,dotProduct,pow_two]
  rw [hx]
  ring

theorem positive_quadratic_difference_upper {d : ℕ} (M : Mat d) (hM : M.PosSemidef) (x y : Vec d) :
    (x-y) ⬝ᵥ(M*ᵥ(x-y))≤2*(x ⬝ᵥ(M*ᵥx))+2*(y ⬝ᵥ(M*ᵥy)) := by
  have hp := hM.2 (x+y)
  simp only [star_trivial,Matrix.mulVec_add,add_dotProduct,dotProduct_add] at hp
  simp only [Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub]
  linarith

-- Source: latex/main.tex:988: combine information on K with a Q projection.
theorem kernel_projection_information_lower {d : ℕ}
    (P M : Mat d) (hPs : Pᵀ=P) (hPi : P*P=P) (hM : M.PosSemidef)
    (a b n J : ℝ) (ha : 0<a) (hb : 0≤b) (hn : 0<n) (hJ : 0≤J)
    (hkernel : ∀ x : Vec d,a*n*‖WithLp.toLp 2 (x-P*ᵥx)‖^2≤(x-P*ᵥx) ⬝ᵥ(M*ᵥ(x-P*ᵥx)))
    (hupper : ∀ x : Vec d,x ⬝ᵥ(M*ᵥx)≤b*n*‖WithLp.toLp 2 x‖^2) :
    ∀ x : Vec d,(a/(2+a+2*b))*min n J*‖WithLp.toLp 2 x‖^2≤
      x ⬝ᵥ(M*ᵥx)+J*(x ⬝ᵥ(P*ᵥx)) := by
  intro x
  let t := min n J/n
  have ht0 : 0≤t := div_nonneg (le_min hn.le hJ) hn.le
  have ht1 : t≤1 := (div_le_one hn).mpr (min_le_left n J)
  have htn : t*n=min n J := div_mul_cancel₀ _ hn.ne'
  have hMx : 0≤x ⬝ᵥ(M*ᵥx) := by simpa only [star_trivial] using hM.2 x
  have hq := positive_quadratic_difference_upper M hM x (P*ᵥx)
  have hku : a*n*‖WithLp.toLp 2 (x-P*ᵥx)‖^2≤
      2*(x ⬝ᵥ(M*ᵥx))+2*(b*n*‖WithLp.toLp 2 (P*ᵥx)‖^2) := by
    linarith only [hkernel x,hq,hupper (P*ᵥx)]
  have hm := mul_le_mul_of_nonneg_left hku ht0
  have hscaled : a*min n J*‖WithLp.toLp 2 (x-P*ᵥx)‖^2≤
      2*t*(x ⬝ᵥ(M*ᵥx))+2*b*min n J*‖WithLp.toLp 2 (P*ᵥx)‖^2 := by
    calc
      _=t*(a*n*‖WithLp.toLp 2 (x-P*ᵥx)‖^2) := by rw [←htn];ring
      _≤t*(2*(x ⬝ᵥ(M*ᵥx))+2*(b*n*‖WithLp.toLp 2 (P*ᵥx)‖^2)) := hm
      _=_ := by rw [←htn];ring
  have htM := mul_le_mul_of_nonneg_right ht1 hMx
  have hlower : a*min n J*‖WithLp.toLp 2 x‖^2≤
      2*(x ⬝ᵥ(M*ᵥx))+(a+2*b)*min n J*‖WithLp.toLp 2 (P*ᵥx)‖^2 := by
    rw [←projection_norm_partition P hPs hPi x]
    nlinarith only [hscaled,htM]
  have hproj0 : 0≤‖WithLp.toLp 2 (P*ᵥx)‖^2 := sq_nonneg _
  have hQ := mul_le_mul_of_nonneg_right (min_le_right n J)
    (mul_nonneg (by positivity : 0≤a+2*b) hproj0)
  have htotal : a*min n J*‖WithLp.toLp 2 x‖^2≤
      (2+a+2*b)*(x ⬝ᵥ(M*ᵥx)+J*‖WithLp.toLp 2 (P*ᵥx)‖^2) := by
    have hMx' := mul_nonneg (show 0≤a+2*b by positivity) hMx
    have hQ' := mul_nonneg (by norm_num : (0:ℝ)≤2) (mul_nonneg hJ hproj0)
    nlinarith only [hlower,hQ,hMx',hQ']
  have hC : 0<2+a+2*b := by positivity
  rw [←GramCov.projection_squared_norm P hPs hPi x]
  have he : a/(2+a+2*b)*min n J*‖WithLp.toLp 2 x‖^2=
      (a*min n J*‖WithLp.toLp 2 x‖^2)/(2+a+2*b) := by ring
  rw [he]
  exact (div_le_iff₀ hC).mpr (by nlinarith only [htotal])

end Paper002.Moment.BurstWindow
