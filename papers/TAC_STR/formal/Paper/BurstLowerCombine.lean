import Paper.BurstKernelCombine
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

-- Source: latex/main.tex:984-990. Fixed constants precede all matrices/scales.
theorem kernel_burst_information_lower (a b K α : ℝ) (ha : 0<a) (hb : 0≤b)
    (hK : 0≤K) (hα : 0<α) :
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ (d : ℕ) (P M X G : Mat d),
      Pᵀ=P → P*P=P → M.PosSemidef → X.PosSemidef →
      ∀ n J E : ℝ,0<n → 0≤J → 0≤E →
      (∀ x : Vec d,a*n*‖WithLp.toLp 2 (x-P*ᵥx)‖^2≤(x-P*ᵥx) ⬝ᵥ(M*ᵥ(x-P*ᵥx))) →
      (∀ x : Vec d,x ⬝ᵥ(M*ᵥx)≤b*n*‖WithLp.toLp 2 x‖^2) →
      (∀ x : Vec d,α*(x ⬝ᵥ(P*ᵥx))≤x ⬝ᵥ(G*ᵥx)) →
      (∀ x : Vec d,J*(x ⬝ᵥ(G*ᵥx))≤K*(x ⬝ᵥ(X*ᵥx))+E*‖WithLp.toLp 2 x‖^2) →
      ∀ x : Vec d,c*(min n J*‖WithLp.toLp 2 x‖^2+J*(x ⬝ᵥ(P*ᵥx)))≤
        x ⬝ᵥ((M+X)*ᵥx)+C*E*‖WithLp.toLp 2 x‖^2 := by
  let k := a/(2+a+2*b)
  let D := 1+K/α
  have hk : 0<k := by dsimp [k];positivity
  have hD : 0<D := by dsimp [D];positivity
  have hka : 0≤K/α := div_nonneg hK hα.le
  refine ⟨min k 1/(2*D),1/(α*D),by positivity,by positivity,?_⟩
  intro d P M X G hPs hPi hM hX n J E hn hJ hE hkernel hupper hG hburst x
  let A := x ⬝ᵥ(M*ᵥx)
  let B := x ⬝ᵥ(X*ᵥx)
  let Q := x ⬝ᵥ(P*ᵥx)
  let R := ‖WithLp.toLp 2 x‖^2
  have hA : 0≤A := by simpa only [A,star_trivial] using hM.2 x
  have hB : 0≤B := by simpa only [B,star_trivial] using hX.2 x
  have hQ : 0≤Q := by
    change 0≤x ⬝ᵥ(P*ᵥx)
    rw [←GramCov.projection_squared_norm P hPs hPi x]
    exact sq_nonneg _
  have hR : 0≤R := sq_nonneg _
  have hJQ : J*Q≤K/α*B+E/α*R := by
    have hs := mul_le_mul_of_nonneg_left (hG x) hJ
    have hb' := hburst x
    have he : K/α*B+E/α*R=(K*B+E*R)/α := by ring
    rw [he]
    apply (le_div_iff₀ hα).mpr
    dsimp only [Q,B,R]
    nlinarith only [hs,hb']
  have hproj : k*min n J*R≤A+J*Q :=
    kernel_projection_information_lower P M hPs hPi hM a b n J ha hb hn hJ hkernel hupper x
  have hDtotal : A+(K/α)*B≤D*(A+B) := by
    have hp := mul_nonneg hka hA
    dsimp only [D]
    nlinarith only [hp,hB]
  have hDnoise : (K/α)*B≤D*(A+B) := by
    exact (le_add_of_nonneg_left hA).trans hDtotal
  have hmain : k*min n J*R≤D*(A+B)+(E/α)*R := by
    nlinarith only [hproj,hJQ,hDtotal]
  have hside : J*Q≤D*(A+B)+(E/α)*R := by
    exact hJQ.trans (add_le_add_right hDnoise _)
  have hsm1 := mul_le_mul_of_nonneg_right (min_le_left k 1) (mul_nonneg (le_min hn.le hJ) hR)
  have hsm2 := mul_le_mul_of_nonneg_right (min_le_right k 1) (mul_nonneg hJ hQ)
  have hsum : min k 1*(min n J*R+J*Q)≤2*D*(A+B)+2*(E/α)*R := by
    nlinarith only [hsm1,hsm2,hmain,hside]
  have hdivide := div_le_div_of_nonneg_right hsum (show 0≤2*D by positivity)
  have he : (2*D*(A+B)+2*(E/α)*R)/(2*D)=A+B+(1/(α*D))*E*R := by
    field_simp
  rw [he] at hdivide
  have hl : min k 1/(2*D)*(min n J*R+J*Q)=min k 1*(min n J*R+J*Q)/(2*D) := by ring
  rw [hl]
  simpa only [A,B,Q,R,Matrix.add_mulVec,dotProduct_add] using hdivide

end Paper002.Moment.BurstWindow
