import Paper.BurstKernelCombine
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

-- latex/main.tex:1017-1024, (C.5), lower bound. The constants precede all scales and matrices.
theorem transition_information_lower (a b K : ℝ) (ha : 0<a) (hb : 0<b) (hK : 0≤K) :
    ∃ c : ℝ,0<c ∧ ∀ (d : ℕ) (P M S : Mat d),
      Pᵀ=P → P*P=P → S.PosSemidef →
      ∀ L J Λ t D : ℝ,0≤L → 0≤J → 1≤Λ → 0≤t → t≤J*Λ →
      0≤D → D≤a*L/2 →
      (∀ x : Vec d,a*(L*‖WithLp.toLp 2 x‖^2+J*‖WithLp.toLp 2 (P*ᵥx)‖^2)≤x ⬝ᵥ(M*ᵥx)) →
      (∀ x : Vec d,x ⬝ᵥ(S*ᵥx)≤K*J*Λ*‖WithLp.toLp 2 x‖^2) →
      (∀ x : Vec d,(b*t-D)*‖WithLp.toLp 2 (x-P*ᵥx)‖^2≤
        (x-P*ᵥx) ⬝ᵥ(S*ᵥ(x-P*ᵥx))) →
      ∀ x : Vec d,c*(L+t/Λ)*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ((M+S)*ᵥx) := by
  let δ := min (1/2) (a/(4*(K+1)))
  have hδ : 0<δ := by dsimp [δ];positivity
  have hδh : δ≤1/2 := min_le_left _ _
  have hδK : 2*δ*K≤a/2 := by
    have hden : 0<4*(K+1) := by positivity
    have hm := (le_div_iff₀ hden).mp (min_le_right (1/2:ℝ) (a/(4*(K+1))))
    change δ*(4*(K+1))≤a at hm
    nlinarith [mul_nonneg hδ.le hK]
  refine ⟨min (a/2) (min (δ*b) (a/2)),by positivity,?_⟩
  intro d P M S hPs hPi hS L J Λ t D hL hJ hΛ ht htJ hD hDL hM hupper hkernel x
  let A := x ⬝ᵥ(M*ᵥx)
  let B := x ⬝ᵥ(S*ᵥx)
  let Q := ‖WithLp.toLp 2 (P*ᵥx)‖^2
  let H := ‖WithLp.toLp 2 (x-P*ᵥx)‖^2
  let R := ‖WithLp.toLp 2 x‖^2
  have hQ : 0≤Q := sq_nonneg _
  have hH : 0≤H := sq_nonneg _
  have hR : 0≤R := sq_nonneg _
  have hsplit : H+Q=R := projection_norm_partition P hPs hPi x
  have hB : 0≤B := by simpa only [B,star_trivial] using hS.2 x
  have hΛ0 : 0<Λ := by linarith
  have hratio : 0≤δ/Λ := div_nonneg hδ.le hΛ0.le
  have hratio2 : 2*(δ/Λ)≤1 := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hΛ0).mpr
    nlinarith only [hδh,hΛ]
  have hdiff := positive_quadratic_difference_upper S hS x (P*ᵥx)
  have hraw : (b*t-D)*H≤2*B+2*(K*J*Λ*Q) := by
    exact (hkernel x).trans (hdiff.trans (by
      dsimp only [B,Q]
      linarith only [hupper (P*ᵥx)]))
  have hs := mul_le_mul_of_nonneg_left hraw hratio
  have hscale : δ*b*(t/Λ)*H≤2*(δ/Λ)*B+2*δ*K*J*Q+(δ/Λ)*D*H := by
    have he : (δ/Λ)*(K*J*Λ*Q)=δ*K*J*Q := by field_simp
    have he₁ : (δ/Λ)*((b*t-D)*H)=δ*b*(t/Λ)*H-(δ/Λ)*D*H := by ring
    have he₂ : (δ/Λ)*(2*B+2*(K*J*Λ*Q))=2*(δ/Λ)*B+2*δ*K*J*Q := by
      rw [mul_add,show (δ/Λ)*(2*(K*J*Λ*Q))=2*((δ/Λ)*(K*J*Λ*Q)) by ring,he]
      ring
    rw [he₁,he₂] at hs
    linarith only [hs]
  have hboundedB := mul_le_mul_of_nonneg_right hratio2 hB
  have hboundedQ := mul_le_mul_of_nonneg_right hδK (mul_nonneg hJ hQ)
  have hratio1 : δ/Λ≤1 := by linarith
  have hscaledD : (δ/Λ)*D≤a*L/2 :=
    (mul_le_of_le_one_left hD hratio1).trans hDL
  have hboundedD := mul_le_mul_of_nonneg_right hscaledD hH
  have hsplitL : a/2*L*H+a/2*L*Q=a/2*L*R := by rw [←hsplit];ring
  have hmain : a/2*L*R+a/2*J*Q+δ*b*(t/Λ)*H≤A+B := by
    have hMr : a*(L*R+J*Q)≤A := hM x
    nlinarith only [hMr,hscale,hboundedB,hboundedQ,hboundedD,hsplitL,
      mul_nonneg (mul_nonneg (div_nonneg ha.le (show (0:ℝ)≤2 by norm_num)) hL) hQ]
  have htΛ : t/Λ≤J := (div_le_iff₀ hΛ0).mpr htJ
  have hqtime := mul_le_mul_of_nonneg_right htΛ (mul_nonneg (div_nonneg ha.le (show (0:ℝ)≤2 by norm_num)) hQ)
  let c := min (a/2) (min (δ*b) (a/2))
  have hcL : c*L*R≤a/2*L*R := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (show c≤a/2 from min_le_left _ _) (mul_nonneg hL hR)
  have hcH : c*(t/Λ)*H≤δ*b*(t/Λ)*H := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (show c≤δ*b from (min_le_right _ _).trans (min_le_left _ _))
      (mul_nonneg (div_nonneg ht hΛ0.le) hH)
  have hcQ : c*(t/Λ)*Q≤a/2*(t/Λ)*Q := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (show c≤a/2 from (min_le_right _ _).trans (min_le_right _ _))
      (mul_nonneg (div_nonneg ht hΛ0.le) hQ)
  change c*(L+t/Λ)*R≤_
  simp only [Matrix.add_mulVec,dotProduct_add]
  change c*(L+t/Λ)*R≤A+B
  calc
    _=c*L*R+c*(t/Λ)*H+c*(t/Λ)*Q := by rw [←hsplit];ring
    _≤A+B := by nlinarith only [hmain,hqtime,hcL,hcH,hcQ]

end Paper002.Moment.BurstWindow
