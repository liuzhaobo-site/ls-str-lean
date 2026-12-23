import LegacyPaper002.TerminalMoment
namespace TAC.MartingaleBounds
open Paper002.Moment Real Filter
open scoped ENNReal Topology
set_option maxHeartbeats 1600000

-- main.tex 675–684. Optimize the one-step bound over a countable set of scales.
noncomputable def highWeight (p : ℝ) := 1 + taylorConstant p * (3 + 2*(4:ℝ)^(p/2))
noncomputable def stepWeight (p : ℝ) := ENNReal.ofReal (highWeight p)
theorem weight_finite (p : ℝ) : stepWeight p ≠ ⊤ := ENNReal.ofReal_ne_top

theorem high_real (p : ℝ) (hp : 2 < p) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (H : ∀ n : ℕ, c ≤ (1+taylorConstant p / ((n:ℝ)+1)^2)*a^(p/2) +
      taylorConstant p / ((n:ℝ)+1)^2 * (((n:ℝ)+1)^p + ((n:ℝ)+1)^2)*b^(p/2)) :
    c ≤ (a + highWeight p*b)^(p/2) := by
  let r := p/2
  let T := taylorConstant p
  have ht : 0 < T := taylor_constant_pos p hp
  have hr : 1 ≤ r := by unfold r; linarith
  have hr0 : 0 < r := by linarith
  have hw : highWeight p = 1 + T*(3+2*4^r) := rfl
  have hW : 1+3*T ≤ highWeight p := by
    rw [hw]; linarith only [mul_nonneg ht.le (show (0:ℝ) ≤ 4^r by positivity)]
  have hw1 : 1 ≤ highWeight p := by linarith
  by_cases hz : b = 0
  · subst b
    simp only [Real.zero_rpow (show p/2 ≠ 0 from hr0.ne'),mul_zero,add_zero] at H ⊢
    have hu : Tendsto (fun n : ℕ => ((n:ℝ)+1)^2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (fun n => by simp) tendsto_natCast_atTop_atTop)
    have hv := (tendsto_const_nhds (x:=(1:ℝ)) |>.add (tendsto_const_nhds (x:=T) |>.div_atTop hu)).mul
      (tendsto_const_nhds (x:=a^r))
    simpa using ge_of_tendsto hv (Eventually.of_forall H)
  have hb' := lt_of_le_of_ne hb (Ne.symm hz)
  by_cases h : a ≤ b
  · have hu := H 0
    simp only [Nat.cast_zero,zero_add,one_pow,Real.one_rpow,div_one] at hu
    refine hu.trans ?_
    have h1 : (1+3*T)*b^r ≤ ((1+3*T)*b)^r := by
      rw [Real.mul_rpow (by positivity) hb]
      exact mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le (by linarith) hr) (by positivity)
    apply le_trans _ (h1.trans (Real.rpow_le_rpow (by positivity)
      ((mul_le_mul_of_nonneg_right hW hb).trans (le_add_of_nonneg_left ha)) hr0.le))
    linarith only [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha h hr0.le)
      (show 0 ≤ 1+T by positivity)]
  have ha' : 0 < a := hb'.trans (lt_of_not_ge h)
  let u := √(a/b)
  let n := ⌊u⌋₊
  let N := (n:ℝ)+1
  have hu : 1 ≤ u := Real.one_le_sqrt.mpr (by rw [le_div_iff₀ hb']; linarith)
  have hn : u ≤ N := (Nat.lt_floor_add_one u).le
  have hn1 : N ≤ 2*u := by unfold N n; linarith [Nat.floor_le (show 0 ≤ u by linarith)]
  have hn0 : 0 < N := by linarith
  have he : u^2 = a/b := Real.sq_sqrt (by positivity)
  have hlow : a ≤ N^2*b := (div_le_iff₀ hb').mp (he.ge.trans (pow_le_pow_left₀ (by linarith : 0 ≤ u) hn 2))
  have hhigh : N^2*b ≤ 4*a := by
    have h' := pow_le_pow_left₀ hn0.le hn1 2
    rw [mul_pow,he] at h'
    refine (mul_le_mul_of_nonneg_right h' hb).trans_eq ?_
    field_simp; ring
  have hN : N^2 ≤ N^p := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
  have hm : N^p*b^r ≤ 4^r*a^r := by
    have h' := Real.rpow_le_rpow (by positivity) hhigh hr0.le
    rw [Real.mul_rpow (by positivity) hb, Real.mul_rpow (by positivity) ha,
      ← Real.rpow_natCast_mul hn0.le] at h'
    simpa only [show (2:ℕ) * r = p by unfold r; norm_num; ring] using h'
  let W := highWeight p
  have hw0 : 0 ≤ W := zero_le_one.trans hw1
  have hcoef : T/N^2*(1+2*4^r) ≤ W*b/a := by
    rw [le_div_iff₀ ha']
    calc
      _ ≤ T/N^2*(1+2*4^r)*(N^2*b) := mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = T*(1+2*4^r)*b := by field_simp
      _ ≤ W*b := mul_le_mul_of_nonneg_right (by unfold W; rw [hw]; linarith) hb
  have he2 : 1 ≤ 1+W*b/a := le_add_of_nonneg_right (by positivity)
  calc
    c ≤ (1+T/N^2)*a^r + T/N^2*(N^p+N^2)*b^r := H n
    _ ≤ (1+T/N^2*(1+2*4^r))*a^r := by
      have hx : (N^p+N^2)*b^r ≤ 4^r*a^r + 4^r*a^r := by
        rw [add_mul]
        exact add_le_add hm ((mul_le_mul_of_nonneg_right hN (by positivity)).trans hm)
      linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ T/N^2 by positivity)]
    _ ≤ (1+W*b/a)^r*a^r := mul_le_mul_of_nonneg_right
      ((add_le_add_left hcoef 1).trans (Real.self_le_rpow_of_one_le he2 hr)) (by positivity)
    _ = _ := by rw [← Real.mul_rpow (by linarith) ha,add_mul,one_mul,div_mul_cancel₀ _ ha'.ne']

theorem high_algebra (p : ℝ) (hp : 2 < p) (A B C : ℝ≥0∞)
    (H : ∀ n : ℕ, C ≤ ENNReal.ofReal (1+taylorConstant p / ((n:ℝ)+1)^2)*A +
      ENNReal.ofReal (taylorConstant p / ((n:ℝ)+1)^2 * (((n:ℝ)+1)^p + ((n:ℝ)+1)^2))*B) :
    C^(2/p) ≤ A^(2/p) + stepWeight p * B^(2/p) := by
  have ht := taylor_constant_pos p hp
  have hw : 0 < highWeight p := by unfold highWeight; positivity
  have hr : 0 < 2/p := by have : 0 < p := by linarith
                          positivity
  by_cases ha : A = ⊤
  · simp [ha,ENNReal.top_rpow_of_pos hr]
  by_cases hb : B = ⊤
  · simp [hb,ENNReal.top_rpow_of_pos hr,stepWeight,ENNReal.ofReal_pos.mpr hw |>.ne']
  have hc : C ≠ ⊤ := ne_of_lt ((H 0).trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr ha),ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hb)⟩))
  have hx : 2/p*(p/2) = 1 := by field_simp
  have hy : p/2*(2/p) = 1 := by rw [mul_comm]; exact hx
  have hu := high_real p hp (A.toReal^(2/p)) (B.toReal^(2/p)) C.toReal
    (by positivity) (by positivity) (fun n => by
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb⟩) (H n)
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb),ENNReal.toReal_mul,ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at h
      rw [← Real.rpow_mul (by positivity),← Real.rpow_mul (by positivity),hx,Real.rpow_one,Real.rpow_one]
      exact h)
  have hz := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hu hr.le)
  rw [← Real.rpow_mul (by positivity),hy,Real.rpow_one,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hw.le] at hz
  rw [← ENNReal.ofReal_rpow_of_nonneg C.toReal_nonneg hr.le, ← ENNReal.ofReal_rpow_of_nonneg A.toReal_nonneg hr.le, ← ENNReal.ofReal_rpow_of_nonneg B.toReal_nonneg hr.le] at hz
  simpa only [
    ENNReal.ofReal_toReal ha,ENNReal.ofReal_toReal hb,ENNReal.ofReal_toReal hc,stepWeight] using hz

end TAC.MartingaleBounds
