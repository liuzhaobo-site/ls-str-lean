import Paper.SourceFirCooling
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Paper002 Paper002.Moment GramCov.GrowthState
open scoped BigOperators
namespace GramCov.FirCooling

theorem source_fir_cooling_histories_original_horizon {q : ℕ} (b : Vec (q+1))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0)
    (D : FirFilterData b hB) (Y : ℝ) (hY : 0≤Y) :
    ∃CB MY : ℝ,0<CB ∧ 0≤MY ∧
      ∀(truth : Vec (0+(q+1)))(s₀ : Paper002.ClosedState 0 q)(r w : ℕ→ℝ),
      let M:=‖WithLp.toLp 2 (physicalHistory 0 q s₀)‖
      let T:=q+1+⌈CB*Real.log (Real.exp 1+M^2)⌉₊
      (∀n,|r n|≤Y)→
      (∀j<T,‖WithLp.toLp 2 (firActualParameter q (Paper002.closedRun 0 q truth s₀ r w j)-b)‖≤D.radius)→
      (∀i : Fin q,|(Paper002.closedRun 0 q truth s₀ r w T).2.2 i|≤MY) ∧
      ‖WithLp.toLp 2 (physicalHistory 0 q (Paper002.closedRun 0 q truth s₀ r w T))‖≤(q:ℝ)*MY := by
  let CB:=(-Real.log D.contraction)⁻¹
  let MY:=(2*D.normC*q)*D.contraction⁻¹+
    (2*D.inverseC*companionNorm b hB (Pi.single 0 1)/(1-D.contraction))*Y
  have hCB : 0<CB:=inv_pos.mpr (neg_pos.mpr (Real.log_neg D.contraction_pos D.contraction_lt_one))
  have hMY : 0≤MY:=by
    dsimp only [MY]
    have hnorm : 0≤D.normC:=le_trans zero_le_one D.normC_gt_one.le
    have hcomp : 0≤companionNorm b hB (Pi.single 0 1):=apply_nonneg _ _
    have hU:=D.inverseC_nonneg
    have hρ:=D.contraction_pos
    have hd : 0<1-D.contraction:=sub_pos.mpr D.contraction_lt_one
    positivity
  refine ⟨CB,MY,hCB,hMY,?_⟩
  intro truth s₀ r w
  dsimp only
  let M:=‖WithLp.toLp 2 (physicalHistory 0 q s₀)‖
  let T:=q+1+⌈CB*Real.log (Real.exp 1+M^2)⌉₊
  intro hr hball
  have hhist (i : Fin q) : |s₀.2.2 i|≤M:=by
    have hi:=euclidean_coordinate_abs_le (physicalHistory 0 q s₀) (Fin.natAdd 0 i)
    simpa only [physicalHistory,Fin.append_right] using hi
  have hc:=geometric_log_cooling D.contraction M D.contraction_pos D.contraction_lt_one
  have hbound (i : Fin q) : |(Paper002.closedRun 0 q truth s₀ r w T).2.2 i|≤MY:=by
    let n:=T-1-i.val
    have hn : n<T:=by dsimp only [n,T];have hh:=i.isLt;omega
    have hceil : ⌈CB*Real.log (Real.exp 1+M^2)⌉₊≤n+1:=by dsimp only [n,T];have hh:=i.isLt;omega
    have hpow:= (hc.2 (n+1) hceil).2
    simp only [Nat.add_sub_cancel] at hpow
    have hinput:=D.input truth s₀ r w M Y (norm_nonneg _) hY hr hhist n
      (fun j hj=>hball j (lt_of_le_of_lt hj hn))
    have hK : 0≤2*D.normC*q:=by have hh:=D.normC_gt_one;positivity
    have hm:=mul_le_mul_of_nonneg_left hpow hK
    have hN : 0≤‖WithLp.toLp 2 (firActualRegressor q (Paper002.closedRun 0 q truth s₀ r w n) (r n))‖:=norm_nonneg _
    have hEq : (Paper002.closedRun 0 q truth s₀ r w T).2.2 i=
        Paper002.closedInput 0 q (Paper002.closedRun 0 q truth s₀ r w n) (r n):=by
      rw [Paper002.closed_input_history]
      have he : (T:ℤ)-1-(i.val:ℤ)=(n:ℤ):=by dsimp only [n];omega
      rw [he]
      simp only [Paper002.closedControl,Int.natCast_nonneg,if_pos,Int.toNat_natCast]
    rw [hEq]
    dsimp only [MY]
    nlinarith only [hinput,hm,hN]
  refine ⟨hbound,?_⟩
  calc
    _≤coordinateAbs (physicalHistory 0 q (Paper002.closedRun 0 q truth s₀ r w T)):=euclidean_norm_le_coordinate_abs _
    _=∑i : Fin q,|(Paper002.closedRun 0 q truth s₀ r w T).2.2 i|:=by simp only [physicalHistory,coordinateAbs,Fin.sum_univ_add,Fin.sum_univ_zero,zero_add,Fin.append_right]
    _≤∑_i : Fin q,MY:=Finset.sum_le_sum (fun i _=>hbound i)
    _=(q:ℝ)*MY:=by simp

theorem source_fir_cooling_original_horizon {q : ℕ} (b : Vec (q+1))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0)
    (Y : ℝ) (hY : 0≤Y) :
    ∃δ CB MY : ℝ,0<δ ∧ 0<CB ∧ 0≤MY ∧
      ∀(truth : Vec (0+(q+1)))(s₀ : Paper002.ClosedState 0 q)(r w : ℕ→ℝ),
      let M:=‖WithLp.toLp 2 (physicalHistory 0 q s₀)‖
      let T:=q+1+⌈CB*Real.log (Real.exp 1+M^2)⌉₊
      (∀n,|r n|≤Y)→
      (∀j<T,‖WithLp.toLp 2 (firActualParameter q (Paper002.closedRun 0 q truth s₀ r w j)-b)‖≤δ)→
      (∀i : Fin q,|(Paper002.closedRun 0 q truth s₀ r w T).2.2 i|≤MY) ∧
      ‖WithLp.toLp 2 (physicalHistory 0 q (Paper002.closedRun 0 q truth s₀ r w T))‖≤(q:ℝ)*MY := by
  obtain ⟨D⟩:=fir_filters b hB
  obtain ⟨CB,MY,hCB,hMY,hCooling⟩:=source_fir_cooling_histories_original_horizon b hB D Y hY
  exact ⟨D.radius,CB,MY,D.radius_pos,hCB,hMY,hCooling⟩

theorem source_fir_cooling_original_horizon_measurable {Ω : Type*} [MeasurableSpace Ω]
    (q : ℕ) (CB : ℝ) (s₀ : Ω→Paper002.ClosedState 0 q) (hs : Measurable s₀) :
    Measurable (fun ω=>q+1+⌈CB*Real.log (Real.exp 1+
      ‖WithLp.toLp 2 (physicalHistory 0 q (s₀ ω))‖^2)⌉₊) := by
  have hM:=euclidean_norm_measurable _ (GramCov.LocalEnergy.physical_history_measurable 0 q s₀ hs)
  exact measurable_const.add ((measurable_const.mul ((measurable_const.add (hM.pow_const 2)).log)).nat_ceil)

end GramCov.FirCooling
