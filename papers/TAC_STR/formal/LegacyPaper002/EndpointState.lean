import LegacyPaper002.EndpointProduct
import LegacyPaper002.GrowthApplication

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ENNReal ProbabilityTheory Topology MatrixOrder BigOperators
namespace Paper002.Moment.EndpointState
open GrowthProduct GrowthApplication EndpointProduct

theorem endpoint_regressor_max_from_state {d : ℕ} (φ : ℕ → Vec d)
    (E S ω Δ eps force : ℕ → ℝ) (ρ C A B M D ε : ℝ)
    (hρ0 : 0<ρ) (hρ1 : ρ<1) (hC : 0<C) (hA : 0<A) (hB : 0<B)
    (hM : 0≤M) (hD : 0≤D) (hε : 0<ε)
    (hE : ∀ j,0≤E j) (hS : ∀ j,0≤S j) (hSE : ∀ j,S j≤M*E j)
    (hω : ∀ j,0≤ω j) (hΔ : ∀ j,0≤Δ j) (hΔD : ∀ j,Δ j≤D) (hsum : Summable Δ)
    (heps : ∀ j,eps j≤ω j*(2+Δ j*coordinateSquare (φ j)))
    (hstep : ∀ j,E (j+1)≤ρ*E j+C*(eps j+force j)) :
    ∃ Q : ℝ,0<Q ∧ ∀ (N : ℕ) (H T F : ℝ),1≤H → 1≤T → 0<F →
      (∑ j ∈ Finset.range N,ω j)≤A*H →
      (∀ j<N,force j≤F*T) →
      (∀ j<N,coordinateSquare (φ j)≤B*H*(1+S j)) →
      prefixSquareMax φ N≤Q*(1+F)*Real.exp (ε*H)*T := by
  let B' := B*(M+1)
  have hB' : 0<B' := mul_pos hB (by linarith)
  obtain ⟨P,hP,hbound⟩ := finite_horizon_state_bound E ω Δ ρ (C*B') A (ε/2)
    hρ0 hρ1 (mul_pos hC hB') hA (by positivity) (hE 0) hω hΔ hsum
  obtain ⟨J,hJ,hpow⟩ := nat_power_exp_bound 3 (ε/2) (by positivity)
  let K := C*(2*A+B'*D*A+1)
  have hK : 0<K := mul_pos hC (by positivity)
  let V := E 0+K/(1-ρ)
  have hV : 0<V := add_pos_of_nonneg_of_pos (hE 0) (div_pos hK (by linarith))
  let Q := (B+B*M*P*V)*J
  have hQ : 0<Q := mul_pos (by positivity) hJ
  refine ⟨Q,hQ,fun N H T F hH hT hF hbudget hforcing hreg => ?_⟩
  have hHH : 1≤H^2 := by nlinarith
  have hTH : 1≤T*H := by nlinarith
  have hforceF : C*(2*A+B'*D*A+F)≤K*(1+F) := by
    have hb0 : 0≤2*A+B'*D*A := by positivity
    have hh : 2*A+B'*D*A+F≤(2*A+B'*D*A+1)*(1+F) := by
      nlinarith only [hb0,hF,mul_nonneg hb0 hF.le]
    exact (mul_le_mul_of_nonneg_left hh hC.le).trans_eq (by dsimp [K];ring)
  have hrec : ∀ j<N,E (j+1)≤(ρ+C*B'*ω j*Δ j*H)*E j+(K*(1+F))*T*H^2 := by
    intro j hj
    have hsingle : ω j≤A*H := (Finset.single_le_sum (fun k _ => hω k) (Finset.mem_range.mpr hj)).trans hbudget
    have hreg' : coordinateSquare (φ j)≤B'*H*E j+B'*(T*H) := by
      have h1 := mul_le_mul_of_nonneg_left (hSE j) (mul_nonneg hB.le (zero_le_one.trans hH))
      have hBM : B*M≤B' := by dsimp [B'];nlinarith
      have hBB : B≤B' := by dsimp [B'];nlinarith
      have h2 := mul_le_mul_of_nonneg_right hBM (mul_nonneg (zero_le_one.trans hH) (hE j))
      have h3 := mul_le_mul_of_nonneg_right hBB (zero_le_one.trans hH)
      have h4 : B'*H≤B'*(T*H) := by
        have hh := mul_le_mul_of_nonneg_left hT (mul_nonneg hB'.le (zero_le_one.trans hH))
        nlinarith only [hh]
      nlinarith only [hreg j hj,h1,h2,h3,h4]
    have hforcing' : force j≤F*(T*H) := (hforcing j hj).trans (by
      have hh := mul_le_mul_of_nonneg_left hH (mul_nonneg hF.le (zero_le_one.trans hT))
      nlinarith only [hh])
    have hs := scalar_feedback_step (E j) (E (j+1)) (coordinateSquare (φ j)) (eps j) (force j)
      (ω j) (Δ j) (T*H) H ρ C B' A D F (hE j) hC.le hB'.le hA.le hD hF.le hTH hH
      (hω j) (hΔ j) hsingle (hΔD j) hreg' (heps j) hforcing' (hstep j)
    have hm := mul_le_mul_of_nonneg_right hforceF (mul_nonneg (zero_le_one.trans hT) (sq_nonneg H))
    nlinarith only [hs,hm]
  have hstate := hbound N H ((K*(1+F))*T*H^2) hH (by positivity) hbudget hrec
  have hconst : E 0+(K*(1+F)*T*H^2)/(1-ρ)≤V*(1+F)*T*H^2 := by
    have hscale : 1≤(1+F)*T*H^2 := by
      have hh : 1≤(1+F)*T := by nlinarith only [hT,mul_nonneg hF.le (zero_le_one.trans hT)]
      simpa only [one_mul,mul_one] using mul_le_mul hh hHH zero_le_one (zero_le_one.trans hh)
    have hm := mul_le_mul_of_nonneg_left hscale (hE 0)
    dsimp [V]
    have heq : (K*(1+F)*T*H^2)/(1-ρ)=(K/(1-ρ))*(1+F)*T*H^2 := by ring
    rw [heq]
    nlinarith only [hm]
  have hEj (j : ℕ) (hj : j≤N) : E j≤P*V*(1+F)*Real.exp ((ε/2)*H)*T*H^2 := by
    have hh := (hstate j hj).trans (mul_le_mul_of_nonneg_left hconst (mul_nonneg hP.le (Real.exp_nonneg _)))
    nlinarith only [hh]
  apply (prefix_max_le_iff φ N _).2
  refine ⟨by positivity,fun j hj => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hSE j) (mul_nonneg hB.le (zero_le_one.trans hH))
  have h2 := mul_le_mul_of_nonneg_left (hEj j hj.le)
    (mul_nonneg (mul_nonneg hB.le (zero_le_one.trans hH)) hM)
  have hbase : 1≤Real.exp ((ε/2)*H) := Real.one_le_exp (by positivity)
  have hH3 : H≤H^3 := by nlinarith
  have hpoly : B*H≤B*(1+F)*Real.exp ((ε/2)*H)*T*H^3 := by
    have hm := mul_le_mul_of_nonneg_left hH3 hB.le
    have hf1 : 1≤(1+F)*Real.exp ((ε/2)*H) := by
      nlinarith only [hbase,mul_nonneg hF.le (Real.exp_nonneg ((ε/2)*H))]
    have hf2 : 1≤(1+F)*Real.exp ((ε/2)*H)*T := by
      simpa only [one_mul,mul_one] using mul_le_mul hf1 hT zero_le_one (zero_le_one.trans hf1)
    have hp := mul_le_mul_of_nonneg_right hf2 (mul_nonneg hB.le (pow_nonneg (zero_le_one.trans hH) 3))
    nlinarith only [hm,hp]
  have hbefore : coordinateSquare (φ j)≤(B+B*M*P*V)*(1+F)*Real.exp ((ε/2)*H)*T*H^3 := by
    nlinarith only [hreg j hj,h1,h2,hpoly]
  have hm := mul_le_mul_of_nonneg_left (hpow H (zero_le_one.trans hH))
    (show 0≤(B+B*M*P*V)*(1+F)*Real.exp ((ε/2)*H)*T by positivity)
  have he : Real.exp ((ε/2)*H)*Real.exp ((ε/2)*H)=Real.exp (ε*H) := by
    rw [←Real.exp_add];congr 1;ring
  dsimp [Q]
  exact hbefore.trans (hm.trans_eq (by
    rw [show (B+B*M*P*V)*(1+F)*Real.exp ((ε/2)*H)*T*(J*Real.exp ((ε/2)*H))=
      (B+B*M*P*V)*J*(1+F)*(Real.exp ((ε/2)*H)*Real.exp ((ε/2)*H))*T by ring,he]))

end Paper002.Moment.EndpointState
