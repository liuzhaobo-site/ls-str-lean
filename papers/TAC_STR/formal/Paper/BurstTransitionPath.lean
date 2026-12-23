import Paper.BurstTransitionEnergy
import Paper.BurstTransitionMatrix
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix Polynomial Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.FrozenTracking
open GramCov.GrowthState GramCov.SourceWeak Paper002.Moment.BurstWindow

-- latex/main.tex:995-1024. Actual varying controller path, retained original physical/kernel histories, and retained LS prior.
theorem source_transition_path_sandwich (p q m : ℕ) (e : Fin m ≃ Fin (p+(q+1)))
    (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Γ : Matrix (Fin (p+(q+1))) (Fin m) ℝ)
    (a b A Y Cw : ℝ) (ha : 0<a) (hb : 0<b) (hA : 0≤A) (hCw : 0≤Cw) :
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let G:=actualImpulseGram p q truth Γs (p+(q+1))
    let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
    let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    ∃ δ c C : ℝ,0<δ ∧ 0<c ∧ 0<C ∧
      ∀ (θ : ℕ → Vec (p+(q+1))) (s₀ : ClosedState p q) (r w : ℕ → ℝ)
        (M₀ : Mat m) (T : ℕ) (L J Λ R D : ℝ),
      0≤L → 0≤J → 1≤Λ → 0≤R → R≤J*Λ → 0≤D → D≤a*L/2 →
      GuoBursts.physicalHistorySquare p q s₀≤A*J*Λ →
      ‖WithLp.toLp 2 (plantKernelBoundaryState p q m truth (Γ*(1-P))
        (varyingOutputSignal p q truth θ s₀ r w) (varyingInputSignal p q truth θ s₀ r w) w 0)‖^2≤A*L →
      (∀ j<T,θ j (Fin.natAdd p 0)≠0) →
      (∀ j<T,‖WithLp.toLp 2 (θ j-truth)‖≤δ) → (∀ j<T,|r j|≤Y) →
      (∀ t≤T,(∑ j∈Finset.range t,(w j)^2)≤Cw*((t:ℝ)+R)) →
      (∀ x : Vec m,a*(L*‖WithLp.toLp 2 x‖^2+J*‖WithLp.toLp 2 (P*ᵥx)‖^2)≤x ⬝ᵥ(M₀*ᵥx)) →
      let φ:=fun j=>Γᵀ*ᵥfinitePhi p q (θ j) (historyRun p q truth θ (closedHistory p q s₀) r w j) (r j)
      (∀ t≤T,∀ x : Vec m,(b*(t:ℝ)-D)*‖WithLp.toLp 2 (x-P*ᵥx)‖^2≤
        ∑ j∈Finset.range t,(φ j ⬝ᵥ(x-P*ᵥx))^2) →
      ∀ t≤T,(t:ℝ)≤J*Λ → ∀ x : Vec m,
        c*(L+(t:ℝ)/Λ)*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(information M₀ φ t*ᵥx) ∧
        x ⬝ᵥ(information M₀ φ t*ᵥx)≤
          (1+C*Λ)*(x ⬝ᵥ(M₀*ᵥx))+C*((t:ℝ)+R)*‖WithLp.toLp 2 x‖^2 := by
  dsimp only
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let G:=actualImpulseGram p q truth Γs (p+(q+1))
  let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
  let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
  have hP:=(pulled_projection_properties e (rangeProjection G hG)
    (range_projection_symmetric G hG) (range_projection_idempotent G hG))
  obtain ⟨δ,C₀,hδ,hC₀,he⟩:=source_varying_transition_energies p q m e truth hB Γ
  let H:=C₀*(1+A+Y^2+Cw)
  have hH : 0<H := by dsimp [H];positivity
  have hHA : C₀*A≤H := by dsimp [H];nlinarith [mul_nonneg hC₀.le (sq_nonneg Y),mul_nonneg hC₀.le hCw]
  have hHY : C₀*(Y^2+Cw)≤H := by dsimp [H];nlinarith [mul_nonneg hC₀.le hA]
  obtain ⟨c,C,hc,hC,hmat⟩:=transition_matrix_sandwich a b H ha hb hH.le
  refine ⟨δ,c,C,hδ,hc,hC,?_⟩
  intro θ s₀ r w M₀ T L J Λ R D hL hJ hΛ hR hRJ hD hDL hphysical hχ hgain hclose href hnoise hM hocc t ht htJ x
  have ht0 : (0:ℝ)≤t := Nat.cast_nonneg _
  have hΛ0 : 0≤Λ := le_trans (by norm_num) hΛ
  obtain ⟨hdec,hh,hk,hf⟩:=he θ s₀ r w t (fun j hj=>hgain j (lt_of_lt_of_le hj ht))
    (fun j hj=>hclose j (lt_of_lt_of_le hj ht))
  let h:=fun j=>Γᵀ*ᵥfinitePhi p q (θ j) (historyRun p q truth θ (closedHistory p q s₀) 0 0 j) 0
  let f:=fun j=>Γᵀ*ᵥfinitePhi p q (θ j) (historyRun p q truth θ 0 r w j) (r j)
  let φ:=fun j=>Γᵀ*ᵥfinitePhi p q (θ j) (historyRun p q truth θ (closedHistory p q s₀) r w j) (r j)
  have hfull : (∑ j∈Finset.range t,‖WithLp.toLp 2 (h j)‖^2)≤H*J*Λ := by
    have ha₁:=mul_le_mul_of_nonneg_left hphysical hC₀.le
    have ha₂:=mul_le_mul_of_nonneg_right hHA (mul_nonneg hJ hΛ0)
    nlinarith only [hh,ha₁,ha₂]
  have hkernel : (∑ j∈Finset.range t,‖WithLp.toLp 2 (h j-P*ᵥh j)‖^2)≤H*L := by
    simp only [Matrix.sub_mulVec,Matrix.one_mulVec] at hk
    have ha₁:=mul_le_mul_of_nonneg_left hχ hC₀.le
    have ha₂:=mul_le_mul_of_nonneg_right hHA hL
    exact hk.trans (ha₁.trans (by nlinarith only [ha₂]))
  have hrefsum : (∑ j∈Finset.range t,(r j)^2)≤Y^2*(t:ℝ) := by
    calc
      _≤∑ j∈Finset.range t,Y^2 := by
        apply Finset.sum_le_sum
        intro j hj
        have hrj:=href j (lt_of_lt_of_le (Finset.mem_range.mp hj) ht)
        nlinarith [sq_abs (r j),sq_nonneg (Y-|r j|),abs_nonneg (r j)]
      _=_ := by simp [mul_comm]
  have hforced : (∑ j∈Finset.range t,‖WithLp.toLp 2 (f j)‖^2)≤H*((t:ℝ)+R) := by
    rw [Finset.sum_add_distrib] at hf
    have hRefR:=mul_nonneg (sq_nonneg Y) hR
    have he₁:=mul_le_mul_of_nonneg_left (add_le_add hrefsum (hnoise t ht)) hC₀.le
    have he₂:=mul_le_mul_of_nonneg_right hHY (add_nonneg ht0 hR)
    have hRefR':=mul_le_mul_of_nonneg_left (show Y^2*(t:ℝ)+Cw*((t:ℝ)+R)≤(Y^2+Cw)*((t:ℝ)+R) by nlinarith only [hRefR]) hC₀.le
    nlinarith only [hf,he₁,he₂,hRefR']
  have hφ : (fun j : Fin t=>h j+f j)=(fun j : Fin t=>φ j) := by
    funext j
    exact (hdec j).symm
  have hoccupation (z : Vec m) : (b*(t:ℝ)-D)*‖WithLp.toLp 2 (z-P*ᵥz)‖^2≤
      (z-P*ᵥz) ⬝ᵥ(GramCov.referenceGram (fun j : Fin t=>h j+f j)*ᵥ(z-P*ᵥz)) := by
    rw [hφ,GramCov.reference_gram_quadratic,
      Fin.sum_univ_eq_sum_range (fun j : ℕ=>(φ j ⬝ᵥ(z-P*ᵥz))^2)]
    exact hocc t ht z
  have hinfo : information M₀ φ t=M₀+GramCov.referenceGram (fun j : Fin t=>h j+f j) := by
    rw [hφ]
    simp only [information,GramCov.referenceGram]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>vecMulVec (φ j) (φ j))]
  rw [hinfo]
  exact hmat m P M₀ hP.1 hP.2 L J Λ t R D hL hJ hΛ ht0 htJ hR hRJ hD hDL hM h f t rfl hfull hkernel hforced hoccupation x

end GramCov.FrozenTracking
