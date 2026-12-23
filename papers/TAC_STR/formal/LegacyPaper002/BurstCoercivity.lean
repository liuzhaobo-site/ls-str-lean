import LegacyPaper002.BurstError
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open FirStoppedScore GuoGlobal

theorem actual_impulse_gram_coercivity (p q : ℕ) (truth : Vec (p+(q+1))) (d : ℕ)
    (C : ℝ) (hC : 0≤C) :
    ∃ K : ℝ,0<K ∧ ∀ (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ) (κ : ℝ),1≤κ →
      closedInput p q (closedRun p q truth s₀ r w n) (r n)≠0 →
      (∀ j<d,coordinateSquare (closedTrajectory p q truth s₀ r w (n+j))≤
        C*(closedInput p q (closedRun p q truth s₀ r w n) (r n))^2*κ^j) →
      ∀ v : Vec (p+(q+1)),
        ((closedInput p q (closedRun p q truth s₀ r w n) (r n))^2/κ^(d-1))*
          (∑ j∈Finset.range d,(actualInputImpulse p q truth j ⬝ᵥv)^2)≤
        K*((∑ j∈Finset.range d,(closedTrajectory p q truth s₀ r w (n+j) ⬝ᵥv)^2)+
          coordinateSquare v*(GuoBursts.physicalHistorySquare p q (closedRun p q truth s₀ r w n)+
            ∑ j∈Finset.range d,w (n+j)^2)) := by
  obtain ⟨D,hD,hgram⟩ := triangular_vector_gram d C hC
  obtain ⟨CE,hCE,herror⟩ := actual_burst_error_budget p q truth d
  let K := D*(CE+1)
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨K,hK,fun s₀ r w n κ hκ hU hrows v => ?_⟩
  let U := closedInput p q (closedRun p q truth s₀ r w n) (r n)
  let F := ∑ j∈Finset.range d,(closedTrajectory p q truth s₀ r w (n+j) ⬝ᵥv)^2
  let E := GuoBursts.physicalHistorySquare p q (closedRun p q truth s₀ r w n)+∑ j∈Finset.range d,w (n+j)^2
  have hF : 0≤F := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE : 0≤E := add_nonneg (GuoBursts.physical_history_square_nonneg _ _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hv : 0≤coordinateSquare v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb := hgram (p+(q+1)) κ hκ U
    (fun k => closedInput p q (closedRun p q truth s₀ r w (n+k)) (r (n+k))/U)
    (actualInputImpulse p q truth) (fun j => closedTrajectory p q truth s₀ r w (n+j))
    (actualBurstError p q truth s₀ r w n)
    (fun k _ hk => actual_input_ratio_bound p q truth s₀ r w n d κ C hU hrows k hk)
    (fun j _ => actual_triangular_convolution p q truth s₀ r w n j hU) v
  have he := herror s₀ r w n
  have he' := mul_le_mul_of_nonneg_left he hv
  have hbase : D*(F+coordinateSquare v*(∑ j∈Finset.range d,coordinateSquare (actualBurstError p q truth s₀ r w n j)))≤
      K*(F+coordinateSquare v*E) := by
    have h1 : D≤K := by dsimp [K];nlinarith only [mul_nonneg hD.le hCE.le]
    have h2 : D*CE≤K := by dsimp [K];nlinarith only [hD]
    have hFbound := mul_le_mul_of_nonneg_right h1 hF
    have hEbound := mul_le_mul_of_nonneg_right h2 (mul_nonneg hv hE)
    change coordinateSquare v*(∑ j∈Finset.range d,coordinateSquare (actualBurstError p q truth s₀ r w n j))≤coordinateSquare v*(CE*E) at he'
    have he'' := mul_le_mul_of_nonneg_left he' hD.le
    nlinarith only [hFbound,hEbound,he'']
  have hpow : 0<κ^(d-1) := pow_pos (lt_of_lt_of_le zero_lt_one hκ) _
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hpow).2
  have hscale := mul_le_mul_of_nonneg_right hbase hpow.le
  change U^2*(∑ j∈Finset.range d,(actualInputImpulse p q truth j ⬝ᵥv)^2)≤_ at hb
  nlinarith only [hb,hscale]

end Paper002.Moment.BurstWindow
