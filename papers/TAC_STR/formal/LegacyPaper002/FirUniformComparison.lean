import LegacyPaper002.FirComparisonConstants

set_option autoImplicit false
open Matrix Polynomial Set Filter
namespace Paper002.Moment

noncomputable def parameterTime {q : ℕ} (b : Vec (q+1)) (δ : ℝ)
    (s : ℕ → ClosedState 0 q) : WithTop ℕ :=
  firstFailure (fun n => δ ≤ ‖WithLp.toLp 2 (firActualParameter q (s n)-b)‖)

theorem fir_uniform_comparison {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (D : FirFilterData b hB) (δ ρ c κ M Y a : ℝ)
    (hδ0 : 0 < δ) (hδ : δ ≤ D.radius) (hρ : D.decay^2 < ρ) (hρ1 : ρ < 1)
    (hc : 0 < c) (hc1 : c ≤ 1/4) (hcr : c ≤ (1-ρ)/32)
    (hκ : 0 ≤ κ) (hκ1 : κ < 1) (hκD : D.contraction < κ)
    (hsmall : (D.coefficientC^2/(1-D.decay^2/ρ))*δ^2/(1-ρ) ≤ 1/4)
    (hM : 0 ≤ M) (hY : 0 ≤ Y) (ha : 0 < a) (ha2 : a < 1/2) :
    ∃ C Dt L₀ : ℝ, 0 ≤ C ∧ 0 < Dt ∧ 0 < L₀ ∧ Dt ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ (s₀ : ClosedState 0 q), s₀.1.2.PosDef →
      (∀ x : Vec (q+1), L*coordinateSquare x ≤ x ⬝ᵥ(firActualInformation q s₀*ᵥx)) →
      (∀ i : Fin q, |s₀.2.2 i| ≤ M) → ‖WithLp.toLp 2 (firActualParameter q s₀-b)‖ ≤ δ →
      ∀ (r w : ℕ → ℝ), (∀ n, |r n| ≤ Y) →
      let truth := Fin.append (fun i : Fin 0 => Fin.elim0 i) b
      let run := closedRun 0 q truth s₀ r w
      let H := firProfile ρ (firKnownRegressor (Polynomial.ofFn (q+1) b) r (q+1))
      let lev := fun j => Matrix.trace ((informationPrefix (firActualInformation q s₀) H j)⁻¹*H j)
      let ζ := knownError κ C (1-a) lev
      let S := min (parameterTime b δ run) (noiseTime lev w a)
      (∀ n, (knownMajorant H ζ n).PosSemidef) ∧
      (∀ n : ℕ, (n:WithTop ℕ) < S → ∀ x : Vec (q+1),
        x ⬝ᵥ(Matrix.vecMulVec (firActualRegressor q (run n) (r n)) (firActualRegressor q (run n) (r n))*ᵥx) ≤
          (2*(D.coefficientC^2/(1-D.decay^2/ρ)+1))*(x ⬝ᵥ(knownMajorant H ζ n*ᵥx))) ∧
      (∀ n : ℕ, (n:WithTop ℕ) ≤ S → ∀ x : Vec (q+1),
        2*c*(x ⬝ᵥ(informationPrefix (firActualInformation q s₀) (knownMajorant H ζ) n*ᵥx)) ≤
          x ⬝ᵥ(firActualInformation q (run n)*ᵥx)) := by
  have hρ0 : 0 ≤ ρ := (sq_nonneg D.decay).trans hρ.le
  have hρp : 0 < ρ := (sq_nonneg D.decay).trans_lt hρ
  have hNC : 0 ≤ D.normC := by linarith [D.normC_gt_one]
  have hden : 0 < 1-D.contraction := sub_pos.mpr D.contraction_lt_one
  have hdenρ : 0 < 1-ρ := sub_pos.mpr hρ1
  have hInv : 0 ≤ D.inverseC := D.inverseC_nonneg
  have hN0 : 0 ≤ companionNorm b hB (Pi.single 0 1 : Vec (q+1)) := apply_nonneg _ _
  let U := (2*D.normC*q)*M+(2*D.inverseC*companionNorm b hB (Pi.single 0 1)/(1-D.contraction))*Y
  have hU : 0 ≤ U := by dsimp [U];positivity
  let R := D.radius*U
  have hR : 0 ≤ R := mul_nonneg D.radius_pos.le hU
  let Dt := 1+((q+1:ℕ)*(Y*(∑' k, |PowerSeries.coeff k (Polynomial.ofFn (q+1) b : PowerSeries ℝ)⁻¹|))^2)/(1-ρ)
  have hDt : 0 < Dt := by dsimp [Dt];positivity
  let W := D.coefficientC^2/(1-D.decay^2/ρ)
  let G := W*(ρ⁻¹)^q
  let B := (Real.sqrt (2*G*W)+Real.sqrt (2*G))/c
  have hB0 : 0 ≤ B := div_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hc.le
  let C₀ := D.normC*(q+1)*B*(1+R)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀];positivity
  let C := max (D.normC*q*M) C₀
  have hC : 0 ≤ C := hC₀.trans (le_max_right _ _)
  obtain ⟨L₀,hL₀,hDtL₀,hlarge⟩ := comparison_large_information κ D.contraction C C₀ Dt a hκD hκ1 ha ha2 hDt (q+1)
  refine ⟨C,Dt,L₀,hC,hDt,hL₀,hDtL₀,?_⟩
  intro L hL s₀ hI₀ hlower hhist hθ₀ r w hr truth run H lev ζ S
  have hLpos : 0 < L := hL₀.trans_le hL
  have hDtL : Dt ≤ L := hDtL₀.trans hL
  have hH (n : ℕ) : (H n).PosSemidef := fir_profile_positive ρ _ hρ0 n
  have hθ (n : ℕ) (hn : (n:WithTop ℕ) < S) : ‖WithLp.toLp 2 (firActualParameter q (run n)-b)‖ ≤ δ := by
    have hnt : (n:WithTop ℕ) < parameterTime b δ run := hn.trans_le (min_le_left _ _)
    exact (lt_of_not_ge (first_failure_before (fun k => δ ≤ ‖WithLp.toLp 2 (firActualParameter q (run k)-b)‖) n hnt)).le
  have hRbound (n : ℕ) (hn : (n:WithTop ℕ) < S) : |closedPhi 0 q (run n) (r n) ⬝ᵥtruth-r n| ≤ R := by
    have hdist (j : ℕ) (hj : j ≤ n) : ‖WithLp.toLp 2 (firActualParameter q (run j)-b)‖ ≤ D.radius :=
      (hθ j (lt_of_le_of_lt (by exact_mod_cast hj) hn)).trans hδ
    have hin := D.input truth s₀ r w M Y hM hY hr hhist n hdist
    have hp : D.contraction^n ≤ 1 := pow_le_one₀ D.contraction_pos.le D.contraction_lt_one.le
    have hfirst : 0 ≤ (2*D.normC*q)*M := by positivity
    have hph : ‖WithLp.toLp 2 (firActualRegressor q (run n) (r n))‖ ≤ U := by
      dsimp [U]
      nlinarith [abs_nonneg (closedInput 0 q (run n) (r n)),mul_le_mul_of_nonneg_right hp hfirst]
    apply (D.error (run n) (r n) δ hδ (hθ n hn)).trans
    have hn0 : 0 ≤ ‖WithLp.toLp 2 (firActualRegressor q (run n) (r n))‖ := norm_nonneg _
    exact (mul_le_mul_of_nonneg_right hδ hn0).trans (mul_le_mul_of_nonneg_left hph D.radius_pos.le)
  have hw (n : ℕ) (hn : (n+1:ℕ) < S) : 0 < lev n → |w n| ≤ (lev n)^(-a) :=
    noise_time_before lev w a n (hn.trans_le (min_le_right _ _))
  have htrace (n : ℕ) : Matrix.trace (H n) ≤ Dt := by
    have h := fir_actual_profile_trace (Polynomial.ofFn (q+1) b) r Y ρ hY hρ0 hρ1 hB hr (q+1) n
    exact h.trans (by dsimp [Dt];linarith)
  have hinit : companionNorm b hB (firActualRegressor q s₀ (r 0)-
      firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q s₀)) r (q+1) 0) ≤ C :=
    (D.initial s₀ r M hM hhist (hθ₀.trans hδ)).trans (by dsimp [C];exact le_max_left _ _)
  let E := C^2/(1-κ)+C^2/(1-κ)^2*((2*Dt^(1-2*a)/(1-2*a))*(q+1:ℕ)*L^(-(1-2*a)))
  have hζ := fir_known_error_energy (firActualInformation q s₀) (fir_actual_information_positive q s₀ hI₀)
    H hH L Dt κ C a hDt hDtL hκ hκ1 ha ha2 hlower htrace
  have hh := fir_stopped_comparison_of_bounds b hB D δ ρ c L Dt a κ C R E hδ0.le hδ hρ hρ1 hc hc1 hcr
    hLpos hDt hDtL ha ha2 hκ hκ1 hC hR (hlarge L hL).2 s₀ hI₀ r w S hlower
    hθ hRbound hw htrace hinit (le_max_right _ _) (by linarith [(hlarge L hL).1]) hsmall hζ.2
  exact ⟨known_majorant_positive H ζ hH,hh.2.2,hh.2.1⟩

end Paper002.Moment
