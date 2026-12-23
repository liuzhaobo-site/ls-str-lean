import TAC.Fir
import TAC.Exit11

namespace TAC.Fir
open Paper002 Paper002.Moment Paper002.Moment.BurstWindow Matrix Finset Filter
open scoped Topology
set_option maxHeartbeats 2200000

variable (p q : ℕ) (θ : Vec (p+(q+1)))

-- main.tex 580–585, 605. Use only the pre-entry history in the initial bound.
theorem ideal_history12
    (hB : ∀z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q θ)).map Complex.ofRealHom).eval z≠0)
    (Y : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : ClosedState p q) (r : ℕ → ℝ) (c L : ℝ),
      (∀ j, |r j| ≤ Y) → 1 + GuoBursts.physicalHistorySquare p q s ≤ c*L →
      ∀ j, coordinateSquare (ideal9 p q θ s r j) ≤ B*c*L := by
  have hb : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z (impulseInputPolynomial p q θ) ≠ 0 := by
    intro z hz
    simpa only [Polynomial.eval_map,Polynomial.aeval_def,GramCov.GrowthState.trueInputCoefficients,
      input_polynomial_ofFn] using hB z hz
  have hg : θ (Fin.natAdd p 0) ≠ 0 := by
    simpa [impulseInputPolynomial,Fin.sum_univ_succ] using hb 0 (by simp)
  obtain ⟨K,hK,hpoint⟩ := ideal_point11 p q θ hg hb Y
  obtain ⟨δ,C,hδ,hC,hu⟩ := GramCov.FrozenTracking.source_actual_raw_prefix_energy p q θ hB
  let m := p+q
  let D := 1+C*(1+(m:ℝ)*Y^2)
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  refine ⟨(p+(q+1):ℕ)*K*D,by have : 0 < D := by linarith
                             positivity,?_⟩
  intro s r c L hr hinit j
  let u : ClosedState p q := ((θ,s.1.2),s.2)
  have hi (n) : (closedRun p q θ u r 0 n).1.1 = θ := by
    induction n with
    | zero => rfl
    | succ n ih => simp [closedRun,closedStep,update,ih]
  have h := hu u r 0 m (fun i _ => by rwa [closedGain,hi]) (fun i _ => by simpa [hi] using hδ.le)
  simp only [← coordinate_square_euclidean,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,add_zero] at h
  have hy : ∑ i ∈ range m, r i^2 ≤ (m:ℝ)*Y^2 := by
    simpa using (sum_le_sum (s:=range m) fun i _ =>
      show r i^2 ≤ Y^2 by simpa using pow_le_pow_left₀ (abs_nonneg _) (hr i) 2)
  have hs := GuoBursts.physical_history_square_nonneg p q u
  change 1 + GuoBursts.physicalHistorySquare p q u ≤ c*L at hinit
  have hcl : 1 ≤ c*L := by linarith
  have hd := one_le_mul_of_one_le_of_one_le hD hcl
  have he : ∑ i ∈ range m, coordinateSquare (ideal9 p q θ s r i) ≤ D*(c*L) := by
    refine h.trans ?_
    unfold D
    linarith only [mul_le_mul_of_nonneg_left hy hC.le,mul_le_mul_of_nonneg_left hinit hC.le,
      mul_le_mul_of_nonneg_left hcl (show 0 ≤ C*m*Y^2 by positivity),hcl,hC]
  have hx (i : Fin (p+(q+1))) : (ideal9 p q θ s r j i)^2 ≤ K*(D*(c*L)) := by
    have hz : coordinateSquare (Pi.single i 1) = 1 := by
      simp [coordinateSquare,Pi.single_apply,ite_pow]
    have ha := sum_le_sum (s:=range m) (fun t _ =>
      dot_square_coordinate_bound (ideal9 p q θ s r t) (Pi.single i 1))
    rw [← sum_mul,hz,mul_one] at ha
    simpa only [dotProduct_single,mul_one] using hpoint s r (Pi.single i 1) _ (zero_le_one.trans hd)
      hr (ha.trans he) (hz.le.trans hd) j
  refine (sum_le_sum (s:=univ) (fun i _ => hx i)).trans_eq ?_
  simp [mul_assoc]

-- main.tex 584–616 (lem:fir_det, eq:fir_reca–c). This also works for the
-- noiseless ideal trajectory when p > 0. Set p = 0 for Lemma 7.
theorem physical_lemma_seven
    (hB : ∀z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q θ)).map Complex.ofRealHom).eval z≠0)
    (Y ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ ν : ℝ, 0 < δ → 2 < ν →
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ L : ℝ, 0 < L →
    ∀ (s : ClosedState p q) (r : ℕ → ℝ), s.1.2.PosDef →
    (∀ x, L * coordinateSquare x ≤ x ⬝ᵥ (s.1.2 *ᵥ x)) →
    (∀ j, |r j| ≤ Y) → 1 + GuoBursts.physicalHistorySquare p q s ≤ c*L →
    let v := ideal9 p q θ s r
    ∃ (A H : ℕ → Mat (p+(q+1))) (lam : ℕ → ℝ),
    A 0 = s.1.2 ∧ H 0 = (c*L) • 1 + vecMulVec (v 0) (v 0) ∧
    (∀ j, A (j+1) = A j + (vecMulVec (v j) (v j) + (3*Real.sqrt δ) • H j)) ∧
    (∀ j, 0 ≤ lam j ∧ lam j^(1+ν/2) = trace ((A (j+1))⁻¹ * H j)) ∧
    (∀ j, H (j+1) = ρ • H j + vecMulVec (v (j+1)) (v (j+1)) +
      (L*lam j^ν) • 1) ∧
    (∀ j, (H j).PosSemidef ∧ ∀ x, x ⬝ᵥ (H j *ᵥ x) ≤ K*c*L*coordinateSquare x) ∧
    Summable (fun j => lam j^ν) ∧ c + (∑' j, lam j^ν) ≤ 1 ∧
    ∀ t x, (1-ρ)*(∑ j ∈ range t, x ⬝ᵥ (H j *ᵥ x)) ≤ x ⬝ᵥ (A t *ᵥ x) := by
  obtain ⟨B,hb,hv⟩ := ideal_history12 p q θ hB Y
  obtain ⟨K,hK,ht⟩ := lemma_seven (p+(q+1)) ρ B hρ hρ1 hb
  refine ⟨K,hK,?_⟩
  intro δ ν hδ hν
  filter_upwards [ht δ ν hδ hν,self_mem_nhdsWithin] with c hc hpos
  intro L hL s r hA hlow hr hinit v
  obtain ⟨H,D,lam,h0,hD,hn,hpow,hnext⟩ := recurrence s.1.2 hA v ρ δ c L ν hρ hpos hL hν
  refine ⟨informationPrefix s.1.2 D,H,lam,by simp [informationPrefix],h0,?_,
    fun j => ⟨hn j,hpow j⟩,hnext,
    hc L hL s.1.2 hA hlow H D v lam (hv s r c L hr hinit) h0 hD hn hpow hnext⟩
  intro j
  rw [← hD j]
  simp [informationPrefix,sum_range_succ,add_assoc]

end TAC.Fir
