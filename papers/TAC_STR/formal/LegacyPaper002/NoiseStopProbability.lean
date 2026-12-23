import LegacyPaper002.NoiseStopping

set_option autoImplicit false
open Matrix MeasureTheory ProbabilityTheory Set Filter
namespace Paper002.Moment

theorem noise_stop_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (lev w : ℕ → Ω → ℝ) (a s K Q : ℝ) (ha : 0 ≤ a) (hs : 0 < s) (hK : 0 ≤ K)
    (hlm : ∀ j, Measurable[F 0] (lev j)) (hwm : ∀ j, Measurable[F (j+1)] (w j))
    (hl0 : ∀ j ω, 0 ≤ lev j ω) (hl1 : ∀ j ω, lev j ω ≤ 1)
    (hwi : ∀ j, Integrable (fun ω => |w j ω|^s) μ)
    (hmom : ∀ j, μ[fun ω => |w j ω|^s | F j] ≤ᵐ[μ] fun _ => K)
    (hsum : ∀ ω, Summable (fun j => (lev j ω)^(a*s)))
    (hQ : ∀ ω, (∑' j, (lev j ω)^(a*s)) ≤ Q) :
    μ[({ω | noiseTime (fun j => lev j ω) (fun j => w j ω) a < ⊤}).indicator (fun _ => (1:ℝ)) | F 0] ≤ᵐ[μ]
      fun _ => K*Q := by
  let E := fun j => {ω | noiseBad (lev j ω) a (w j ω)}
  let b := fun j ω => K*(lev j ω)^(a*s)
  have hl (j : ℕ) : Measurable (lev j) := (hlm j).mono (F.le 0) le_rfl
  have he (j : ℕ) : MeasurableSet (E j) :=
    (measurableSet_lt measurable_const (hl j)).inter
      (measurableSet_lt ((hl j).pow_const (-a)) (continuous_abs.measurable.comp ((hwm j).mono (F.le (j+1)) le_rfl)))
  have hb (j : ℕ) : Measurable[F 0] (b j) := measurable_const.mul ((hlm j).pow_const _)
  have hb0 (j : ℕ) (ω : Ω) : 0 ≤ b j ω := mul_nonneg hK (Real.rpow_nonneg (hl0 j ω) _)
  have hbK (j : ℕ) (ω : Ω) : b j ω ≤ K :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_one (hl0 j ω) (hl1 j ω) (mul_nonneg ha hs.le)) hK).trans_eq (mul_one K)
  have hbi (j : ℕ) : Integrable (b j) μ :=
    Integrable.mono' (integrable_const K) ((hb j).mono (F.le 0) le_rfl).aestronglyMeasurable
      (Eventually.of_forall (fun ω => by rw [Real.norm_of_nonneg (hb0 j ω)];exact hbK j ω))
  have hbound (j : ℕ) : μ[(E j).indicator (fun _ => (1:ℝ)) | F 0] ≤ᵐ[μ] b j := by
    apply conditional_initial_bound (F 0) (F j) μ (F.mono (Nat.zero_le j)) (F.le j) _ (b j) (hbi j) (hb j).stronglyMeasurable
    exact conditional_noise_tail (F j) μ (F.le j) (lev j) (w j) a s K
      ((hlm j).mono (F.mono (Nat.zero_le j)) le_rfl) ((hwm j).mono (F.le (j+1)) le_rfl)
      (hl0 j) (hl1 j) ha hs (hwi j) (hmom j)
  have hp (N : ℕ) (ω : Ω) : ∑ j ∈ Finset.range N, b j ω ≤ K*Q := by
    simp only [b,←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hK
    exact ((hsum ω).sum_le_tsum _ (fun j _ => Real.rpow_nonneg (hl0 j ω) _)).trans (hQ ω)
  have h := conditional_union_bound (F 0) μ (F.le 0) E he b (fun _ => K*Q) hbi
    (integrable_const _) stronglyMeasurable_const hbound hp
  have heq : {ω | noiseTime (fun j => lev j ω) (fun j => w j ω) a < ⊤}=⋃ j, E j := by
    ext ω
    simp only [Set.mem_setOf_eq,noise_time_finite,Set.mem_iUnion,E]
  simpa only [heq] using h

theorem trace_inverse_product_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (A H : Ω → Mat d) (hA : Measurable A) (hH : Measurable H) :
    Measurable (fun ω => Matrix.trace ((A ω)⁻¹*H ω)) := by
  have hi := (measurable_matrix_inverse d).comp hA
  apply Finset.measurable_sum
  intro i _
  change Measurable (fun ω => ∑ k, (A ω)⁻¹ i k*H ω k i)
  apply Finset.measurable_sum
  intro k _
  exact (((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hi)).mul
    ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp hH)))

theorem known_noise_stop_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) {d : ℕ}
    (I₀ : Ω → Mat d) (H : ℕ → Ω → Mat d)
    (hIm : Measurable[F 0] I₀) (hHm : ∀ j, Measurable[F 0] (H j))
    (hI : ∀ ω, (I₀ ω).PosDef) (hH : ∀ j ω, (H j ω).PosSemidef)
    (w : ℕ → Ω → ℝ) (s K Dt L : ℝ) (hs : 2 < s) (hs3 : s < 3) (hK : 0 ≤ K)
    (hDt : 0 < Dt) (hDtL : Dt ≤ L)
    (hlower : ∀ ω (x : Vec d), L*coordinateSquare x ≤ x ⬝ᵥ(I₀ ω*ᵥx))
    (htrace : ∀ j ω, Matrix.trace (H j ω) ≤ Dt)
    (hwm : ∀ j, Measurable[F (j+1)] (w j))
    (hwi : ∀ j, Integrable (fun ω => |w j ω|^s) μ)
    (hmom : ∀ j, μ[fun ω => |w j ω|^s | F j] ≤ᵐ[μ] fun _ => K) :
    let lev := fun j ω => Matrix.trace ((informationPrefix (I₀ ω) (fun k => H k ω) j)⁻¹*H j ω)
    μ[({ω | noiseTime (fun j => lev j ω) (fun j => w j ω) (noiseExponent s) < ⊤}).indicator (fun _ => (1:ℝ)) | F 0] ≤ᵐ[μ]
      fun _ => K*((2*Dt^((s-2)/4)/((s-2)/4))*d)*L^(-(s-2)/4) := by
  intro lev
  let a := noiseExponent s
  obtain ⟨ha,ha2,has,has2,_,_,hid⟩ := noise_exponent_properties s hs hs3
  have hL : 0 < L := hDt.trans_le hDtL
  have hA (n : ℕ) (ω : Ω) : (informationPrefix (I₀ ω) (fun k => H k ω) n).PosDef :=
    information_prefix_positive _ (hI ω) _ (fun k => hH k ω) n
  have halower (n : ℕ) (ω : Ω) (x : Vec d) : L*coordinateSquare x ≤ x ⬝ᵥ(informationPrefix (I₀ ω) (fun k => H k ω) n*ᵥx) := by
    rw [information_prefix_quadratic]
    exact (hlower ω x).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg (fun j _ => by simpa only [star_trivial] using (hH j ω).2 x)))
  have hlm (j : ℕ) : Measurable[F 0] (lev j) := @trace_inverse_product_measurable Ω (F 0) d _ _
    (@information_prefix_measurable Ω (F 0) d I₀ H hIm hHm j) (hHm j)
  have hl0 (j : ℕ) (ω : Ω) : 0 ≤ lev j ω := trace_inverse_psd_nonnegative _ _ (hA j ω) (hH j ω)
  have hl1 (j : ℕ) (ω : Ω) : lev j ω ≤ 1 := by
    have ht := (trace_inverse_bound _ _ (hA j ω) (hH j ω) L hL (halower j ω)).trans
      (div_le_div_of_nonneg_right (htrace j ω) hL.le)
    exact ht.trans ((div_le_one hL).mpr hDtL)
  have hsum (ω : Ω) := fir_leverage_real_sum (I₀ ω) (hI ω) (fun k => H k ω) (fun k => hH k ω)
    L Dt (a*s) hDt hDtL has has2 (hlower ω) (fun k => htrace k ω)
  have hQ (ω : Ω) : (∑' j, (lev j ω)^(a*s)) ≤ (2*Dt^(a*s-1)/(a*s-1))*d*L^(1-a*s) := by
    have hi := inverse_spectral_trace_bound (I₀ ω) (hI ω) L (a*s-1) hL (by linarith) (hlower ω)
    have hc : 0 ≤ 2*Dt^(a*s-1)/(a*s-1) := div_nonneg (by positivity) (by linarith)
    apply (hsum ω).2.trans
    have he : -(a*s-1)=1-a*s := by ring
    simpa only [he,mul_assoc] using mul_le_mul_of_nonneg_left hi hc
  have h := noise_stop_probability μ F lev w a s K _ ha.le (by linarith) hK hlm hwm hl0 hl1 hwi hmom (fun ω => (hsum ω).1) hQ
  have he : 1-a*s= -((s-2)/4) := by dsimp only [a];linarith
  simpa only [a,hid,he,neg_div,mul_assoc] using h

end Paper002.Moment
