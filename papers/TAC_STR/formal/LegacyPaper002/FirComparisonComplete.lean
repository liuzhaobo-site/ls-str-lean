import LegacyPaper002.FirComparisonMeasurable

set_option autoImplicit false
universe u
open Matrix Polynomial Set MeasureTheory ProbabilityTheory Filter
namespace Paper002.Moment

noncomputable def FirComparisonStatement {q : ℕ} (b : Vec (q+1))
    (δ ρ c κ Kout M Y s Km C Dt L₀ : ℝ) : Prop :=
  ∀ L ≥ L₀, ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState 0 q) (hs₀ : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ),
    (∀ j, Measurable[F 0] (r j)) → (∀ j, Measurable[F (j+1)] (w j)) →
    (∀ j ω, |r j ω| ≤ Y) → (∀ ω, (s₀ ω).1.2.PosDef) →
    (∀ ω (x : Vec (q+1)), L*coordinateSquare x ≤ x ⬝ᵥ(firActualInformation q (s₀ ω)*ᵥx)) →
    (∀ ω (i : Fin q), |(s₀ ω).2.2 i| ≤ M) →
    (∀ ω, (firActualParameter q (s₀ ω)-b) ⬝ᵥ(firActualInformation q (s₀ ω)*ᵥ(firActualParameter q (s₀ ω)-b)) ≤ L*δ^2/16) →
    (∀ j, Integrable (fun ω => |w j ω|^s) μ) →
    (∀ j, μ[fun ω => |w j ω|^s | F j] ≤ᵐ[μ] fun _ => Km) →
    let truth := Fin.append (fun i : Fin 0 => Fin.elim0 i) b
    let run := fun n ω => closedRun 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
    let H := fun n ω => firProfile ρ (firKnownRegressor (Polynomial.ofFn (q+1) b) (fun j => r j ω) (q+1)) n
    let lev := fun j ω => Matrix.trace ((informationPrefix (firActualInformation q (s₀ ω)) (fun k => H k ω) j)⁻¹*H j ω)
    let ζ := fun n ω => knownError κ C (1-noiseExponent s) (fun j => lev j ω) n
    let Hstar := fun n ω => knownMajorant (fun j => H j ω) (fun j => ζ j ω) n
    let Tw := fun ω => noiseTime (fun j => lev j ω) (fun j => w j ω) (noiseExponent s)
    let Tθ := fun ω => parameterTime b δ (fun j => run j ω)
    let S := fun ω => min (Tθ ω) (Tw ω)
    (∀ n, Measurable[F 0] (Hstar n)) ∧ (∀ n ω, (Hstar n ω).PosSemidef) ∧
    (∀ n : ℕ, MeasurableSet[F n] {ω | Tw ω ≤ (n:WithTop ℕ)}) ∧
    (∀ n : ℕ, MeasurableSet[F n] {ω | Tθ ω ≤ (n:WithTop ℕ)}) ∧
    (μ[({ω | Tw ω < ⊤}).indicator (fun _ => (1:ℝ)) | F 0] ≤ᵐ[μ]
      fun _ => (Km*((2*Dt^((s-2)/4)/((s-2)/4))*(q+1:ℕ)))*L^(-(s-2)/4)) ∧
    (∀ n : ℕ, ∀ ω, (n:WithTop ℕ) < S ω → ∀ x : Vec (q+1),
      x ⬝ᵥ(Matrix.vecMulVec (firActualRegressor q (run n ω) (r n ω)) (firActualRegressor q (run n ω) (r n ω))*ᵥx) ≤
        Kout*(x ⬝ᵥ(Hstar n ω*ᵥx))) ∧
    (∀ n : ℕ, ∀ ω, (n:WithTop ℕ) ≤ S ω → ∀ x : Vec (q+1),
      2*c*(x ⬝ᵥ(informationPrefix (firActualInformation q (s₀ ω)) (fun j => Hstar j ω) n*ᵥx)) ≤
        x ⬝ᵥ(firActualInformation q (run n ω)*ᵥx))

theorem fir_comparison {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0) :
    ∃ δ ρ c κ Kout : ℝ, 0 < δ ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < c ∧ c ≤ 1/2 ∧
      0 ≤ κ ∧ κ < 1 ∧ 1 ≤ Kout ∧
    ∀ M Y s Km : ℝ, 0 ≤ M → 0 ≤ Y → 2 < s → s < 3 → 0 ≤ Km →
      ∃ C Dt L₀ : ℝ, 0 ≤ C ∧ 0 < Dt ∧ 0 < L₀ ∧ Dt ≤ L₀ ∧
        FirComparisonStatement.{u} b δ ρ c κ Kout M Y s Km C Dt L₀ := by
  obtain ⟨D⟩ := fir_filters b hB
  obtain ⟨δ,ρ,c,κ,hδ,hδD,hρ,hρ1,hc,hc1,hcr,hκ,hκ1,hκD,hsmall⟩ := fir_comparison_parameters b hB D
  have hρ0 : 0 < ρ := (sq_nonneg D.decay).trans_lt hρ
  let W := D.coefficientC^2/(1-D.decay^2/ρ)
  have hW : 0 ≤ W := div_nonneg (sq_nonneg _) (sub_nonneg.mpr ((div_le_one hρ0).mpr hρ.le))
  let Kout := 2*(W+1)
  have hKout : 1 ≤ Kout := by dsimp [Kout];linarith
  refine ⟨δ,ρ,c,κ,Kout,hδ,hρ0,hρ1,hc,by linarith,hκ,hκ1,hKout,?_⟩
  intro M Y s Km hM hY hs hs3 hKm
  obtain ⟨ha,ha2,_,_,_,_,_⟩ := noise_exponent_properties s hs hs3
  obtain ⟨C,Dt₀,L₁,hC,hDt₀,hL₁,hDtL₁,hDet⟩ := fir_uniform_comparison b hB D δ ρ c κ M Y (noiseExponent s)
    hδ hδD hρ hρ1 hc hc1 hcr hκ hκ1 hκD hsmall hM hY ha ha2
  let Dt := 1+((q+1:ℕ)*(Y*(∑' k, |PowerSeries.coeff k (Polynomial.ofFn (q+1) b : PowerSeries ℝ)⁻¹|))^2)/(1-ρ)
  have hd : 0 < 1-ρ := sub_pos.mpr hρ1
  have hDt : 0 < Dt := by dsimp [Dt];positivity
  let L₀ := max L₁ Dt
  refine ⟨C,Dt,L₀,hC,hDt,hL₁.trans_le (le_max_left _ _),le_max_right _ _,?_⟩
  intro L hL Ω mΩ μ hμ F s₀ hs₀ r w hr hw hrb hI₀ hlower hhist henergy hwi hmom truth run H lev ζ Hstar Tw Tθ S
  have hL1 : L₁ ≤ L := (le_max_left _ _).trans hL
  have hDtL : Dt ≤ L := (le_max_right _ _).trans hL
  have hLpos : 0 < L := hL₁.trans_le hL1
  have hpoint (ω : Ω) := hDet L hL1 (s₀ ω) (hI₀ ω) (hlower ω) (hhist ω)
    (initial_parameter_distance b δ L hδ.le hLpos (s₀ ω) (hlower ω) (henergy ω))
    (fun j => r j ω) (fun j => w j ω) (fun j => hrb j ω)
  have hψm (n : ℕ) : Measurable[F 0] (fun ω => firKnownRegressor (Polynomial.ofFn (q+1) b) (fun j => r j ω) (q+1) n) :=
    fir_known_regressor_measurable (F 0) _ r hr _ n
  have hHm (n : ℕ) : Measurable[F 0] (H n) := fir_profile_measurable (F 0) ρ _ hψm n
  have hIm : Measurable[F 0] (fun ω => firActualInformation q (s₀ ω)) :=
    @fir_actual_information_measurable Ω (F 0) q s₀ hs₀
  have hlevm (n : ℕ) : Measurable[F 0] (lev n) := @trace_inverse_product_measurable Ω (F 0) (q+1) _ _
    (@information_prefix_measurable Ω (F 0) (q+1) _ H hIm hHm n) (hHm n)
  have hζm (n : ℕ) : Measurable[F 0] (ζ n) := @known_error_measurable Ω (F 0) κ C (1-noiseExponent s) lev hlevm n
  have hHmstar (n : ℕ) : Measurable[F 0] (Hstar n) := @known_majorant_measurable Ω (F 0) (q+1) H ζ hHm hζm n
  have htrace (n : ℕ) (ω : Ω) : Matrix.trace (H n ω) ≤ Dt :=
    (fir_actual_profile_trace (Polynomial.ofFn (q+1) b) (fun j => r j ω) Y ρ hY hρ0.le hρ1 hB (fun j => hrb j ω) (q+1) n).trans (by dsimp [Dt];linarith)
  refine ⟨hHmstar,fun n ω => (hpoint ω).1 n,noise_time_measurable_prefix F lev w (noiseExponent s) hlevm hw,?_,?_,?_,?_⟩
  · exact parameter_time_measurable_prefix F b δ run (closed_run_initial_adapted F 0 q truth s₀ hs₀ r w hr hw)
  · exact known_noise_stop_probability μ F _ H hIm hHm (fun ω => fir_actual_information_positive q (s₀ ω) (hI₀ ω))
      (fun n ω => fir_profile_positive ρ _ hρ0.le n) w s Km Dt L hs hs3 hKm hDt hDtL hlower htrace hw hwi hmom
  · intro n ω hn x
    exact (hpoint ω).2.1 n hn x
  · intro n ω hn x
    exact (hpoint ω).2.2 n hn x

end Paper002.Moment
