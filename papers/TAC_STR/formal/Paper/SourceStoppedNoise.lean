import Paper.StoppedNoiseConsequences
import Paper.SourceClosedLeverage

set_option autoImplicit false
set_option maxHeartbeats 2400000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking Paper002.Moment.BurstWindow
open scoped BigOperators ENNReal ProbabilityTheory MatrixOrder
namespace GramCov.LocalEnergy

theorem source_admissible_weighted_noise (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q+1)
    (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) (γ Y κ c C : ℝ) (hγ : γ<1) (hY : 0≤Y)
    (hκ : 0<κ) (hc : 0<c) (hC : 0≤C) :
    let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
    ∃δ ρbase : ℝ,0<δ ∧ 0<ρbase ∧ ρbase<1 ∧
      ∀ρ : ℝ,ρbase≤ρ→ρ<1→∃Ctotal : ℝ,0≤Ctotal ∧
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (F : Filtration ℕ mΩ) (s₀ : Ω→Paper002.ClosedState p q)
        (r w : ℕ→Ω→ℝ) (H L D0 : Ω→ℝ),
      Measurable[F 0] s₀→(∀ω,(s₀ ω).1.2.PosDef)→
      (∀j,Measurable[F 0] (r j))→(∀j ω,|r j ω|≤Y)→
      (∀j,Measurable[F (j+1)] (w j))→
      (∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>κ)→
      Measurable[F 0] H→Measurable[F 0] L→Measurable[F 0] D0→
      (∀ω,1≤L ω)→(∀ω,L ω≤H ω)→(∀ω,D0 ω≤L ω)→
      let state:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let e:=fun j ω=>canonicalError p q m k truth (state j ω).1.1 Ac Bc S W hbij
      let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
      let M:=fun j ω=>Γᵀ*(state j ω).1.2*Γ
      let φ:=fun j ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)
      let B:=fun j ω=>referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j
      let η:=fun j ω=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j-
        Paper002.closedPhi p q (fixedStateRun p q truth (state j ω).1.1 (fun i=>r i ω) (fun i=>w i ω) j) (r j ω))
      let ψ:=fun j ω=>coordinateSquare (η j ω)
      let g:=fun j ω=>coordinateSquare (coordinateScaling (e j ω)*ᵥactualGain (A0 ω) (fun i=>φ i ω) j)
      let keep:=sourceAdmissible e (fun j ω=>Paper002.closedGain p q (state j ω)) B M D0 H δ c C
      (∀ω x,L ω*coordinateSquare x≤x ⬝ᵥ(A0 ω*ᵥx))→
      let f:=fun j ω=>retainedGainWeight L γ ψ g keep j ω*(w j ω)^2
      (∀ᵐω∂μ,Summable (fun j=>f j ω)) ∧ Integrable (fun ω=>∑'j,f j ω) μ ∧
        (μ[(fun ω=>∑'j,f j ω)|F 0]≤ᵐ[μ]fun ω=>Ctotal*(L ω)^(γ-1)) ∧
        ∀ ε : ℝ,0<ε→
          μ[({ω | ∃ N : ℕ,ε<(∑j∈Finset.range N,f j ω)}).indicator (fun _=>(1:ℝ))|F 0]≤ᵐ[μ]
            fun ω=>(Ctotal*(L ω)^(γ-1))/ε := by
  dsimp only
  let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
  obtain ⟨δ,Cn,Cr,ρbase,hδ,hCn,hCr,hρbase,hρbase1,hleverage⟩:=source_closed_leverage_bounds p q m k truth D Ac Bc
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW
  obtain ⟨Br,hBr,hrr⟩:=source_true_reference_coordinate_bound p q (m+(k+1)) truth
    (by simpa only [hmodelB] using hmin) Γ Y hY
  let Kg:=(c+C)/c^2
  let Cu:=3*(2*((c+C)/c^2)*Cn+c⁻¹*Cr^2/(1-ρbase)+c⁻¹)
  have hKg : 0≤Kg:=by dsimp only [Kg];positivity
  have hCu : 0≤Cu:=by dsimp only [Cu];have hd:=sub_pos.mpr hρbase1;positivity
  refine ⟨δ,ρbase,hδ,hρbase,hρbase1,?_⟩
  intro ρ hρbaseρ hρ1
  have hρ : 0<ρ:=hρbase.trans_le hρbaseρ
  obtain ⟨Ct,hCt,hnoise⟩:=source_stopped_weighted_noise (m+(k+1)) ρ γ Br κ Kg Cu
    hρ.le hρ1 hγ hBr hκ hKg hCu
  refine ⟨Ct,hCt,?_⟩
  intro Ω mΩ μ _ F s₀ r w H L D0 hs hI hr hrb hw hvar hH hL hD hL1 hHL hDL
  let state:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  let e:=fun j ω=>canonicalError p q m k truth (state j ω).1.1 Ac Bc S W hbij
  let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
  let M:=fun j ω=>Γᵀ*(state j ω).1.2*Γ
  let φ:=fun j ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)
  let B:=fun j ω=>referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j
  let η:=fun j ω=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j-
    Paper002.closedPhi p q (fixedStateRun p q truth (state j ω).1.1 (fun i=>r i ω) (fun i=>w i ω) j) (r j ω))
  let ψ:=fun j ω=>coordinateSquare (η j ω)
  let g:=fun j ω=>coordinateSquare (coordinateScaling (e j ω)*ᵥactualGain (A0 ω) (fun i=>φ i ω) j)
  let gain:=fun j ω=>Paper002.closedGain p q (state j ω)
  let keep:=sourceAdmissible e gain B M D0 H δ c C
  intro hprior
  have hAL (ω : Ω) : L ω • (1 : Mat (m+(k+1)))≤A0 ω :=
    prior_order_from_quadratic (A0 ω)
      (rectangular_congruence_positive Γ (s₀ ω).1.2 (hI ω)
        (source_coordinate_bijective p q m k Ac Bc S W hbij).1) (L ω) (hprior ω)
  have hAm : Measurable[F 0] A0:=@fixed_congruence_measurable Ω (F 0) _ _ Γ _ hs.fst.snd
  have hA0 (ω : Ω) : (A0 ω).PosDef:=rectangular_congruence_positive Γ (s₀ ω).1.2 (hI ω)
    (source_coordinate_bijective p q m k Ac Bc S W hbij).1
  have hφm (j : ℕ) : Measurable[F j] (φ j):=source_coordinate_regressor_adapted F p q _ truth Γ s₀ hs r w hr hw j
  have hem (j : ℕ) : Measurable[F j] (e j):=source_coordinate_error_adapted F p q m k truth Ac Bc S W hbij s₀ hs r w hr hw j
  have hηm (j : ℕ) : Measurable[F j] (η j):=source_tracking_deviation_adapted F p q _ truth Γ s₀ hs r w hr hw j
  have hψm (j : ℕ) : Measurable[F j] (ψ j):=by
    simpa only [ψ,coordinate_square_euclidean] using (@euclidean_norm_measurable Ω (F j) _ _ (hηm j)).pow_const 2
  have hgm (j : ℕ) : Measurable[F j] (g j):=source_scaled_gain_adapted F p q m k truth Ac Bc S W hbij Γ s₀ hs r w hr hw j
  have hrrm (j : ℕ) : Measurable[F 0] (rr j):=@source_true_reference_initial_measurable Ω (F 0) p q _ truth Γ r hr j
  have hBm (j : ℕ) : Measurable[F j] (B j):=
    (@reference_envelope_measurable Ω (F 0) _ A0 P rr H hAm hrrm hH j).mono (F.mono (Nat.zero_le j)) le_rfl
  have hMm (j : ℕ) : Measurable[F j] (M j):=@fixed_congruence_measurable Ω (F j) _ _ Γ _
    (source_closed_run_adapted F p q truth s₀ hs r w hr hw j).fst.snd
  have hgainm (j : ℕ) : Measurable[F j] (gain j):=
    (measurable_pi_apply (Fin.natAdd p 0)).comp (source_closed_run_adapted F p q truth s₀ hs r w hr hw j).fst.fst
  have hkeep (j : ℕ) : MeasurableSet[F j] {ω|keep j ω}:=
    source_admissible_measurable F e gain B M D0 H δ c C hem hgainm hBm hMm hD hH j
  let hh:=fun j ω=>Paper002.leverage (Paper002.information (A0 ω) (fun i=>φ i ω) j) (φ j ω)
  let ell:=fun (j : ℕ) ω=>Real.log (1+(j:ℝ)/H ω)
  have hhn (j : ℕ) (ω : Ω) : 0≤hh j ω:=Paper002.leverage_nonnegative _ _
    (Paper002.information_positive_all (A0 ω) (fun i=>φ i ω) (hA0 ω) j)
  have hellm (j : ℕ) : Measurable[F j] (ell j):=
    ((measurable_const.add (measurable_const.div hH)).log).mono (F.mono (Nat.zero_le j)) le_rfl
  have helln (j : ℕ) (ω : Ω) : 0≤ell j ω:=Real.log_nonneg
    (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans ((hL1 ω).trans (hHL ω)))))
  have hbnd (j : ℕ) (ω : Ω) (hk : keep j ω) := hleverage (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)
    j c C (L ω) (H ω) (D0 ω) (hI ω) hk.1 hk.2.1 hc hC (hL1 ω) (hHL ω) (hDL ω)
    (hprior ω) hk.2.2.1 hk.2.2.2
  have hgain (j : ℕ) (ω : Ω) (hk : keep j ω) :
      g j ω≤Kg*hh j ω/((L ω+(j:ℝ))*(1+hh j ω)^2):=by
    have hb:=(hbnd j ω hk).2
    change g j ω≤((c+C)/(c^2*(L ω+(j:ℝ))))*hh j ω/(1+hh j ω)^2 at hb
    exact hb.trans_eq (by simp only [Kg,div_eq_mul_inv,_root_.mul_inv_rev];ring)
  have hPs : Pᵀ=P:=by dsimp only [P];rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  have hPi : P*P=P:=by
    dsimp only [P]
    rw [Matrix.mul_assoc,←Matrix.mul_assoc (strongEmbedding m (k+1))ᵀ, strong_embedding_isometry,Matrix.one_mul]
  have hupper (j : ℕ) (ω : Ω) (hk : keep j ω) :
      hh j ω≤Cu*((noiseEnvelope ρ w (j+0) ω)^2/(L ω+(j:ℝ))+
        referenceLeverage (A0 ω) P (fun i=>rr i ω) (H ω) ρ j+ψ j ω/(L ω+ell j ω)):=by
    have hb : hh j ω≤Cu*((noiseEnvelope ρbase w j ω)^2/(L ω+(j:ℝ))+
        referenceLeverage (A0 ω) P (fun i=>rr i ω) (H ω) ρbase j+ψ j ω/(L ω+ell j ω)):=by
      simpa only [noiseEnvelope] using (hbnd j ω hk).1
    have hv : noiseEnvelope ρbase w j ω≤noiseEnvelope ρ w j ω:=by
      exact finite_noise_envelope_monotone ρbase ρ hρbase.le hρbaseρ (fun i=>w i ω) j
    have hvs:=pow_le_pow_left₀ (noise_envelope_nonnegative ρbase hρbase.le w j ω) hv 2
    have hvfrac:=div_le_div_of_nonneg_right hvs
      (add_nonneg (zero_le_one.trans (hL1 ω)) (Nat.cast_nonneg j))
    have href:=reference_leverage_rate_mono (A0 ω) P (hA0 ω) hPs hPi (fun i=>rr i ω)
      (H ω) ρbase ρ (lt_of_lt_of_le zero_lt_one ((hL1 ω).trans (hHL ω))) hρbase.le hρbaseρ j
    simpa only [Nat.add_zero] using hb.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (add_le_add hvfrac href) (ψ j ω/(L ω+ell j ω))) hCu)
  have hresult:=hnoise μ F A0 P rr H L hA0 hPs hPi hAm hrrm hH hL hL1 hHL hAL hprior
    (fun j ω=>hrr (fun i=>r i ω) (fun i=>hrb i ω) j) ψ g hh ell w keep 0
    hψm (fun j ω=>Finset.sum_nonneg (fun i _=>sq_nonneg _)) hgm
    (fun j ω=>Finset.sum_nonneg (fun i _=>sq_nonneg _)) hellm helln hkeep hhn hw hvar hgain hupper
  refine ⟨hresult.1,hresult.2.1,hresult.2.2,?_⟩
  intro ε hε
  apply nonnegative_prefix_conditional_tail μ (F 0) (F.le 0)
    (fun j ω=>retainedGainWeight L γ ψ g keep j ω*(w j ω)^2)
    (fun ω=>Ct*(L ω)^(γ-1)) _ _ hresult.1 hresult.2.1 hresult.2.2 ε hε
  · intro j
    exact ((retained_gain_weight_predictable F L γ ψ g keep hL hψm hgm hkeep j).mono
      (F.le j) le_rfl).mul (((hw j).mono (F.le (j+1)) le_rfl).pow_const 2)
  · intro j ω
    exact mul_nonneg (retained_gain_weight_nonnegative L γ ψ g keep
      (fun ω=>zero_le_one.trans (hL1 ω))
      (fun j ω=>Finset.sum_nonneg (fun i _=>sq_nonneg _)) j ω) (sq_nonneg _)

end GramCov.LocalEnergy
