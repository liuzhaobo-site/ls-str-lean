import Paper.BurstTransitionInitial
import Paper.SourceIdealApplication
import Paper.BurstRecordExtraState
import Paper.SourceNoiseSpectralRadius
import Paper.BurstNoiseStatePower
import Paper.BurstOriginalCrossSmall
import Paper.BurstOriginalDataCoordinates
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Asymptotics Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy GramCov.FrozenDerivative GramCov.FrozenTracking GuoGlobal
universe u
-- latex/main.tex:995-1003. All actual original burst initial data, including true Z and same noise state, on the same G_n.
theorem source_original_burst_transition_ready (guo : GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Vec (p+(q+1))) (hp : 1≤p) (a k : ℕ) (Ac Bc D : ℝ[X])
    (hfactorA : 1-impulseOutputPolynomial p q truth=1+D*Ac) (hdk : D.natDegree≤k)
    (hfactor : impulseInputPolynomial p q truth=D*Bc)
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hAdegr : Ac=0 ∨ Ac.natDegree+k≤p) (hBdegr : Bc.natDegree+k<q+1)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q+1)
    (hsize : (a+1)+k+1=p+(q+1))
    (S : (Fin (a+1)→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hRightInv : (GramCov.SourceWeak.numeratorCoefficientMap p (q+1) (a+1) Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat (a+1)) (hW : IsUnit W)
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (cP : Fin (a+1)→ℕ→ℝ)
    (hcPlaw : ∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=
      (sourceWhitenedTransferNumerator p (q+1) (a+1) D S W i:PowerSeries ℝ))
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : ClosedState p q)
    (r w : ℕ → Ω → ℝ) (hr : ∀ n,Measurable[F 0] (r n)) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hI : s₀.1.2.PosDef) (σ ν γ γ₁ : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hγ : 2/ν<γ) (hγ1 : γ<1) (hγγ₁ : (1+γ)/2<γ₁) (hγ₁ : γ₁<1)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ] fun _ => 0)
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐ ω ∂μ,∃ Y : ℝ,∀ n,|r n ω|≤Y)
    (hdefined : ∀ᵐ ω ∂μ,∀ n,closedGain p q
      (closedRun p q truth s₀ (fun j => r j ω) (fun j => w j ω) n)≠0)
    (ξ : ℕ→Ω→Vec (a+1)) (Cξ : Ω→ℝ) (ρ : ℝ) (hρ : 0≤ρ) (hρ1 : ρ<1)
    (hCξ : ∀ω,0≤Cξ ω) (hξ : ∀n ω,‖WithLp.toLp 2 (ξ n ω)‖≤Cξ ω*ρ^n)
    (Zprior : Matrix (Fin (a+1)) (Fin (k+1)) ℝ) :
    let Tfilter:=GramCov.SourceWeak.sourceWhitenedTransferNumerator p (q+1) (a+1) D S W
    let b:=Polynomial.toFn (a+1) Bc
    let Fz:=GramCov.CanonicalNoise.conjugateState (-W) (GramCov.CanonicalNoise.companionMatrix b)
    let cz:=(-W)*ᵥGramCov.CanonicalNoise.inputImpulse b
    (∀ n : ℕ,MeasurableSet[F (n+(p+(q+1)))] {ω | (∑ j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2}) ∧
    let Γ := GramCov.LocalEnergy.sourceCoordinateMatrix p q (a+1) k Ac Bc S W
    let e : Fin ((a+1)+(k+1)) ≃ Fin (p+(q+1)) := finCongr (by omega)
    let Γs := Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let P := Matrix.reindex e.symm e.symm (rangeProjection (actualImpulseGram p q truth Γs (p+(q+1)))
      (actual_impulse_gram_positive p q truth Γs (p+(q+1))))
    let VK:=Γ*(1-P)
    let hbij:=actual_parameter_map_bijective p q (a+1) k Ac Bc hcop hAc hBc hAdegr hBdegr htight hsize S hRightInv W hW
    ∀ᵐ ω ∂μ,(∀ n : ℕ,(3:ℝ)/4≤μ[({x | (∑ j∈Finset.range (p+(q+1)),w (n+j) x^2)≤
      4*((p+(q+1):ℕ):ℝ)*σ^2}.indicator (fun _ => (1:ℝ)))|F n] ω) ∧
      ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ε : ℝ,0<ε → ∀ᶠ (n : ℕ) in atTop,
      |truth (Fin.natAdd p 0)|/2≤|closedGain p q
        (closedRun p q truth s₀ (fun j => r j ω) (fun j => w j ω) n)-truth (Fin.natAdd p 0)| →
      ((n:ℕ):ℝ)^γ₁≤(closedInput p q
        (closedRun p q truth s₀ (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2 →
      (∑ j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2 →
      let J := (closedInput p q (closedRun p q truth s₀ (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2/
        (Real.log (Real.exp 1+((n:ℕ):ℝ)))^((p+(q+1))-1)
      let Λ := (Real.log (Real.exp 1+((n:ℕ):ℝ)))^(2*((p+(q+1))-1))
      (∀ v : Vec ((a+1)+(k+1)),c*(min ((n:ℕ):ℝ) J*‖WithLp.toLp 2 v‖^2+J*‖WithLp.toLp 2 (P*ᵥv)‖^2)≤
        v ⬝ᵥ((Γᵀ*(closedRun p q truth s₀ (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.2*Γ)*ᵥv)) ∧
      (let state:=closedRun p q truth s₀ (fun j=>r j ω) (fun j=>w j ω) (n+(p+(q+1)))
       let ec:=coordinateVector (canonicalError p q (a+1) k truth state.1.1 Ac Bc S W hbij)
       ec ⬝ᵥ((Γᵀ*state.1.2*Γ)*ᵥec))≤C*Real.log (Real.exp 1+(n:ℝ)) ∧
      GuoBursts.physicalHistorySquare p q (closedRun p q truth s₀
        (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1))))≤C*J*Λ ∧
      Matrix.trace (Γᵀ*(closedRun p q truth s₀ (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.2*Γ)≤
        C*(((n:ℕ):ℝ)+J*Λ) ∧
      ‖WithLp.toLp 2 (actualFullExpandedState p q (a+1) k ((a+1)+(k+1)) truth Ac Bc
        Tfilter cP Fz cz VK s₀ (fun j=>r j ω) (fun j=>w j ω) (n+(p+(q+1))))‖^2≤C*J*Λ ∧
      ‖WithLp.toLp 2 (actualFullKernelState p q ((a+1)+(k+1)) truth VK s₀ (fun j=>r j ω) (fun j=>w j ω) (n+(p+(q+1))))‖^2≤ε*min ((n:ℕ):ℝ) J ∧
      ‖WithLp.toLp 2 (GramCov.linearNoiseRun Fz cz (fun j (_ : Unit)=>w j ω) (n+(p+(q+1))) ())‖^2+
        (Cξ ω)^2*ρ^(2*(n+(p+(q+1))))≤C*((n:ℕ):ℝ)^γ ∧
      ‖GramCov.euclideanOperator (Zprior+crossPrefix
        (fun t=>GramCov.linearNoiseRun Fz cz (fun j (_ : Unit)=>w j ω) t ()+ξ t ω)
        (fun t=>fun i : Fin (k+1)=>(polynomialFilter Bc (actualInputSignal p q truth s₀ (fun j=>r j ω) (fun j=>w j ω))-
          polynomialFilter Ac (actualOutputSignal p q truth s₀ (fun j=>r j ω) (fun j=>w j ω))) ((t:ℤ)-(i:ℤ)))
        (n+(p+(q+1))))‖^2≤ε*J^2 := by
  dsimp only
  let Tfilter:=sourceWhitenedTransferNumerator p (q+1) (a+1) D S W
  let b:=Polynomial.toFn (a+1) Bc
  let Fz:=GramCov.CanonicalNoise.conjugateState (-W) (GramCov.CanonicalNoise.companionMatrix b)
  let cz:=(-W)*ᵥGramCov.CanonicalNoise.inputImpulse b
  let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
  let e : Fin ((a+1)+(k+1)) ≃ Fin (p+(q+1)):=finCongr (by omega)
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let P:=Matrix.reindex e.symm e.symm (rangeProjection (actualImpulseGram p q truth Γs (p+(q+1)))
    (actual_impulse_gram_positive p q truth Γs (p+(q+1))))
  let VK:=Γ*(1-P)
  let hbij:=actual_parameter_map_bijective p q (a+1) k Ac Bc hcop hAc hBc hAdegr hBdegr htight hsize S hRightInv W hW
  have hγγ : γ<γ₁:=by linarith only [hγ1,hγγ₁]
  have hmin : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0:=by
    intro z hz
    simpa only [input_polynomial_ofFn,GramCov.GrowthState.trueInputCoefficients,Polynomial.eval_map,
      Polynomial.aeval_def] using hB z hz
  obtain ⟨hD,hBcmin⟩:=factored_minimum_phase _ D Bc hfactor hmin
  have hdegree : Bc.natDegree<a+1:=by omega
  have hmap : ∀z : ℂ,‖z‖≤1 → (Bc.map Complex.ofRealHom).eval z≠0:=by
    simpa only [Polynomial.eval_map,Polynomial.aeval_def] using hBcmin
  have hc:=GramCov.RecordMeasure.source_canonical_noise_summable a Bc hdegree hmap W hW
  have hF:=GramCov.PlantData.source_canonical_noise_spectralRadius a Bc hdegree hmap W hW
  have hbase:=source_actual_burst_transition_initial_data guo p q truth hp a k Ac Bc D hfactorA hfactor
    hcop hAc hBc hAdegr hBdegr htight hsize S hRightInv W hW hB μ F (fun _=>s₀) measurable_const
    r w hr hw (fun _=>hI) σ ν γ γ₁ hσ hν hγ hγγ hγ₁ hmean hvar hhigh href hdefined
  obtain ⟨cP',hcP,hclaw,hmeas,hbase⟩:=hbase
  have heq : cP'=cP:=fixed_record_kernel_unique Tfilter Bc hBc cP' cP hclaw hcPlaw
  subst cP'
  refine ⟨hmeas,?_⟩
  have hnoise:=source_original_burst_noise_state_power_ae (a+1) (p+(q+1)) Fz cz hc μ F w hw ν γ ρ hν hγ hρ hρ1.le Cξ hhigh
  have hcross:=source_original_good_burst_cross_small guo p q k (a+1) truth D Ac Bc hfactorA hfactor hD hdk hAc
    hAdegr hBdegr hB Fz cz hF hc Zprior s₀ hI μ F r w σ ν γ γ₁ hσ hν hγ hγ1 hγγ₁ hγ₁ hr href hw
    hmean hvar hhigh hdefined ξ Cξ ρ hρ hρ1 hCξ hξ
  have hsmall:=actual_projected_burst_kernel_state_small p q ((a+1)+(k+1)) ((p+(q+1))-1) e truth hmin Γ
    μ F (fun _=>s₀) r w hw ν γ γ₁ hν hγ hγγ hγ₁ hhigh
  filter_upwards [hbase,hnoise,hcross,hsmall] with ω hb hn hz hsk
  obtain ⟨c,C,hcpos,hC,hb⟩:=hb.2
  obtain ⟨Cn,hCn,hn⟩:=hn
  refine ⟨hz.1,c,C+Cn,hcpos,by positivity,?_⟩
  intro ε hε
  filter_upwards [hb,hz.2 ε hε,hsk ε hε,eventually_ge_atTop (1:ℕ)] with n hnb hnz hnk hn1 hbad hlarge hgood
  have hh:=hnb hbad hlarge hgood
  let κ:=Real.log (Real.exp 1+(n:ℝ))
  let U:=closedInput p q (closedRun p q truth s₀ (fun j=>r j ω) (fun j=>w j ω) n) (r n ω)
  let J:=U^2/κ^((p+(q+1))-1)
  let Λ:=κ^(2*((p+(q+1))-1))
  have hκ : 1≤κ:=by
    dsimp [κ]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) n))
  have hJ : 0≤J:=by dsimp [J];positivity
  have hΛ : 0≤Λ:=by dsimp [Λ];positivity
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact source_actual_projection_information p q ((a+1)+(k+1)) e truth Γ _ c _ J hh.1
  · apply source_actual_canonical_energy_bound p q (a+1) k truth Ac Bc S W hbij s₀
      (fun j=>r j ω) (fun j=>w j ω) (n+(p+(q+1))) ((C+Cn)*κ)
    have hm:=mul_nonneg hCn.le (zero_le_one.trans hκ)
    nlinarith only [hh.2.1,hm]
  · have hm:=mul_nonneg hCn.le (mul_nonneg hJ hΛ)
    change _≤(C+Cn)*J*Λ
    nlinarith only [hh.2.2.1,hm]
  · have hm:=mul_nonneg hCn.le (add_nonneg (Nat.cast_nonneg (α:=ℝ) n) (mul_nonneg hJ hΛ))
    change _≤(C+Cn)*((n:ℝ)+J*Λ)
    nlinarith only [hh.2.2.2.1,hm]
  · have hm:=mul_nonneg hCn.le (mul_nonneg hJ hΛ)
    change _≤(C+Cn)*J*Λ
    nlinarith only [hh.2.2.2.2.1,hm]
  · exact hnk (U^2) hlarge
  · have hm:=mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg n) γ)
    have hnnoise:=hn n hn1
    change _≤(C+Cn)*(n:ℝ)^γ
    nlinarith only [hnnoise,hm]
  · exact hnz hbad hlarge hgood

end Paper002.Moment.BurstWindow
