import Paper.BurstWhole
import Paper.BurstKernelSmall
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GenuineNoise GuoGlobal GuoEndpoint GrowthNoise EndpointFinal FirStoppedScore
open GramCov.RecordMeasure GramCov.SourceWeak
universe u

-- latex/main.tex:298-317,995-1001. Same actual event, same original retained a_N and its kernel component.
theorem source_actual_burst_transition_initial_data (guo : GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Vec (p+(q+1))) (hp : 1≤p) (a k : ℕ) (Ac Bc D : ℝ[X])
    (hfactorA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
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
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState p q) (hs₀ : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ) (hr : ∀ n,Measurable[F 0] (r n)) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hS : ∀ ω,(s₀ ω).1.2.PosDef) (σ ν γ γ₁ : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hγ : 2/ν<γ) (hγγ₁ : γ<γ₁) (hγ₁ : γ₁<1)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ] fun _ => 0)
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐ ω ∂μ,∃ Y : ℝ,∀ n,|r n ω|≤Y)
    (hdefined : ∀ᵐ ω ∂μ,∀ n,closedGain p q
      (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)≠0) :
    let Tfilter:=GramCov.SourceWeak.sourceWhitenedTransferNumerator p (q+1) (a+1) D S W
    let b:=Polynomial.toFn (a+1) Bc
    let Fz:=GramCov.CanonicalNoise.conjugateState (-W) (GramCov.CanonicalNoise.companionMatrix b)
    let cz:=(-W)*ᵥGramCov.CanonicalNoise.inputImpulse b
    ∃ cP : Fin (a+1) → ℕ → ℝ,(∀ i,Summable (fun j : ℕ=>|cP i j|)) ∧
      (∀ i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=(Tfilter i:PowerSeries ℝ)) ∧
    (∀ n : ℕ,MeasurableSet[F (n+(p+(q+1)))] {ω | (∑ j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2}) ∧
    let Γ := GramCov.LocalEnergy.sourceCoordinateMatrix p q (a+1) k Ac Bc S W
    let e : Fin ((a+1)+(k+1)) ≃ Fin (p+(q+1)) := finCongr (by omega)
    let Γs := Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let P := Matrix.reindex e.symm e.symm (rangeProjection (actualImpulseGram p q truth Γs (p+(q+1)))
      (actual_impulse_gram_positive p q truth Γs (p+(q+1))))
    let VK:=Γ*(1-P)
    ∀ᵐ ω ∂μ,(∀ n : ℕ,(3:ℝ)/4≤μ[({x | (∑ j∈Finset.range (p+(q+1)),w (n+j) x^2)≤
      4*((p+(q+1):ℕ):ℝ)*σ^2}.indicator (fun _ => (1:ℝ)))|F n] ω) ∧
      ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ᶠ n in atTop,
      |truth (Fin.natAdd p 0)|/2≤|closedGain p q
        (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)-truth (Fin.natAdd p 0)| →
      ((n:ℕ):ℝ)^γ₁≤(closedInput p q
        (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2 →
      (∑ j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2 →
      let J := (closedInput p q (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2/
        (Real.log (Real.exp 1+((n:ℕ):ℝ)))^((p+(q+1))-1)
      let Λ := (Real.log (Real.exp 1+((n:ℕ):ℝ)))^(2*((p+(q+1))-1))
      (∀ v : Vec ((a+1)+(k+1)),c*(min ((n:ℕ):ℝ) J*‖WithLp.toLp 2 v‖^2+J*(v ⬝ᵥ(P*ᵥv)))≤
        v ⬝ᵥ((Γᵀ*(closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.2*Γ)*ᵥv)) ∧
      energy (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.2
        ((closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.1-truth)≤
          C*Real.log (Real.exp 1+((n:ℕ):ℝ)) ∧
      GuoBursts.physicalHistorySquare p q (closedRun p q truth (s₀ ω)
        (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1))))≤C*J*Λ ∧
      Matrix.trace (Γᵀ*(closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.2*Γ)≤
        C*(((n:ℕ):ℝ)+J*Λ) ∧
      ‖WithLp.toLp 2 (actualFullExpandedState p q (a+1) k ((a+1)+(k+1)) truth Ac Bc
        Tfilter cP Fz cz VK (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (n+(p+(q+1))))‖^2≤C*J*Λ ∧
      ‖WithLp.toLp 2 (actualFullKernelState p q ((a+1)+(k+1)) truth VK (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (n+(p+(q+1))))‖^2≤C*((n:ℕ):ℝ)^γ := by
  dsimp only
  let Tfilter:=GramCov.SourceWeak.sourceWhitenedTransferNumerator p (q+1) (a+1) D S W
  let b:=Polynomial.toFn (a+1) Bc
  let Fz:=GramCov.CanonicalNoise.conjugateState (-W) (GramCov.CanonicalNoise.companionMatrix b)
  let cz:=(-W)*ᵥGramCov.CanonicalNoise.inputImpulse b
  let Γ:=GramCov.LocalEnergy.sourceCoordinateMatrix p q (a+1) k Ac Bc S W
  let e : Fin ((a+1)+(k+1)) ≃ Fin (p+(q+1)):=finCongr (by omega)
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let P:=Matrix.reindex e.symm e.symm (rangeProjection (actualImpulseGram p q truth Γs (p+(q+1)))
    (actual_impulse_gram_positive p q truth Γs (p+(q+1))))
  let VK:=Γ*(1-P)
  have hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0 := by
    intro z hz
    simpa only [input_polynomial_ofFn,GramCov.GrowthState.trueInputCoefficients,
      Polynomial.eval_map,Polynomial.aeval_def] using hB z hz
  have hbase:=source_actual_burst_retained_state guo p q truth hp a k Ac Bc D hfactor hcop hAc hBc hAdegr hBdegr htight hsize
    S hRightInv W hW hB μ F s₀ hs₀ r w hr hw hS σ ν γ γ₁ hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdefined
  obtain ⟨cP,hcP,hclaw,hmeas,hbase⟩:=hbase
  refine ⟨cP,hcP,hclaw,hmeas,?_⟩
  have hsharp:=actual_burst_kernel_state_power_ae p q ((a+1)+(k+1)) truth hmin VK
    (actual_projected_kernel_columns p q ((a+1)+(k+1)) e truth Γ) μ F s₀ r w hw ν γ hν hγ hhigh
  filter_upwards [hbase,hsharp] with ω hb hsh
  obtain ⟨c,C,hc,hC,hCb⟩:=hb.2
  obtain ⟨CK,hCK,hKb⟩:=hsh
  refine ⟨hb.1,c,C+CK,hc,by positivity,?_⟩
  filter_upwards [hCb,eventually_ge_atTop (1:ℕ)] with n hnb hn hbad hlarge hgood
  have hh:=hnb hbad hlarge hgood
  let U:=closedInput p q (closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n) (r n ω)
  let κ:=Real.log (Real.exp 1+((n:ℕ):ℝ))
  let J:=U^2/κ^((p+(q+1))-1)
  let Λ:=κ^(2*((p+(q+1))-1))
  have hκ : 1≤κ:=by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (by have hh:=Nat.cast_nonneg (α:=ℝ) n;linarith : Real.exp 1≤Real.exp 1+((n:ℕ):ℝ))
  have hJ : 0≤J:=by dsimp only [J];positivity
  have hΛ : 0≤Λ:=by dsimp only [Λ];positivity
  refine ⟨hh.1,?_,?_,?_,?_,?_⟩
  · have hm:=mul_nonneg hCK.le (zero_le_one.trans hκ)
    nlinarith only [hh.2.1,hm]
  · have hm:=mul_nonneg hCK.le (mul_nonneg hJ hΛ)
    change _≤(C+CK)*J*Λ
    nlinarith only [hh.2.2.1,hm]
  · have hm:=mul_nonneg hCK.le (add_nonneg (Nat.cast_nonneg (α:=ℝ) n) (mul_nonneg hJ hΛ))
    change _≤(C+CK)*(((n:ℕ):ℝ)+J*Λ)
    nlinarith only [hh.2.2.2.1,hm]
  · rw [actual_full_expanded_state_burst]
    have hm:=mul_nonneg hCK.le (mul_nonneg hJ hΛ)
    change _≤(C+CK)*J*Λ
    nlinarith only [hh.2.2.2.2,hm]
  · have hx:=hKb n hn
    have hm:=mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg n) γ)
    change _≤(C+CK)*((n:ℕ):ℝ)^γ
    nlinarith only [hx,hm]

end Paper002.Moment.BurstWindow
