import Paper.BurstActualState
import Paper.BurstKernelFullState
import Paper.BurstFirOriginal
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GenuineNoise GuoGlobal GuoEndpoint GrowthNoise EndpointFinal FirStoppedScore
open GramCov.RecordMeasure
universe u

noncomputable def sourceNoiseTransition : (m : ℕ) → ℝ[X] → GramCov.RLS.Mat m → GramCov.RLS.Mat m
  | 0,_,_=>0
  | a+1,Bc,W=>GramCov.CanonicalNoise.conjugateState (-W)
      (GramCov.CanonicalNoise.companionMatrix (Polynomial.toFn (a+1) Bc))

noncomputable def sourceNoiseInput : (m : ℕ) → ℝ[X] → GramCov.RLS.Mat m → GramCov.RLS.Vec m
  | 0,_,_=>0
  | a+1,Bc,W=>(-W)*ᵥGramCov.CanonicalNoise.inputImpulse (Polynomial.toFn (a+1) Bc)

-- Entire original Lemma4.2, equations4.6-4.7 and its FIR endpoint ratio. ARX uses exactly the retained original T/canonical-noise/kernel states; FIR uses the literal identity coordinates.

noncomputable def FirBurstConclusion (guo : GuoRegularizedLSBounds.{u}) (q : ℕ)
    (truth : Vec (0+(q+1))) {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState 0 q) (r w : ℕ → Ω → ℝ)
    (hS : ∀ ω,(s₀ ω).1.2.PosDef) (σ ν γ γ₁ : ℝ) : Prop :=
((∀ n : ℕ,MeasurableSet[F (n+(0+(q+1)))] {ω | (∑ j∈Finset.range (0+(q+1)),w (n+j) ω^2)≤4*((0+(q+1):ℕ):ℝ)*σ^2}) ∧
    let Γ:Mat (0+(q+1)):=1
    ∀ᵐ ω ∂μ,(∀ n : ℕ,(3:ℝ)/4≤μ[({x | (∑ j∈Finset.range (0+(q+1)),w (n+j) x^2)≤
      4*((0+(q+1):ℕ):ℝ)*σ^2}.indicator (fun _ => (1:ℝ)))|F n] ω) ∧
      ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ᶠ n in atTop,
      |truth (Fin.natAdd 0 0)|/2≤|closedGain 0 q
        (closedRun 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)-truth (Fin.natAdd 0 0)| →
      ((n:ℕ):ℝ)^γ₁≤(closedInput 0 q
        (closedRun 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2 →
      (∑ j∈Finset.range (0+(q+1)),w (n+j) ω^2)≤4*((0+(q+1):ℕ):ℝ)*σ^2 →
      let J := (closedInput 0 q (closedRun 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2/
        (Real.log (Real.exp 1+((n:ℕ):ℝ)))^((0+(q+1))-1)
      let Λ := (Real.log (Real.exp 1+((n:ℕ):ℝ)))^(2*((0+(q+1))-1))
      (∀ v : Vec (0+(q+1)),c*J*‖WithLp.toLp 2 v‖^2≤
        v ⬝ᵥ((Γᵀ*(closedRun 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(0+(q+1)))).1.2*Γ)*ᵥv)) ∧
      energy (closedRun 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(0+(q+1)))).1.2
        ((closedRun 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(0+(q+1)))).1.1-truth)≤
          C*Real.log (Real.exp 1+((n:ℕ):ℝ)) ∧
      GuoBursts.physicalHistorySquare 0 q (closedRun 0 q truth (s₀ ω)
        (fun j => r j ω) (fun j => w j ω) (n+(0+(q+1))))≤C*J*Λ ∧
      Matrix.trace (Γᵀ*(closedRun 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(0+(q+1)))).1.2*Γ)≤
        C*(((n:ℕ):ℝ)+J*Λ)) ∧
      (let Γ:=(1:Mat (0+(q+1)))
    let hd : 0<0+(q+1):=by omega
    ∀ᵐ ω ∂μ,
      let ratio:=fun n : ℕ=>
        let N:=n+(0+(q+1))
        let M:=Γᵀ*(closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).1.2*Γ
        let hM:=actual_rectangular_information_hermitian 0 q (0+(q+1)) truth Γ (s₀ ω) (hS ω)
          (fun j=>r j ω) (fun j=>w j ω) N
        (energy (closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).1.2
          ((closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).1.1-truth)+
          Real.log (Real.exp 1+GuoBursts.physicalHistorySquare 0 q
            (closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N)))/
          smallestEigenvalue hd M hM
      Tendsto ratio (atTop ⊓ 𝓟 {n : ℕ | |truth (Fin.natAdd 0 0)|/2≤|closedGain 0 q
        (closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n)-truth (Fin.natAdd 0 0)| ∧
      ((n:ℕ):ℝ)^γ₁≤(closedInput 0 q
        (closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n) (r n ω))^2 ∧
      (∑ j∈Finset.range (0+(q+1)),w (n+j) ω^2)≤4*((0+(q+1):ℕ):ℝ)*σ^2}) (𝓝 (0:ℝ)))

theorem source_burstinfo_complete (guo : GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Vec (p+(q+1))) (m k : ℕ) (Ac Bc D : ℝ[X])
    (hfactorA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hfactorB : impulseInputPolynomial p q truth=D*Bc)
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hAdegr : Ac=0 ∨ Ac.natDegree+k≤p) (hBdegr : Bc.natDegree+k<q+1)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q+1)
    (hsize : m+k+1=p+(q+1))
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hRightInv : (GramCov.SourceWeak.numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W)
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
    (1≤p →
    let Tfilter:=GramCov.SourceWeak.sourceWhitenedTransferNumerator p (q+1) m D S W
    let b:=Polynomial.toFn m Bc
    let Fz:=sourceNoiseTransition m Bc W
    let cz:=sourceNoiseInput m Bc W
    ∃ cP : Fin m → ℕ → ℝ,(∀ i,Summable (fun j : ℕ=>|cP i j|)) ∧
      (∀ i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=(Tfilter i:PowerSeries ℝ)) ∧
    (∀ n : ℕ,MeasurableSet[F (n+(p+(q+1)))] {ω | (∑ j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2}) ∧
    let Γ := GramCov.LocalEnergy.sourceCoordinateMatrix p q m k Ac Bc S W
    let e : Fin (m+(k+1)) ≃ Fin (p+(q+1)) := finCongr (by omega)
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
      (∀ v : Vec (m+(k+1)),c*(min ((n:ℕ):ℝ) J*‖WithLp.toLp 2 v‖^2+J*(v ⬝ᵥ(P*ᵥv)))≤
        v ⬝ᵥ((Γᵀ*(closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.2*Γ)*ᵥv)) ∧
      energy (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.2
        ((closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.1-truth)≤
          C*Real.log (Real.exp 1+((n:ℕ):ℝ)) ∧
      GuoBursts.physicalHistorySquare p q (closedRun p q truth (s₀ ω)
        (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1))))≤C*J*Λ ∧
      Matrix.trace (Γᵀ*(closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.2*Γ)≤
        C*(((n:ℕ):ℝ)+J*Λ) ∧
      ‖WithLp.toLp 2 (actualFullExpandedState p q m k (m+(k+1)) truth Ac Bc
        Tfilter cP Fz cz VK (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (n+(p+(q+1))))‖^2≤C*J*Λ) ∧
    (∀ (truthF : Vec (0+(q+1))) (sF : Ω → ClosedState 0 q),Measurable[F 0] sF →
      ∀ hSF : (∀ ω,(sF ω).1.2.PosDef),
      (∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
        (GramCov.GrowthState.trueInputCoefficients 0 q truthF)).map Complex.ofRealHom).eval z≠0) →
      (∀ᵐ ω ∂μ,∀ n,closedGain 0 q (closedRun 0 q truthF (sF ω) (fun j=>r j ω) (fun j=>w j ω) n)≠0) →
      FirBurstConclusion guo q truthF μ F sF r w hSF σ ν γ γ₁) := by
  constructor
  · intro hp
    have hm : 0<m := by omega
    obtain ⟨a,ha⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hm)
    subst m
    simpa only [actual_full_expanded_state_burst] using source_actual_burst_retained_state guo p q truth hp a k Ac Bc D hfactorB hcop hAc hBc hAdegr hBdegr htight hsize
      S hRightInv W hW hB μ F s₀ hs₀ r w hr hw hS σ ν γ γ₁ hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdefined
  · intro truthF sF hsF hSF hBF hdF
    exact ⟨source_original_fir_burst_bounds guo q truthF hBF μ F sF hsF r w hr hw hSF σ ν γ γ₁
        hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdF,
      source_original_fir_burst_limit guo q truthF hBF μ F sF hsF r w hr hw hSF σ ν γ γ₁
        hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdF⟩

end Paper002.Moment.BurstWindow
