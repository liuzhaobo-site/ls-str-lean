import Paper.BurstFirIdentity
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GenuineNoise GuoGlobal GuoEndpoint GrowthNoise EndpointFinal FirStoppedScore
open GramCov.RecordMeasure
universe u

theorem source_original_fir_burst_limit (guo : GuoRegularizedLSBounds.{u})
    (q : ℕ) (truth : Vec (0+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients 0 q truth)).map Complex.ofRealHom).eval z≠0)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState 0 q) (hs₀ : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ) (hr : ∀ n,Measurable[F 0] (r n)) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hS : ∀ ω,(s₀ ω).1.2.PosDef) (σ ν γ γ₁ : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hγ : 2/ν<γ) (hγγ₁ : γ<γ₁) (hγ₁ : γ₁<1)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ] fun _ => 0)
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐ ω ∂μ,∃ Y : ℝ,∀ n,|r n ω|≤Y)
    (hdefined : ∀ᵐ ω ∂μ,∀ n,closedGain 0 q
      (closedRun 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)≠0) :
    let Γ:=(1:Mat (0+(q+1)))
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
      (∑ j∈Finset.range (0+(q+1)),w (n+j) ω^2)≤4*((0+(q+1):ℕ):ℝ)*σ^2}) (𝓝 (0:ℝ)) := by
  dsimp only
  have hR : (GramCov.SourceWeak.numeratorCoefficientMap 0 (q+1) 0 (0:ℝ[X]) 1).comp
      (0 : (Fin 0→ℝ) →ₗ[ℝ] ((Fin 0→ℝ)×(Fin (q+1)→ℝ)))=LinearMap.id := by
    ext x i
    exact Fin.elim0 i
  have hs:=source_actual_fir_burst_limit guo q truth 0 q 0 1 isCoprime_one_right (by simp) one_ne_zero
    (Or.inl rfl) (by simp) (Or.inr (by simp)) (by omega) 0 hR 1 isUnit_one hB
    μ F s₀ hs₀ r w hr hw hS σ ν γ γ₁ hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdefined
  simpa only [source_fir_coordinate_identity] using hs

theorem source_original_fir_burst_bounds (guo : GuoRegularizedLSBounds.{u})
    (q : ℕ) (truth : Vec (0+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients 0 q truth)).map Complex.ofRealHom).eval z≠0)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState 0 q) (hs₀ : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ) (hr : ∀ n,Measurable[F 0] (r n)) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hS : ∀ ω,(s₀ ω).1.2.PosDef) (σ ν γ γ₁ : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hγ : 2/ν<γ) (hγγ₁ : γ<γ₁) (hγ₁ : γ₁<1)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ] fun _ => 0)
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐ ω ∂μ,∃ Y : ℝ,∀ n,|r n ω|≤Y)
    (hdefined : ∀ᵐ ω ∂μ,∀ n,closedGain 0 q
      (closedRun 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)≠0) :
    (∀ n : ℕ,MeasurableSet[F (n+(0+(q+1)))] {ω | (∑ j∈Finset.range (0+(q+1)),w (n+j) ω^2)≤4*((0+(q+1):ℕ):ℝ)*σ^2}) ∧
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
        C*(((n:ℕ):ℝ)+J*Λ) := by
  have hR : (GramCov.SourceWeak.numeratorCoefficientMap 0 (q+1) 0 (0:ℝ[X]) 1).comp
      (0 : (Fin 0→ℝ) →ₗ[ℝ] ((Fin 0→ℝ)×(Fin (q+1)→ℝ)))=LinearMap.id := by
    ext x i
    exact Fin.elim0 i
  have hs:=source_actual_burst_joint_bounds guo 0 q truth 0 q 0 1 isCoprime_one_right (by simp) one_ne_zero
    (Or.inl rfl) (by simp) (Or.inr (by simp)) (by omega) 0 hR 1 isUnit_one hB
    μ F s₀ hs₀ r w hr hw hS σ ν γ γ₁ hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdefined
  rw [source_fir_coordinate_identity] at hs
  refine ⟨hs.1,?_⟩
  let e : Fin (0+(q+1)) ≃ Fin (0+(q+1)):=finCongr (by omega)
  let Γs:=Matrix.reindex (Equiv.refl (Fin (0+(q+1)))) e (1:Mat (0+(q+1)))
  let P:=Matrix.reindex e.symm e.symm (rangeProjection (actualImpulseGram 0 q truth Γs (0+(q+1)))
    (actual_impulse_gram_positive 0 q truth Γs (0+(q+1))))
  have hP:P=1:=actual_fir_pulled_projection_identity q (0+(q+1)) e truth 1
    (by intro x y hh;simpa only [Matrix.one_mulVec] using hh)
  filter_upwards [hs.2] with ω hb
  obtain ⟨c,C,hc,hC,hCb⟩:=hb.2
  refine ⟨hb.1,c,C,hc,hC,?_⟩
  filter_upwards [hCb,eventually_ge_atTop (1:ℕ)] with n hn hn1 hbad hlarge hgood
  have hh:=hn hbad hlarge hgood
  refine ⟨?_,hh.2⟩
  intro v
  have hv:=hh.1 v
  let J:=(closedInput 0 q (closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n) (r n ω))^2/
    (Real.log (Real.exp 1+((n:ℕ):ℝ)))^((0+(q+1))-1)
  change c*(min ((n:ℕ):ℝ) J*‖WithLp.toLp 2 v‖^2+J*(v ⬝ᵥ(P*ᵥv)))≤_ at hv
  have hκ : 1≤Real.log (Real.exp 1+((n:ℕ):ℝ)):=by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (by have hh:=Nat.cast_nonneg (α:=ℝ) n;linarith : Real.exp 1≤Real.exp 1+((n:ℕ):ℝ))
  have hJ:0≤J:=by dsimp only [J];positivity
  have hdot:v ⬝ᵥv=‖WithLp.toLp 2 v‖^2:=by
    simpa only [coordinateSquare,dotProduct,pow_two] using coordinate_square_euclidean v
  rw [hP,Matrix.one_mulVec,hdot] at hv
  have hm:=mul_nonneg hc.le (mul_nonneg (le_min (Nat.cast_nonneg (α:=ℝ) n) hJ) (sq_nonneg ‖WithLp.toLp 2 v‖))
  change c*J*‖WithLp.toLp 2 v‖^2≤_
  nlinarith only [hv,hm]

end Paper002.Moment.BurstWindow
