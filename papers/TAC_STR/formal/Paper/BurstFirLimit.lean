import Paper.BurstFirSource
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GenuineNoise GuoGlobal GuoEndpoint GrowthNoise EndpointFinal FirStoppedScore
open GramCov.RecordMeasure
universe u

theorem source_actual_fir_burst_limit (guo : GuoRegularizedLSBounds.{u})
    (q : ℕ) (truth : Vec (0+(q+1))) (m k : ℕ) (Ac Bc : ℝ[X])
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hAdegr : Ac=0 ∨ Ac.natDegree+k≤0) (hBdegr : Bc.natDegree+k<q+1)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=0) ∨ Bc.natDegree+k+1=q+1)
    (hsize : m+k+1=0+(q+1))
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin 0→ℝ)×(Fin (q+1)→ℝ)))
    (hRightInv : (GramCov.SourceWeak.numeratorCoefficientMap 0 (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W)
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
    let Γ:=GramCov.LocalEnergy.sourceCoordinateMatrix 0 q m k Ac Bc S W
    let hd : 0<m+(k+1):=by omega
    ∀ᵐ ω ∂μ,
      let ratio:=fun n : ℕ=>
        let N:=n+(0+(q+1))
        let M:=Γᵀ*(closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).1.2*Γ
        let hM:=actual_rectangular_information_hermitian 0 q (m+(k+1)) truth Γ (s₀ ω) (hS ω)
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
  have hsource:=source_actual_fir_burst_ratio guo q truth m k Ac Bc hcop hAc hBc hAdegr hBdegr htight hsize
    S hRightInv W hW hB μ F s₀ hs₀ r w hr hw hS σ ν γ γ₁ hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdefined
  filter_upwards [hsource] with ω hs
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hh:=hs (ε/2) (by positivity)
  apply eventually_inf_principal.mpr
  filter_upwards [hh] with n hn hnmem
  have hb:=hn hnmem.1 hnmem.2.1 hnmem.2.2
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hb.1]
  exact hb.2.trans_lt (by linarith)

end Paper002.Moment.BurstWindow
