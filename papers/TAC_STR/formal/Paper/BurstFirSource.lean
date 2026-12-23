import Paper.BurstFirSpectrum
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GenuineNoise GuoGlobal GuoEndpoint GrowthNoise EndpointFinal FirStoppedScore
open GramCov.RecordMeasure
universe u

theorem source_actual_fir_burst_ratio (guo : GuoRegularizedLSBounds.{u})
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
    ∀ᵐ ω ∂μ,∀ ε : ℝ,0<ε → ∀ᶠ n in atTop,
      |truth (Fin.natAdd 0 0)|/2≤|closedGain 0 q
        (closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n)-truth (Fin.natAdd 0 0)| →
      ((n:ℕ):ℝ)^γ₁≤(closedInput 0 q
        (closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n) (r n ω))^2 →
      (∑ j∈Finset.range (0+(q+1)),w (n+j) ω^2)≤4*((0+(q+1):ℕ):ℝ)*σ^2 →
      let N:=n+(0+(q+1))
      let M:=Γᵀ*(closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).1.2*Γ
      let hM:=actual_rectangular_information_hermitian 0 q (m+(k+1)) truth Γ (s₀ ω) (hS ω)
        (fun j=>r j ω) (fun j=>w j ω) N
      let ratio:=(energy (closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).1.2
        ((closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).1.1-truth)+
        Real.log (Real.exp 1+GuoBursts.physicalHistorySquare 0 q
          (closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N)))/
        smallestEigenvalue hd M hM
      0≤ratio ∧ ratio≤ε := by
  dsimp only
  let Γ:=GramCov.LocalEnergy.sourceCoordinateMatrix 0 q m k Ac Bc S W
  let e : Fin (m+(k+1)) ≃ Fin (0+(q+1)):=finCongr (by omega)
  let Γs:=Matrix.reindex (Equiv.refl (Fin (0+(q+1)))) e Γ
  let P:=Matrix.reindex e.symm e.symm (rangeProjection (actualImpulseGram 0 q truth Γs (0+(q+1)))
    (actual_impulse_gram_positive 0 q truth Γs (0+(q+1))))
  have hbij:=GramCov.FrozenTracking.actual_parameter_map_bijective 0 q m k Ac Bc
    hcop hAc hBc hAdegr hBdegr htight hsize S hRightInv W hW
  have hΓ:=(GramCov.LocalEnergy.source_coordinate_bijective 0 q m k Ac Bc S W hbij).1
  have hP : P=1:=actual_fir_pulled_projection_identity q (m+(k+1)) e truth Γ hΓ
  have hγ0 : 0<γ₁:=lt_trans (lt_trans (div_pos (by norm_num) (by linarith : 0<ν)) hγ) hγγ₁
  have hbase:=source_actual_burst_joint_bounds guo 0 q truth m k Ac Bc hcop hAc hBc hAdegr hBdegr htight hsize
    S hRightInv W hW hB μ F s₀ hs₀ r w hr hw hS σ ν γ γ₁ hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdefined
  filter_upwards [hbase.2] with ω hb
  obtain ⟨c,C,hc,hC,hCb⟩:=hb.2
  intro ε hε
  have hr:=uniform_burst_fir_ratio ((0+(q+1))-1) γ₁ C hγ0 hγ₁ hC.le (ε*c) (mul_pos hε hc)
  filter_upwards [hCb,hr,eventually_ge_atTop (1:ℕ)] with n hn hratio hn1 hbad hlarge hgood
  have hh:=hn hbad hlarge hgood
  let U:=closedInput 0 q (closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n) (r n ω)
  let κ:=Real.log (Real.exp 1+((n:ℕ):ℝ))
  let J:=U^2/κ^((0+(q+1))-1)
  let Λ:=κ^(2*((0+(q+1))-1))
  let N:=n+(0+(q+1))
  let M:=Γᵀ*(closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).1.2*Γ
  let hM:=actual_rectangular_information_hermitian 0 q (m+(k+1)) truth Γ (s₀ ω) (hS ω)
    (fun j=>r j ω) (fun j=>w j ω) N
  let ell:=smallestEigenvalue (show 0<m+(k+1) by omega) M hM
  have hκ : 1≤κ:=by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (by have hh:=Nat.cast_nonneg (α:=ℝ) n;linarith : Real.exp 1≤Real.exp 1+((n:ℕ):ℝ))
  have hJ : 0<J:=div_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos
    (by exact_mod_cast (show 0<n by omega)) γ₁) hlarge) (pow_pos (lt_of_lt_of_le zero_lt_one hκ) _)
  have hL : c*J≤ell:=by
    apply smallest_eigenvalue_quadratic_lower
    intro v
    have hv:=hh.1 v
    change c*(min ((n:ℕ):ℝ) J*‖WithLp.toLp 2 v‖^2+J*(v ⬝ᵥ(P*ᵥv)))≤v ⬝ᵥ(M*ᵥv) at hv
    have hdot : v ⬝ᵥv=‖WithLp.toLp 2 v‖^2:=by
      simpa only [coordinateSquare,dotProduct,pow_two] using coordinate_square_euclidean v
    rw [hP,Matrix.one_mulVec,hdot] at hv
    have hm:=mul_nonneg hc.le (mul_nonneg (le_min (Nat.cast_nonneg (α:=ℝ) n) hJ.le) (sq_nonneg ‖WithLp.toLp 2 v‖))
    nlinarith only [hv,hm]
  have hell : 0<ell:=(mul_pos hc hJ).trans_le hL
  have hph:=hh.2.2.1
  have hlog : Real.log (Real.exp 1+GuoBursts.physicalHistorySquare 0 q
      (closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N))≤Real.log (Real.exp 1+C*J*Λ):=by
    apply Real.log_le_log
    · exact add_pos_of_pos_of_nonneg (Real.exp_pos 1) (GuoBursts.physical_history_square_nonneg 0 q _)
    · exact add_le_add_left hph _
  have hnum:=hratio (U^2) hlarge
  have hscale : energy (closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).1.2
      ((closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).1.1-truth)+
      Real.log (Real.exp 1+GuoBursts.physicalHistorySquare 0 q
        (closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N))≤(ε*c)*J:=by
    change C*κ+Real.log (Real.exp 1+C*J*Λ)≤(ε*c)*J at hnum
    have hv:=hh.2.1
    nlinarith only [hnum,hv,hlog]
  change 0≤_/ell ∧ _/ell≤ε
  constructor
  · apply div_nonneg _ hell.le
    apply add_nonneg
    · have hp:=(information_positive_all (s₀ ω).1.2
        (closedTrajectory 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω)) (hS ω) N).posSemidef
      rw [closed_information]
      simpa only [energy,star_trivial] using hp.2
        ((closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).1.1-truth)
    · apply Real.log_nonneg
      have he : 1≤Real.exp 1:=Real.one_le_exp (by norm_num)
      have hp:=GuoBursts.physical_history_square_nonneg 0 q
        (closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N)
      linarith
  · apply (div_le_iff₀ hell).2
    have hm:=mul_le_mul_of_nonneg_left hL hε.le
    nlinarith only [hscale,hm]

end Paper002.Moment.BurstWindow
