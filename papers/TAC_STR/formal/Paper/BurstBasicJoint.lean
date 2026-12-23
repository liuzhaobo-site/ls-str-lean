import Paper.BurstActualCoordinates
import LegacyPaper002.BurstUpperSource
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GenuineNoise GuoGlobal GuoEndpoint GrowthNoise EndpointFinal FirStoppedScore
open GramCov.RecordMeasure
universe u

theorem reindexed_trace {d m : ℕ} (e : Fin m ≃ Fin d) (A : Mat m) :
    Matrix.trace (Matrix.reindex e e A)=Matrix.trace A := by
  exact (Fintype.sum_equiv e (fun i => A i i)
    (fun j => A (e.symm j) (e.symm j)) (fun i => by simp only [Equiv.symm_apply_apply])).symm

theorem rectangular_congruence_trace {d m : ℕ} (e : Fin m ≃ Fin d)
    (Γ : Matrix (Fin d) (Fin m) ℝ) (A : Mat d) :
    Matrix.trace ((Matrix.reindex (Equiv.refl (Fin d)) e Γ)ᵀ*A*(Matrix.reindex (Equiv.refl (Fin d)) e Γ))=
      Matrix.trace (Γᵀ*A*Γ) := by
  have he := matrix_reindex_congruence (Equiv.refl (Fin d)) e Γ A
  change Matrix.reindex e e (Γᵀ*A*Γ)=
    (Matrix.reindex (Equiv.refl (Fin d)) e Γ)ᵀ*A*(Matrix.reindex (Equiv.refl (Fin d)) e Γ) at he
  rw [←he,reindexed_trace]

theorem burst_energy_scale_identity (U κ : ℝ) (k : ℕ) (hκ : 0<κ) :
    U^2*κ^k=(U^2/κ^k)*κ^(2*k) := by
  rw [mul_comm 2 k,pow_mul]
  field_simp

theorem source_actual_burst_joint_bounds (guo : GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Vec (p+(q+1))) (m k : ℕ) (Ac Bc : ℝ[X])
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
    (∀ n : ℕ,MeasurableSet[F (n+(p+(q+1)))] {ω | (∑ j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2}) ∧
    let Γ := GramCov.LocalEnergy.sourceCoordinateMatrix p q m k Ac Bc S W
    let e : Fin (m+(k+1)) ≃ Fin (p+(q+1)) := finCongr (by omega)
    let Γs := Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let P := Matrix.reindex e.symm e.symm (rangeProjection (actualImpulseGram p q truth Γs (p+(q+1)))
      (actual_impulse_gram_positive p q truth Γs (p+(q+1))))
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
        C*(((n:ℕ):ℝ)+J*Λ) := by
  constructor
  · intro n
    exact (source_burst_noise_event μ F w hw σ hσ hvar n (p+(q+1)) (by omega)).1
  · dsimp only
    let Γ := GramCov.LocalEnergy.sourceCoordinateMatrix p q m k Ac Bc S W
    let e : Fin (m+(k+1)) ≃ Fin (p+(q+1)) := finCongr (by omega)
    let Γs := Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    have hlow := source_actual_coordinate_burst_information guo p q truth m k Ac Bc hcop hAc hBc hAdegr hBdegr htight hsize
      S hRightInv W hW hB μ F s₀ hs₀ r w hr hw hS σ ν γ γ₁ hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdefined
    have hrows := original_burst_rows guo p q truth hB μ F s₀ hs₀ r w hr hw hS σ ν γ γ₁
      hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdefined
    have het := original_burst_energy_trace guo p q truth Γs hB μ F s₀ hs₀ r w hr hw hS σ ν γ γ₁
      hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdefined
    filter_upwards [hlow,hrows,het] with ω hl hrw he
    obtain ⟨c,hc,hcl⟩ := hl
    obtain ⟨CR,hCR,hCRb⟩ := hrw.2
    obtain ⟨CE,hCE,hCEb⟩ := he
    refine ⟨hrw.1,c,CE+CR,hc,by positivity,?_⟩
    filter_upwards [hcl,hCRb,hCEb] with n hn hnr hne hb hu hg
    let U := closedInput p q (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω)
    let κ := Real.log (Real.exp 1+((n:ℕ):ℝ))
    let J := U^2/κ^((p+(q+1))-1)
    let Λ := κ^(2*((p+(q+1))-1))
    have hκ : 1≤κ := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
        (by have hh := Nat.cast_nonneg (α:=ℝ) n;linarith : Real.exp 1≤Real.exp 1+((n:ℕ):ℝ))
    have hscale : U^2*κ^((p+(q+1))-1)=J*Λ :=
      burst_energy_scale_identity U κ ((p+(q+1))-1) (lt_of_lt_of_le zero_lt_one hκ)
    have hnon : 0≤U^2*κ^((p+(q+1))-1) := mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans hκ) _)
    have hetn := hne hb hu hg
    have hph := (hnr hb hu hg).2
    refine ⟨hn hb hu hg,?_,?_,?_⟩
    · have hm := mul_nonneg hCR.le (zero_le_one.trans hκ)
      nlinarith only [hetn.1,hm]
    · change _≤(CE+CR)*J*Λ
      rw [mul_assoc,←hscale]
      have hm := mul_nonneg hCE.le hnon
      nlinarith only [hph,hm]
    · have htrace : Matrix.trace (Γsᵀ*(closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.2*Γs)=
          Matrix.trace (Γᵀ*(closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.2*Γ) :=
        rectangular_congruence_trace e Γ _
      rw [htrace] at hetn
      change _≤(CE+CR)*(((n:ℕ):ℝ)+J*Λ)
      rw [←hscale]
      have hm := mul_nonneg hCR.le (add_nonneg (Nat.cast_nonneg (α:=ℝ) n) hnon)
      nlinarith only [hetn.2,hm]

end Paper002.Moment.BurstWindow
