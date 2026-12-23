import Paper.BurstKernelApplication
import Paper.BurstLowerCombine
import LegacyPaper002.BurstUpperSource
import LegacyPaper002.TraceJensen
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GenuineNoise GuoGlobal GuoEndpoint GrowthNoise EndpointFinal FirStoppedScore
universe u

theorem transformed_information_psd {d : ℕ} (Γ A : Mat d) (hA : A.PosDef) (φ : ℕ → Vec d) (n : ℕ) :
    (Γᵀ*information A φ n*Γ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (information_positive_all A φ hA n).posSemidef.conjTranspose_mul_mul_same Γ

theorem transformed_information_window {d : ℕ} (Γ A : Mat d) (φ : ℕ → Vec d) (n k : ℕ) :
    Γᵀ*information A φ (n+k)*Γ=Γᵀ*information A φ n*Γ+
      ∑ j∈Finset.range k,vecMulVec (Γᵀ*ᵥφ (n+j)) (Γᵀ*ᵥφ (n+j)) := by
  rw [transformed_information,transformed_information]
  simp only [information,Finset.sum_range_add]
  abel

theorem transformed_information_upper_of_energy_rate {d : ℕ} (Γ A : Mat d) (hA : A.PosDef)
    (φ : ℕ → Vec d) (l : Filter ℕ)
    (hR : regressorEnergy φ=O[l] (fun n : ℕ => ((n:ℕ):ℝ))) :
    ∃ b : ℝ,0<b ∧ ∀ᶠ n in l,∀ v : Vec d,
      v ⬝ᵥ((Γᵀ*information A φ n*Γ)*ᵥv)≤b*((n:ℕ):ℝ)*‖WithLp.toLp 2 v‖^2 := by
  obtain ⟨C,hC,htrace⟩ := transformed_trace_energy_bound Γ A φ
  obtain ⟨R,hR0,hRb⟩ := hR.exists_nonneg
  refine ⟨C*(R+1),by positivity,?_⟩
  filter_upwards [hRb.bound] with n hn v
  have hRn : regressorEnergy φ n≤R*((n:ℕ):ℝ) :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] using hn)
  have ht := (htrace n).trans (mul_le_mul_of_nonneg_left hRn hC.le)
  have hq := Moment.psd_quadratic_trace_bound (Γᵀ*information A φ n*Γ)
    (transformed_information_psd Γ A hA φ n) v
  rw [coordinate_square_euclidean] at hq
  have hb := mul_le_mul_of_nonneg_right ht (sq_nonneg ‖WithLp.toLp 2 v‖)
  have hpos := mul_nonneg hC.le (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg ‖WithLp.toLp 2 v‖))
  nlinarith only [hq,hb,hpos]

theorem source_burst_full_information (guo : GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Vec (p+(q+1))) (Γ : Mat (p+(q+1)))
    (hΓ : Function.Injective (fun x : Vec (p+(q+1)) => Γ*ᵥx))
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
    let P := rangeProjection (actualImpulseGram p q truth Γ (p+(q+1)))
      (actual_impulse_gram_positive p q truth Γ (p+(q+1)))
    ∀ᵐ ω ∂μ,∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ᶠ n in atTop,
      |truth (Fin.natAdd p 0)|/2≤|closedGain p q
        (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)-truth (Fin.natAdd p 0)| →
      ((n:ℕ):ℝ)^γ₁≤(closedInput p q
        (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2 →
      (∑ j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2 →
      let J := (closedInput p q (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2/
        (Real.log (Real.exp 1+((n:ℕ):ℝ)))^((p+(q+1))-1)
      ∀ v : Vec (p+(q+1)),
      c*(min ((n:ℕ):ℝ) J*‖WithLp.toLp 2 v‖^2+J*(v ⬝ᵥ(P*ᵥv)))≤
        v ⬝ᵥ((Γᵀ*(closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) (n+(p+(q+1)))).1.2*Γ)*ᵥv)+
        C*((n:ℕ):ℝ)^γ*‖WithLp.toLp 2 v‖^2 := by
  classical
  dsimp only
  let G := actualImpulseGram p q truth Γ (p+(q+1))
  let hGpos := actual_impulse_gram_positive p q truth Γ (p+(q+1))
  let P := rangeProjection G hGpos
  have hPs : Pᵀ=P := range_projection_symmetric G hGpos
  have hPi : P*P=P := range_projection_idempotent G hGpos
  have hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0 := by
    intro z hz
    have hh := hB z hz
    simpa only [Polynomial.eval_map,Polynomial.aeval_def,GramCov.GrowthState.trueInputCoefficients,input_polynomial_ofFn] using hh
  have hb : truth (Fin.natAdd p 0)≠0 := by
    have hz := hB 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero,GramCov.GrowthState.trueInputCoefficients] using hz
  have hη : 0 < |truth (Fin.natAdd p 0)|/2 := div_pos (abs_pos.mpr hb) (by norm_num)
  have he := original_exception guo p q truth hB μ F s₀ hs₀ r w hr hw hS σ ν γ
    (|truth (Fin.natAdd p 0)|/2) hσ hν hγ (hγγ₁.trans hγ₁) hη hmean hvar hhigh href hdefined
  have hkernel := source_kernel_actual_information p q truth hmin Γ hΓ s₀ r hS F w σ ν hσ hν hw hvar hmean hhigh
  have hburst := original_burst_transformed_gram guo p q truth Γ hB μ F s₀ hs₀ r w hr hw hS σ ν γ γ₁
    hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdefined
  obtain ⟨α,hα,hαbound⟩ := actual_impulse_projection_bound p q truth Γ (p+(q+1))
  filter_upwards [he,hkernel,hburst] with ω heω hkω hbω
  let run := fun n => closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let φ := closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω)
  let M := fun n => Γᵀ*(run n).1.2*Γ
  let bad := {n | |truth (Fin.natAdd p 0)|/2≤|closedGain p q (run n)-truth (Fin.natAdd p 0)|}
  let l := atTop ⊓ 𝓟 bad
  obtain ⟨b,hb,hupper⟩ := transformed_information_upper_of_energy_rate Γ (s₀ ω).1.2 (hS ω) φ l heω.1
  have hupper' := eventually_inf_principal.mp hupper
  obtain ⟨a,ha,hke⟩ := hkω
  obtain ⟨K,hK,hbe⟩ := hbω
  obtain ⟨c,C,hc,hC,hcombine⟩ := kernel_burst_information_lower a b K α ha hb.le hK.le hα
  refine ⟨c,C*K,hc,mul_pos hC hK,?_⟩
  filter_upwards [hke,hbe,hupper',eventually_ge_atTop (1:ℕ)] with n hkn hbn hun hn hbad hlarge hgood
  intro v
  let X : Mat (p+(q+1)) := ∑ j∈Finset.range (p+(q+1)),vecMulVec (Γᵀ*ᵥφ (n+j)) (Γᵀ*ᵥφ (n+j))
  let J := (closedInput p q (run n) (r n ω))^2/(Real.log (Real.exp 1+((n:ℕ):ℝ)))^((p+(q+1))-1)
  have hMX : M (n+(p+(q+1)))=M n+X := by
    dsimp only [M,run,X,φ]
    rw [closed_information,closed_information]
    exact transformed_information_window Γ (s₀ ω).1.2 _ n (p+(q+1))
  have hM : (M n).PosSemidef := by
    dsimp only [M,run]
    rw [closed_information]
    exact transformed_information_psd Γ (s₀ ω).1.2 (hS ω) φ n
  have hX : X.PosSemidef := GramCov.reference_sum_positive (fun j => Γᵀ*ᵥφ (n+j)) (p+(q+1))
  have hXq (x : Vec (p+(q+1))) : x ⬝ᵥ(X*ᵥx)=
      ∑ j∈Finset.range (p+(q+1)),((Γᵀ*ᵥφ (n+j)) ⬝ᵥx)^2 := by
    simp only [X,Matrix.sum_mulVec,dotProduct_sum,outer_action,dotProduct_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [dotProduct_comm x]
    ring
  have hκ : 1≤Real.log (Real.exp 1+((n:ℕ):ℝ)) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (by have hh := Nat.cast_nonneg (α:=ℝ) n;linarith : Real.exp 1≤Real.exp 1+((n:ℕ):ℝ))
  have hnR : 0<((n:ℕ):ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0<1) hn)
  have hJ : 0≤J := div_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans hκ) _)
  have hE : 0≤K*((n:ℕ):ℝ)^γ := mul_nonneg hK.le (Real.rpow_nonneg (Nat.cast_nonneg n) γ)
  have hkernel' (x : Vec (p+(q+1))) :
      a*((n:ℕ):ℝ)*‖WithLp.toLp 2 (x-P*ᵥx)‖^2≤(x-P*ᵥx) ⬝ᵥ(M n*ᵥ(x-P*ᵥx)) := by
    apply hkn
    change P*ᵥ(x-P*ᵥx)=0
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,hPi,sub_self]
  have hupper'' : ∀ x : Vec (p+(q+1)),x ⬝ᵥ(M n*ᵥx)≤b*((n:ℕ):ℝ)*‖WithLp.toLp 2 x‖^2 := by
    intro x
    dsimp only [M,run]
    rw [closed_information]
    exact hun hbad x
  have hG' : ∀ x : Vec (p+(q+1)),α*(x ⬝ᵥ(P*ᵥx))≤x ⬝ᵥ(G*ᵥx) := by
    intro x
    simpa only [G,P,actual_impulse_gram_quadratic] using hαbound x
  have hburst' (x : Vec (p+(q+1))) : J*(x ⬝ᵥ(G*ᵥx))≤K*(x ⬝ᵥ(X*ᵥx))+(K*((n:ℕ):ℝ)^γ)*‖WithLp.toLp 2 x‖^2 := by
    simpa only [G,J,hXq,actual_impulse_gram_quadratic,coordinate_square_euclidean,mul_assoc] using hbn hbad hlarge hgood x
  have hout := hcombine (p+(q+1)) P (M n) X G hPs hPi hM hX ((n:ℕ):ℝ) J (K*((n:ℕ):ℝ)^γ)
    hnR hJ hE hkernel' hupper'' hG' hburst' v
  rw [←hMX] at hout
  simpa only [M,run,J,mul_assoc] using hout

end Paper002.Moment.BurstWindow
