import LegacyPaper002.EndpointApplication
import LegacyPaper002.EndpointRates
import Paper.EnergyControl
import LegacyPaper002.ClassicalLS

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ENNReal ProbabilityTheory Topology MatrixOrder BigOperators
namespace Paper002.Moment.EndpointClosure
open FirStoppedScore GuoGlobal GuoBursts GrowthProduct GrowthRLS GrowthApplication GrowthNoise
open GuoEndpoint EndpointProduct EndpointState EndpointApplication EndpointRates

theorem actual_bad_endpoint_linear_energy (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s₀ : ClosedState p q) (hA₀ : s₀.1.2.PosDef) (r w : ℕ → ℝ)
    (η Cf γ₀ Y v : ℝ) (hη : 0<η) (hCf : 0<Cf) (hγ₀ : 0≤γ₀) (hγ₁ : γ₀<1)
    (hr : ∀ n,|r n|≤Y)
    (hnoise : Tendsto (fun N => (∑ j ∈ Finset.range N,w j^2)/(N:ℝ)) atTop (𝓝 v))
    (htotal : (fun n => energy (closedRun p q truth s₀ r w n).1.2
      ((closedRun p q truth s₀ r w n).1.1-truth)+coordinateSquare (closedRun p q truth s₀ r w n).1.1)
      =O[atTop] (fun n => Real.log (Real.exp 1+regressorEnergy (closedTrajectory p q truth s₀ r w) n)))
    (hweighted : (fun N => ∑ j ∈ Finset.range N,(closedResidual p q truth s₀ r w j)^2/
      (1+leverage (closedRun p q truth s₀ r w j).1.2 (closedTrajectory p q truth s₀ r w j)))
      =O[atTop] (fun n => Real.log (Real.exp 1+regressorEnergy (closedTrajectory p q truth s₀ r w) n)))
    (hforcing : ∀ n,r n^2+w n^2≤Cf*(1+(n:ℝ))^γ₀) :
    ∃ C : ℝ,0<C ∧ ∀ N : ℕ,
      η≤|closedGain p q (closedRun p q truth s₀ r w N)-truth (Fin.natAdd p 0)| →
      regressorEnergy (closedTrajectory p q truth s₀ r w) N≤C*(1+(N:ℝ)) := by
  let φ := closedTrajectory p q truth s₀ r w
  let residual := closedResidual p q truth s₀ r w
  obtain ⟨K,hK,hbalance⟩ := GramCov.GrowthState.closed_regressor_energy_control p q truth hB s₀ r w Y hr
  obtain ⟨J,hJ,hnoisebound⟩ := noise_sum_linear_bound w v hnoise
  have hb (N : ℕ) : regressorEnergy φ N≤(K*(1+J))*(1+(N:ℝ)+(∑ j ∈ Finset.range N,residual j^2)) := by
    have hh := hbalance N
    have hn := hnoisebound N
    have hR : 0≤∑ j ∈ Finset.range N,residual j^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hm := mul_le_mul_of_nonneg_left hn hK.le
    have hJR := mul_nonneg (mul_nonneg hK.le hJ.le) hR
    dsimp [φ,residual] at *
    nlinarith only [hh,hm,hJR]
  let g := fun n => Real.log (Real.exp 1+regressorEnergy φ n)
  have hw : (fun N => ∑ j ∈ Finset.range N,residual j^2/(1+leverage (information s₀.1.2 φ j) (φ j))) =O[atTop] g := by
    simpa only [closed_information] using hweighted
  obtain ⟨Cw,hCw,hCwb⟩ := isBigO_global_bound _ g (log_energy_one φ) hw
  have hwbound (N : ℕ) : (∑ j ∈ Finset.range N,residual j^2/(1+leverage (information s₀.1.2 φ j) (φ j)))≤(Cw+1)*g N := by
    have hh := (le_abs_self _).trans (hCwb N)
    nlinarith [log_energy_one φ N]
  apply rls_linear_energy_from_endpoint_max s₀.1.2 φ residual hA₀
    {N | η≤|closedGain p q (closedRun p q truth s₀ r w N)-truth (Fin.natAdd p 0)|}
    (K*(1+J)) (Cw+1) γ₀ (by positivity) (by linarith) hγ₀ hγ₁ hb hwbound
  intro ε hε
  exact actual_bad_endpoint_max_of_energy p q truth hB s₀ hA₀ r w η Cf γ₀ hη hCf hγ₀ htotal hweighted hforcing ε hε

theorem linear_bound_isBigO_on {f : ℕ → ℝ} (S : Set ℕ) (hf : ∀ n,0≤f n)
    (C : ℝ) (hC : 0<C) (hb : ∀ n∈S,f n≤C*(1+(n:ℝ))) :
    f =O[atTop ⊓ 𝓟 S] (fun n : ℕ => (n:ℝ)) := by
  apply IsBigO.of_bound (2*C)
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_ge_atTop 1] with n hn hS
  have hn1 : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (hf n),Real.norm_of_nonneg (Nat.cast_nonneg n)]
  have hh := hb n hS
  nlinarith only [hh,mul_nonneg hC.le (by linarith : 0≤(n:ℝ)-1)]

theorem endpoint_max_power_rate {d : ℕ} (φ : ℕ → Vec d) (S : Set ℕ)
    (C γ₀ : ℝ) (hC : 0<C) (hγ₀ : 0≤γ₀)
    (hlinear : ∀ n∈S,regressorEnergy φ n≤C*(1+(n:ℝ)))
    (hmax : ∀ ε : ℝ,0<ε → ∃ K : ℝ,0<K ∧ ∀ N∈S,
      prefixSquareMax φ N≤K*(Real.exp 1+regressorEnergy φ N)^ε*(1+(N:ℝ))^γ₀)
    (δ : ℝ) (hδ : 0<δ) :
    prefixSquareMax φ =O[atTop ⊓ 𝓟 S] (fun n : ℕ => (n:ℝ)^(γ₀+δ)) := by
  obtain ⟨K,hK,hM⟩ := hmax δ hδ
  let B := Real.exp 1+C
  have hB : 0<B := by dsimp [B];positivity
  apply IsBigO.of_bound (K*B^δ*2^(γ₀+δ))
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_ge_atTop 1] with n hn hnS
  have hn1 : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hT : 0≤1+(n:ℝ) := by positivity
  have hEn : 0≤Real.exp 1+regressorEnergy φ n := by
    have hh : 0≤regressorEnergy φ n := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    positivity
  have hupper : Real.exp 1+regressorEnergy φ n≤B*(1+(n:ℝ)) := by
    have hh := hlinear n hnS
    have hx := mul_nonneg (Real.exp_nonneg 1) (Nat.cast_nonneg (α := ℝ) n)
    dsimp [B];nlinarith only [hh,hx]
  have hp := Real.rpow_le_rpow hEn hupper hδ.le
  rw [Real.mul_rpow hB.le hT] at hp
  have hscale := mul_le_mul_of_nonneg_left hp hK.le
  have hm := mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hT γ₀)
  have heq : K*(B^δ*(1+(n:ℝ))^δ)*(1+(n:ℝ))^γ₀=K*B^δ*(1+(n:ℝ))^(γ₀+δ) := by
    rw [Real.rpow_add (by positivity : 0<1+(n:ℝ))]
    ring
  rw [heq] at hm
  have hpow := Real.rpow_le_rpow hT (by linarith : 1+(n:ℝ)≤2*(n:ℝ)) (by linarith : 0≤γ₀+δ)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg n)] at hpow
  have hf := (hM n hnS).trans hm
  have hz := mul_le_mul_of_nonneg_left hpow (mul_nonneg hK.le (Real.rpow_nonneg hB.le δ))
  rw [Real.norm_of_nonneg (prefix_max_nonnegative φ n),Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact hf.trans (hz.trans_eq (by ring))

theorem actual_bad_endpoint_rates (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s₀ : ClosedState p q) (hA₀ : s₀.1.2.PosDef) (r w : ℕ → ℝ)
    (η Cf γ₀ γ Y v : ℝ) (hη : 0<η) (hCf : 0<Cf) (hγ₀ : 0≤γ₀) (hγ₁ : γ₀<1) (hγ : γ₀<γ)
    (hr : ∀ n,|r n|≤Y)
    (hnoise : Tendsto (fun N => (∑ j ∈ Finset.range N,w j^2)/(N:ℝ)) atTop (𝓝 v))
    (htotal : (fun n => energy (closedRun p q truth s₀ r w n).1.2
      ((closedRun p q truth s₀ r w n).1.1-truth)+coordinateSquare (closedRun p q truth s₀ r w n).1.1)
      =O[atTop] (fun n => Real.log (Real.exp 1+regressorEnergy (closedTrajectory p q truth s₀ r w) n)))
    (hweighted : (fun N => ∑ j ∈ Finset.range N,(closedResidual p q truth s₀ r w j)^2/
      (1+leverage (closedRun p q truth s₀ r w j).1.2 (closedTrajectory p q truth s₀ r w j)))
      =O[atTop] (fun n => Real.log (Real.exp 1+regressorEnergy (closedTrajectory p q truth s₀ r w) n)))
    (hforcing : ∀ n,r n^2+w n^2≤Cf*(1+(n:ℝ))^γ₀) :
    let φ := closedTrajectory p q truth s₀ r w
    let S := {N | η≤|closedGain p q (closedRun p q truth s₀ r w N)-truth (Fin.natAdd p 0)|}
    let l := atTop ⊓ 𝓟 S
    (regressorEnergy φ =O[l] (fun n : ℕ => (n:ℝ))) ∧
    ((fun N => ∑ j ∈ Finset.range N,(closedResidual p q truth s₀ r w j)^2) =O[l]
      (fun n : ℕ => (n:ℝ)^γ)) ∧
    (prefixSquareMax φ =O[l] (fun n : ℕ => (n:ℝ)^γ)) ∧
    ((fun n => energy (closedRun p q truth s₀ r w n).1.2
      ((closedRun p q truth s₀ r w n).1.1-truth)) =O[l] (fun n : ℕ => Real.log (n:ℝ))) := by
  dsimp only
  let φ := closedTrajectory p q truth s₀ r w
  let S := {N | η≤|closedGain p q (closedRun p q truth s₀ r w N)-truth (Fin.natAdd p 0)|}
  let l := atTop ⊓ 𝓟 S
  obtain ⟨C,hC,hlinear⟩ := actual_bad_endpoint_linear_energy p q truth hB s₀ hA₀ r w
    η Cf γ₀ Y v hη hCf hγ₀ hγ₁ hr hnoise htotal hweighted hforcing
  have hr0 : ∀ n,0≤regressorEnergy φ n := fun n => add_nonneg zero_le_one
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hlin : regressorEnergy φ =O[l] (fun n : ℕ => (n:ℝ)) :=
    linear_bound_isBigO_on S hr0 C hC hlinear
  have hmax : ∀ δ : ℝ,0<δ → prefixSquareMax φ =O[l]
      (fun n : ℕ => (n:ℝ)^(γ₀+δ)) := by
    intro δ hδ
    apply endpoint_max_power_rate φ S C γ₀ hC hγ₀ hlinear _ δ hδ
    intro ε hε
    exact actual_bad_endpoint_max_of_energy p q truth hB s₀ hA₀ r w η Cf γ₀ hη hCf hγ₀ htotal hweighted hforcing ε hε
  have hl : Tendsto (fun n : ℕ => (n:ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.mono_left inf_le_left
  have hw : (fun N => ∑ j ∈ Finset.range N,(closedResidual p q truth s₀ r w j)^2/
      (1+leverage (information s₀.1.2 φ j) (φ j))) =O[l]
      (fun n => Real.log (Real.exp 1+regressorEnergy φ n)) := by
    simpa only [closed_information] using hweighted.mono (show l≤atTop from inf_le_left)
  have hR := rls_bad_endpoint_loss_rate s₀.1.2 φ (closedResidual p q truth s₀ r w) hA₀ l γ₀ γ hγ₀ hγ hl hlin hmax hw
  have hV := rls_energy_log_rate s₀.1.2 φ (fun n => (closedRun p q truth s₀ r w n).1.1)
    truth hA₀ l hl hlin (by simpa only [closed_information] using htotal.mono (show l≤atTop from inf_le_left))
  have hm := hmax (γ-γ₀) (by linarith)
  rw [show γ₀+(γ-γ₀)=γ by ring] at hm
  exact ⟨hlin,hR.isBigO,hm,by simpa only [closed_information] using hV⟩

end Paper002.Moment.EndpointClosure
