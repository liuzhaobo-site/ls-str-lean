import LegacyPaper002.GrowthProduct
import LegacyPaper002.GuoBursts

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ENNReal ProbabilityTheory Topology MatrixOrder BigOperators
namespace Paper002.Moment.EndpointRates
open GrowthProduct

theorem linear_bound_from_sublinear_feedback (Z T C a γ : ℝ)
    (hZ : 1≤Z) (hT : 1≤T) (hC : 1≤C) (ha : 0≤a) (ha1 : a<1)
    (hγ : 0≤γ) (hag : a+γ≤1)
    (hbound : Z≤C*T+C*Z^a*T^γ) :
    Z≤max (2*C) ((2*C)^((1-a)⁻¹))*T := by
  have hZpos : 0<Z := lt_of_lt_of_le zero_lt_one hZ
  have hTpos : 0<T := lt_of_lt_of_le zero_lt_one hT
  have hCpos : 0<C := lt_of_lt_of_le zero_lt_one hC
  have ha' : 0<1-a := by linarith
  by_cases hsmall : Z≤2*C*T
  · exact hsmall.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hTpos.le)
  have hlarge : 2*C*T<Z := lt_of_not_ge hsmall
  have hmul : Z≤(2*C)*T^γ*Z^a := by nlinarith only [hbound,hlarge]
  have hpower : Z^(1-a)≤(2*C)*T^γ := by
    rw [Real.rpow_sub hZpos,Real.rpow_one]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hZpos a)).2 hmul
  have hh := (Real.le_rpow_inv_iff_of_pos hZpos.le
    (mul_nonneg (by positivity : 0≤2*C) (Real.rpow_nonneg hTpos.le γ)) ha').2 hpower
  rw [Real.mul_rpow (by positivity : 0≤2*C) (Real.rpow_nonneg hTpos.le γ),
    ←Real.rpow_mul hTpos.le] at hh
  have hexp : γ*(1-a)⁻¹≤1 := by
    rw [←div_eq_mul_inv]
    exact (div_le_one ha').2 (by linarith)
  have ht : T^(γ*(1-a)⁻¹)≤T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT hexp
  exact hh.trans ((mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg (by positivity) _)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hTpos.le))

theorem rls_linear_energy_from_endpoint_max {d : ℕ} (A : Mat d) (φ : ℕ → Vec d)
    (residual : ℕ → ℝ) (hA : A.PosDef) (S : Set ℕ) (C₀ Cw γ : ℝ)
    (hC₀ : 0<C₀) (hCw : 0<Cw) (hγ : 0≤γ) (hγ1 : γ<1)
    (hbalance : ∀ N,regressorEnergy φ N≤C₀*(1+(N:ℝ)+(∑ j ∈ Finset.range N,residual j^2)))
    (hweighted : ∀ N,(∑ j ∈ Finset.range N,residual j^2/
      (1+leverage (information A φ j) (φ j)))≤Cw*Real.log (Real.exp 1+regressorEnergy φ N))
    (hmax : ∀ ε : ℝ,0<ε → ∃ K : ℝ,0<K ∧ ∀ N∈S,
      prefixSquareMax φ N≤K*(Real.exp 1+regressorEnergy φ N)^ε*(1+(N:ℝ))^γ) :
    ∃ C : ℝ,0<C ∧ ∀ N∈S,regressorEnergy φ N≤C*(1+(N:ℝ)) := by
  let δ := (1-γ)/4
  have hδ : 0<δ := by dsimp [δ];linarith
  obtain ⟨K,hK,hM⟩ := hmax δ hδ
  let M := matrixAbsSum A⁻¹
  have hM0 : 0≤M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let F := (1+M*K)*Cw/δ
  have hF : 0<F := div_pos (mul_pos (by positivity) hCw) hδ
  let B := 1+Real.exp 1+C₀+C₀*F
  have hB : 1≤B := by dsimp [B];nlinarith [Real.exp_pos 1,mul_pos hC₀ hF]
  let a := 2*δ
  have ha : 0≤a := by dsimp [a];positivity
  have ha1 : a<1 := by dsimp [a,δ];linarith
  have hag : a+γ≤1 := by dsimp [a,δ];linarith
  let C := max (2*B) ((2*B)^((1-a)⁻¹))
  have hC : 0<C := (show 0<2*B by linarith).trans_le (le_max_left _ _)
  refine ⟨C,hC,fun N hNS => ?_⟩
  let Z := Real.exp 1+regressorEnergy φ N
  let T := 1+(N:ℝ)
  have hr : 1≤regressorEnergy φ N := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hZ : 1≤Z := by dsimp [Z];linarith [Real.exp_pos 1]
  have hZpos : 0<Z := lt_of_lt_of_le zero_lt_one hZ
  have hT : 1≤T := by dsimp [T];linarith [Nat.cast_nonneg (α := ℝ) N]
  have hp : 1≤Z^δ*T^γ := by
    have hz := Real.one_le_rpow hZ hδ.le
    have ht := Real.one_le_rpow hT hγ
    nlinarith only [hz,ht,mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr ht)]
  have hW0 : 0≤∑ j ∈ Finset.range N,residual j^2/(1+leverage (information A φ j) (φ j)) :=
    Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (denominator_positive _ _ (information_positive_all A φ hA j)).le
  have hfactor : 1+M*prefixSquareMax φ N≤(1+M*K)*Z^δ*T^γ := by
    have hh := mul_le_mul_of_nonneg_left (hM N hNS) hM0
    change M*prefixSquareMax φ N≤M*(K*Z^δ*T^γ) at hh
    nlinarith only [hh,hp]
  have hR := rls_prefix_loss_bound A φ residual hA N (prefixSquareMax φ N) (coordinate_le_prefix_max φ N)
  have hloss : (∑ j ∈ Finset.range N,residual j^2)≤(1+M*K)*Z^δ*T^γ*(Cw*Real.log Z) := by
    have hh := mul_le_mul hfactor (hweighted N) hW0
      (show 0≤(1+M*K)*Z^δ*T^γ by positivity)
    exact hR.trans hh
  have hlog := Real.log_le_rpow_div hZpos.le hδ
  have hlogmul := mul_le_mul_of_nonneg_left hlog
    (show 0≤(1+M*K)*Z^δ*T^γ*Cw by positivity)
  have hpow : Z^δ*Z^δ=Z^a := by rw [←Real.rpow_add hZpos];congr 1;dsimp [a];ring
  have hFbound : (∑ j ∈ Finset.range N,residual j^2)≤F*Z^a*T^γ := by
    have heq : ((1+M*K)*Z^δ*T^γ*Cw)*(Z^δ/δ)=F*Z^a*T^γ := by
      dsimp [F]
      rw [show ((1+M*K)*Z^δ*T^γ*Cw)*(Z^δ/δ)=
        ((1+M*K)*Cw/δ)*(Z^δ*Z^δ)*T^γ by ring,hpow]
    rw [heq] at hlogmul
    nlinarith only [hloss,hlogmul]
  have hZfeedback : Z≤B*T+B*Z^a*T^γ := by
    have hb := hbalance N
    have hm := mul_le_mul_of_nonneg_left hFbound hC₀.le
    have h1 : Real.exp 1+C₀≤B := by dsimp [B];nlinarith [mul_pos hC₀ hF]
    have h2 : C₀*F≤B := by dsimp [B];linarith [Real.exp_pos 1]
    have h3 := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hT)
    have h4 := mul_le_mul_of_nonneg_right h2
      (mul_nonneg (Real.rpow_nonneg hZpos.le a) (Real.rpow_nonneg (zero_le_one.trans hT) γ))
    have he := mul_le_mul_of_nonneg_left hT (Real.exp_nonneg 1)
    dsimp [Z,T] at hb ⊢
    nlinarith only [hb,hm,h3,h4,he]
  have hlin := linear_bound_from_sublinear_feedback Z T B a γ hZ hT hB ha ha1 hγ hag hZfeedback
  have hle : regressorEnergy φ N≤Z := by dsimp [Z];linarith [Real.exp_pos 1]
  exact hle.trans hlin

theorem noise_sum_linear_bound (w : ℕ → ℝ) (v : ℝ)
    (hlim : Tendsto (fun N => (∑ j ∈ Finset.range N,w j^2)/(N:ℝ)) atTop (𝓝 v)) :
    ∃ C : ℝ,0<C ∧ ∀ N,(∑ j ∈ Finset.range N,w j^2)≤C*(1+(N:ℝ)) := by
  have hC : 0 < |v| + 1 := by positivity
  have he : ∀ᶠ N in atTop,(∑ j ∈ Finset.range N,w j^2)/(N:ℝ)< |v| + 1 :=
    hlim.eventually (eventually_lt_nhds (by linarith [le_abs_self v] : v< |v| + 1))
  have hb : ∀ᶠ N in atTop,(∑ j ∈ Finset.range N,w j^2)≤(|v|+1)*(1+(N:ℝ)) := by
    filter_upwards [he,eventually_gt_atTop 0] with N hN hpos
    have hp : (0:ℝ)<(N:ℝ) := by exact_mod_cast hpos
    have hh := (div_lt_iff₀ hp).1 hN
    nlinarith only [hh,hC]
  have hH : ∀ N : ℕ,1≤1+(N:ℝ) := fun N => by have hh := Nat.cast_nonneg (α := ℝ) N;linarith
  obtain ⟨C,hC0,hCb⟩ := GuoBursts.eventual_two_term_bound_to_all
    (fun N => ∑ j ∈ Finset.range N,w j^2) (fun _ => 0) (fun N => 1+(N:ℝ))
    (fun _ => le_rfl) hH (|v|+1) hC.le (by simpa only [mul_zero,zero_add] using hb)
  refine ⟨C+1,by linarith,fun N => ?_⟩
  have hh := hCb N
  simp only [mul_zero,zero_add] at hh
  exact hh.trans (by nlinarith [hH N])

end Paper002.Moment.EndpointRates
