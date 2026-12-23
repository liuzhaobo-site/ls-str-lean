import LegacyPaper002.BurstSource
import Paper.StableNoise
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GenuineNoise GuoGlobal GuoEndpoint GrowthNoise EndpointFinal

-- latex/main.tex:961-979: global old-prefix bound and the actual finite future burst share one scale.
theorem finite_burst_prefix_bound {d : ℕ} (φ : ℕ → Vec d) (w : ℕ → ℝ)
    (D : ℕ) (hD : 0<D) (γ γ₁ CM CR Cf : ℝ) (hγ : 0≤γ) (hγγ₁ : γ≤γ₁)
    (hCM : 0≤CM) (hCR : 0≤CR) (hCf : 0≤Cf)
    (hw : ∀ j,w j^2≤Cf*(1+((j:ℕ):ℝ))^γ) :
    ∃ K : ℝ,0<K ∧ ∀ (n : ℕ) (U κ : ℝ),1≤n → 1≤κ → ((n:ℕ):ℝ)^γ₁≤U^2 →
      prefixSquareMax φ n≤CM*((n:ℕ):ℝ)^γ →
      (∀ j<D,coordinateSquare (φ (n+j))≤CR*U^2*κ^j) →
      (∀ j<n+D,coordinateSquare (φ j)≤K*(U^2*κ^(D-1))) ∧
      (∀ j<n+D,w j^2≤K*(U^2*κ^(D-1))) := by
  let K:=1+CM+CR+Cf*((D:ℝ)+2)^γ
  have hp : 0≤((D:ℝ)+2)^γ:=Real.rpow_nonneg (by positivity) _
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨K,hK,?_⟩
  intro n U κ hn hκ hU hmax hrows
  have hn1 : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hng : ((n:ℕ):ℝ)^γ≤((n:ℕ):ℝ)^γ₁:=Real.rpow_le_rpow_of_exponent_le hn1 hγγ₁
  have hpow : 1≤κ^(D-1) := one_le_pow₀ hκ
  have hbase : U^2≤U^2*κ^(D-1) := by nlinarith only [mul_nonneg (sq_nonneg U) (sub_nonneg.mpr hpow)]
  have hscale : 0≤U^2*κ^(D-1):=by positivity
  have hCMK : CM≤K := by dsimp [K];nlinarith only [hCR,mul_nonneg hCf hp]
  have hCRK : CR≤K := by dsimp [K];nlinarith only [hCM,mul_nonneg hCf hp]
  have hCfK : Cf*((D:ℝ)+2)^γ≤K := by dsimp [K];linarith
  constructor
  · intro j hj
    by_cases hjn : j<n
    · have hh:=(coordinate_le_prefix_max φ n j hjn).trans hmax
      exact hh.trans ((mul_le_mul_of_nonneg_left (hng.trans (hU.trans hbase)) hCM).trans
        (mul_le_mul_of_nonneg_right hCMK hscale))
    · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : n≤j)
      have hi : i<D := by omega
      have hip : κ^i≤κ^(D-1):=pow_le_pow_right₀ hκ (by omega)
      have hh:=(hrows i hi).trans (mul_le_mul_of_nonneg_left hip (mul_nonneg hCR (sq_nonneg U)))
      exact hh.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCRK hscale)
  · intro j hj
    have hjs : 1+(j:ℝ)≤((D:ℝ)+2)*(n:ℝ) := by
      have hj' : (j:ℝ)<(n:ℝ)+(D:ℝ) := by exact_mod_cast hj
      have hDn : (D:ℝ)≤(D:ℝ)*(n:ℝ):=by nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) (sub_nonneg.mpr hn1)]
      nlinarith
    have hpowj := Real.rpow_le_rpow (by positivity : (0:ℝ)≤1+(j:ℝ)) hjs hγ
    rw [Real.mul_rpow (by positivity : (0:ℝ)≤(D:ℝ)+2) (Nat.cast_nonneg n)] at hpowj
    have hh:=(hw j).trans (mul_le_mul_of_nonneg_left hpowj hCf)
    have hp2:=mul_le_mul_of_nonneg_left (hng.trans (hU.trans hbase)) (mul_nonneg hCf hp)
    have hp3:=mul_le_mul_of_nonneg_right hCfK hscale
    calc
      w j^2≤Cf*(((D:ℝ)+2)^γ*((n:ℕ):ℝ)^γ):=hh
      _≤(Cf*((D:ℝ)+2)^γ)*(U^2*κ^(D-1)):=by nlinarith only [hp2]
      _≤K*(U^2*κ^(D-1)):=hp3

end Paper002.Moment.BurstWindow
namespace GramCov
open Paper002

-- Every stable noise realization used below is the actual retained linear recursion, not a restart at N.
theorem linear_noise_prefix_bound {m : ℕ} (F : RLS.Mat m) (c : RLS.Vec m)
    (hc : ∀ i,Summable (fun j : ℕ=>|((F^j)*ᵥc) i|)) :
    ∃ C : ℝ,0<C ∧ ∀ (w : ℕ → ℝ) (N : ℕ) (A : ℝ),0≤A →
      (∀ j<N,w j^2≤A) →
      ‖WithLp.toLp 2 (linearNoiseRun F c (fun j (_ : Unit)=>w j) N ())‖^2≤C*A := by
  classical
  let H:=fun i : Fin m=>∑' j : ℕ,|((F^j)*ᵥc) i|
  refine ⟨1+∑ i : Fin m,(H i)^2,by positivity,?_⟩
  intro w N A hA hw
  let w':ℕ → Unit → ℝ:=fun j _=>if j<N then w j else 0
  have hb (j : ℕ) : |w' j ()|≤Real.sqrt A := by
    dsimp only [w']
    split_ifs with hj
    · exact (Real.le_sqrt (abs_nonneg _) hA).2 (by simpa only [sq_abs] using hw j hj)
    · simpa only [abs_zero] using Real.sqrt_nonneg A
  have he : linearNoiseRun F c (fun j (_ : Unit)=>w j) N ()=linearNoiseRun F c w' N () := by
    rw [linear_noise_prefix,linear_noise_prefix]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [w',if_pos (Finset.mem_range.mp hj)]
  rw [he,EuclideanSpace.norm_sq_eq]
  have hsum : (∑ i : Fin m,‖linearNoiseRun F c w' N () i‖^2)≤(∑ i : Fin m,H i^2)*A := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hh:=initial_reference_response_bounded F c w' (fun _=>Real.sqrt A)
      (fun _=>Real.sqrt_nonneg A) (fun j _=>hb j) hc N () i
    have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
    simpa only [Real.norm_eq_abs,mul_pow,Real.sq_sqrt hA,H,mul_comm A] using hh'
  change (∑ i : Fin m, ‖linearNoiseRun F c w' N () i‖^2)≤_
  exact hsum.trans (by nlinarith only [hA])

end GramCov
