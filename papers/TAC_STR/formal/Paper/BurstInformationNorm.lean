import Paper.OuterApplication
import Paper.AnalyticRealBridge
import LegacyPaper002.TraceJensen
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Real Matrix Paper002 Paper002.Moment
open scoped BigOperators MatrixOrder
namespace GramCov.RecordMeasure

theorem positive_operator_norm_quadratic_bound {d : ℕ} (M : Mat d) (hM : M.PosSemidef)
    (K : ℝ) (hK : 0≤K) (hbound : ∀x : Vec d,x ⬝ᵥ(M*ᵥx)≤K*‖WithLp.toLp 2 x‖^2) :
    ‖GramCov.euclideanOperator M‖≤(d:ℝ)*K := by
  have horder : M≤K • (1:Mat d):=by
    apply Matrix.le_iff.mpr
    refine ⟨(Matrix.PosSemidef.one.smul hK).1.sub hM.1,?_⟩
    intro x
    have hh:=hbound x
    simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,
      dotProduct_smul,smul_eq_mul] at ⊢
    have hnorm : x ⬝ᵥx=‖WithLp.toLp 2 x‖^2:=by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [dotProduct,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
      simp only [pow_two]
    rw [hnorm]
    linarith
  have hh:=GramCov.real_operator_norm_of_entries M K hK (GramCov.matrix_scalar_entry_bound M K hM.nonneg horder)
  simpa only [Real.sqrt_mul_self (Nat.cast_nonneg (α:=ℝ) d)] using hh

theorem information_norm_from_sandwich {d : ℕ} (M0 M : Mat d) (hM0 : M0.PosSemidef) (hM : M.PosSemidef)
    (C Λ t R : ℝ) (hC : 0≤C) (hΛ : 0≤Λ) (ht : 0≤t) (hR : 0≤R)
    (hupper : ∀x : Vec d,x ⬝ᵥ(M*ᵥx)≤(1+C*Λ)*(x ⬝ᵥ(M0*ᵥx))+C*(t+R)*‖WithLp.toLp 2 x‖^2) :
    ‖GramCov.euclideanOperator M‖≤(d:ℝ)*((1+C*Λ)*Matrix.trace M0+C*(t+R)) := by
  have hdiag (i : Fin d) : 0≤M0 i i:=by
    have hh:=hM0.2 (Pi.single i (1:ℝ))
    simpa [star_trivial] using hh
  have htrace : 0≤Matrix.trace M0:=Finset.sum_nonneg (fun i _=>hdiag i)
  apply positive_operator_norm_quadratic_bound M hM _ (by positivity)
  intro x
  have ht:=psd_quadratic_trace_bound M0 hM0 x
  rw [coordinate_square_euclidean] at ht
  have hm:=mul_le_mul_of_nonneg_left ht (by positivity : 0≤1+C*Λ)
  have hh:=hupper x
  nlinarith only [hm,hh]

-- Original M0 trace and C.5 imply the actual terminal information norm has the polynomial size used by the entry logarithm.
theorem information_norm_burst_growth (d k : ℕ) (A C : ℝ) (hA : 0≤A) (hC : 0≤C) :
    ∃B : ℝ,0<B ∧ ∀(M0 M : Mat d),M0.PosSemidef → M.PosSemidef →
      ∀(n J κ t R : ℝ),0≤n → 0≤J → 1≤κ → 0≤t → 0≤R →
      let Λ:=κ^(2*k)
      t≤2*J*Λ → R≤J*Λ → Matrix.trace M0≤A*(n+J*Λ) →
      (∀x : Vec d,x ⬝ᵥ(M*ᵥx)≤(1+C*Λ)*(x ⬝ᵥ(M0*ᵥx))+C*(t+R)*‖WithLp.toLp 2 x‖^2) →
      ‖GramCov.euclideanOperator M‖≤B*(n+J)*κ^(4*k) := by
  let B:=1+(d:ℝ)*(A*(1+C)+3*C)
  refine ⟨B,by dsimp [B];positivity,?_⟩
  intro M0 M hM0 hM n J κ t R hn hJ hκ ht hR
  dsimp only
  let Λ:=κ^(2*k)
  intro hT hRJ htrace hupper
  have hΛ : 1≤Λ:=one_le_pow₀ hκ
  have hΛ0 : 0≤Λ:=zero_le_one.trans hΛ
  have hMnorm:=information_norm_from_sandwich M0 M hM0 hM C Λ t R hC hΛ0 ht hR hupper
  have hscale : 1+C*Λ≤(1+C)*Λ:=by nlinarith only [hΛ]
  have hnscale : n+J*Λ≤Λ*(n+J):=by nlinarith only [mul_nonneg hn (sub_nonneg.mpr hΛ)]
  have htracenon : 0≤Matrix.trace M0:=by
    apply Finset.sum_nonneg
    intro i hi
    have hh:=hM0.2 (Pi.single i (1:ℝ))
    simpa [star_trivial] using hh
  have htrace' : Matrix.trace M0≤A*(Λ*(n+J)):=htrace.trans (mul_le_mul_of_nonneg_left hnscale hA)
  have hp:=mul_le_mul hscale htrace' htracenon (by positivity : 0≤(1+C)*Λ)

  have htime : C*(t+R)≤3*C*J*Λ:=by nlinarith only [mul_le_mul_of_nonneg_left hT hC,mul_le_mul_of_nonneg_left hRJ hC]
  have hJL : J*Λ≤Λ^2*(n+J):=by
    have h₁:=mul_le_mul_of_nonneg_left hΛ hJ
    have h₂:=mul_le_mul_of_nonneg_left (show J≤n+J by linarith) (sq_nonneg Λ)
    have h₃:=mul_le_mul_of_nonneg_left h₁ hΛ0
    nlinarith only [h₂,h₃]
  have htime' : C*(t+R)≤3*C*Λ^2*(n+J):=htime.trans (by nlinarith only [mul_le_mul_of_nonneg_left hJL (by positivity : 0≤3*C)])
  have htotal : (1+C*Λ)*Matrix.trace M0+C*(t+R)≤(A*(1+C)+3*C)*Λ^2*(n+J):=by nlinarith only [hp,htime']
  have hm:=mul_le_mul_of_nonneg_left htotal (Nat.cast_nonneg (α:=ℝ) d)
  have he : Λ^2=κ^(4*k):=by dsimp [Λ];rw [←pow_mul];congr 1;omega
  rw [he] at hm
  have hnon : 0≤(n+J)*κ^(4*k):=by positivity
  dsimp only [B]
  nlinarith only [hMnorm,hm,hnon]

end GramCov.RecordMeasure
