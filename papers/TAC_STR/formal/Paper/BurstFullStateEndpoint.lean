import Paper.BurstGlobalPhysicalEndpoint
import Paper.BurstGlobalRecordEndpoint
import Paper.BurstCanonicalEndpoint
import Paper.BurstKernelEndpoint
import Paper.BurstRecordExtraState
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment
open scoped BigOperators
namespace Paper002.Moment.BurstWindow
open GramCov.RecordMeasure GramCov.SourceWeak

theorem actual_full_state_norm_squared (p q m k a : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (P : Fin m → ℝ[X]) (cP : Fin m → ℕ → ℝ)
    (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) :
    ‖WithLp.toLp 2 (actualFullExpandedState p q m k a truth Ac Bc P cP F c V s₀ r w N)‖^2=
      GuoBursts.physicalHistorySquare p q (Paper002.closedRun p q truth s₀ r w N)+
      ‖WithLp.toLp 2 (actualRecordState P Bc k (-(k:ℤ)) (N:ℤ)
        (polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
          polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) cP)‖^2+
      ‖WithLp.toLp 2 (GramCov.linearNoiseRun F c (fun j (_ : Unit)=>w j) N ())‖^2+
      ‖WithLp.toLp 2 (actualFullKernelState p q a truth V s₀ r w N)‖^2 := by
  rw [actual_full_expanded_state_blocks,GramCov.euclidean_sum_norm_sq,GramCov.euclidean_sum_norm_sq,
    GramCov.euclidean_sum_norm_sq,GramCov.euclidean_sum_norm_sq]
  simp only [EuclideanSpace.norm_sq_eq,GuoBursts.physicalHistorySquare]
  simp only [PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
  ring

end Paper002.Moment.BurstWindow
namespace GramCov.FrozenTracking
open GramCov.LocalEnergy GramCov.GrowthState GramCov.SourceWeak GramCov.RecordMeasure
  GramCov.CanonicalNoise Paper002.Moment.BurstWindow

-- latex/main.tex:325-329,1034-1055. All four blocks are the same original a_N; none is restarted or replaced.
theorem source_full_state_endpoint (p q m k a : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (hA : Ac.natDegree≤p) (hBc : Bc.natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z Bc≠0)
    (P : Fin (m+1) → ℝ[X]) (cP : Fin (m+1) → ℕ → ℝ)
    (hcP : ∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=(P i:PowerSeries ℝ))
    (b : Vec (m+1)) (hpoly : Polynomial.ofFn (m+1) b=Bc)
    (U : GramCov.RLS.Mat (m+1)) (hU : IsUnit U)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ)
    (hker : ∀i : Fin a,∀j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥ(fun d=>V d i)=0) :
    let F:=conjugateState U (companionMatrix b)
    let c:=U*ᵥinputImpulse b
    ∃δ C ρ : ℝ,0<δ ∧ 0<C ∧ 0<ρ ∧ ρ<1 ∧
      ∀(s₀ : ClosedState p q) (r w : ℕ → ℝ) (N T : ℕ) (L : ℝ),0≤L →
      (∀j<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w (N+j))≠0) →
      (∀j<T,‖WithLp.toLp 2 ((Paper002.closedRun p q truth s₀ r w (N+j)).1.1-truth)‖≤δ) →
      (∀j<T,(r (N+j))^2+(w (N+j))^2≤L^2) → k≤T → q≤T →
      (∀i,max (P i).natDegree Bc.natDegree≤T) →
      ‖WithLp.toLp 2 (actualFullExpandedState p q (m+1) k a truth Ac Bc P cP F c V s₀ r w (N+T))‖≤
        C*ρ^T*‖WithLp.toLp 2 (actualFullExpandedState p q (m+1) k a truth Ac Bc P cP F c V s₀ r w N)‖+C*L := by
  dsimp only
  let F:=conjugateState U (companionMatrix b)
  let c:=U*ᵥinputImpulse b
  have hbmin : ∀z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (m+1) b).map Complex.ofRealHom).eval z≠0:=by
    intro z hz
    simpa only [hpoly,Polynomial.eval_map,Polynomial.aeval_def] using hmin z hz
  have htruemin : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0:=by
    intro z hz
    simpa only [Polynomial.aeval_def,Polynomial.eval_map,input_polynomial_ofFn,trueInputCoefficients] using hB z hz
  obtain ⟨δp,Cp,ρp,hδp,hCp,hρp,hρp1,hphysical⟩:=source_global_physical_endpoint p q truth hB
  obtain ⟨δr,Cr,ρr,hδr,hCr,hρr,hρr1,hrecord⟩:=source_global_record_endpoint p q (m+1) k truth hB Ac Bc hAc hA hBc hmin P cP hcP
  obtain ⟨Cz,ρz,hCz,hρz,hρz1,hnoise⟩:=actual_canonical_noise_endpoint b hbmin U hU
  obtain ⟨Ck,ρk,hCk,hρk,hρk1,hkernel⟩:=actual_kernel_state_endpoint p q a truth htruemin V hker
  let ρ:=max ρp (max ρr (max ρz ρk))
  have hρ : 0<ρ:=hρp.trans_le (le_max_left _ _)
  have hρ1 : ρ<1:=max_lt hρp1 (max_lt hρr1 (max_lt hρz1 hρk1))
  let K:=Cp+2*Cr+Cz+Ck
  have hK : 0<K:=by dsimp [K];positivity
  let C:=2*K
  refine ⟨min δp δr,C,ρ,lt_min hδp hδr,by dsimp [C];positivity,hρ,hρ1,?_⟩
  intro s₀ r w N T L hL hgain hclose hforce hk hq hdeg
  let A:=fun n=>actualFullExpandedState p q (m+1) k a truth Ac Bc P cP F c V s₀ r w n
  let R:=fun n : ℕ=>actualRecordState P Bc k (-(k:ℤ)) (n:ℤ)
    (polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
      polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) cP
  let Z:=fun n=>GramCov.linearNoiseRun F c (fun j (_ : Unit)=>w j) n ()
  let χ:=fun n=>actualFullKernelState p q a truth V s₀ r w n
  let I:=‖WithLp.toLp 2 (A N)‖
  have hI : 0≤I:=norm_nonneg _
  have hblocks (n : ℕ) : ‖WithLp.toLp 2 (A n)‖^2=GuoBursts.physicalHistorySquare p q (Paper002.closedRun p q truth s₀ r w n)+
      ‖WithLp.toLp 2 (R n)‖^2+‖WithLp.toLp 2 (Z n)‖^2+‖WithLp.toLp 2 (χ n)‖^2:=
    actual_full_state_norm_squared p q (m+1) k a truth Ac Bc P cP F c V s₀ r w n
  have hIphysical : GuoBursts.physicalHistorySquare p q (Paper002.closedRun p q truth s₀ r w N)≤I^2:=by
    have hh:=hblocks N
    change I^2=_ at hh
    nlinarith only [hh,sq_nonneg ‖WithLp.toLp 2 (R N)‖,sq_nonneg ‖WithLp.toLp 2 (Z N)‖,sq_nonneg ‖WithLp.toLp 2 (χ N)‖]
  have hIN (x : ℝ) (hx : 0≤x) (hxs : x^2≤I^2) : x≤I:=by nlinarith only [hx,hI,hxs]
  have hRI : ‖WithLp.toLp 2 (R N)‖≤I:=hIN _ (norm_nonneg _) (by
    have hh:=hblocks N;change I^2=_ at hh
    nlinarith only [hh,GuoBursts.physical_history_square_nonneg p q (Paper002.closedRun p q truth s₀ r w N),
      sq_nonneg ‖WithLp.toLp 2 (Z N)‖,sq_nonneg ‖WithLp.toLp 2 (χ N)‖])
  have hZI : ‖WithLp.toLp 2 (Z N)‖≤I:=hIN _ (norm_nonneg _) (by
    have hh:=hblocks N;change I^2=_ at hh
    nlinarith only [hh,GuoBursts.physical_history_square_nonneg p q (Paper002.closedRun p q truth s₀ r w N),
      sq_nonneg ‖WithLp.toLp 2 (R N)‖,sq_nonneg ‖WithLp.toLp 2 (χ N)‖])
  have hχI : ‖WithLp.toLp 2 (χ N)‖≤I:=hIN _ (norm_nonneg _) (by
    have hh:=hblocks N;change I^2=_ at hh
    nlinarith only [hh,GuoBursts.physical_history_square_nonneg p q (Paper002.closedRun p q truth s₀ r w N),
      sq_nonneg ‖WithLp.toLp 2 (R N)‖,sq_nonneg ‖WithLp.toLp 2 (Z N)‖])
  have hw (j : ℕ) (hj : j<T) : |w (N+j)|≤L:=by
    have hh:=hforce j hj
    nlinarith only [hh,sq_nonneg (r (N+j)),sq_abs (w (N+j)),abs_nonneg (w (N+j)),hL]
  have hp:=hphysical s₀ r w N T I L hI hL hIphysical hgain
    (fun j hj=>(hclose j hj).trans (min_le_left _ _)) hforce
  have hr:=hrecord s₀ r w N T I L (-(k:ℤ)) hI hL (by omega) hIphysical hgain
    (fun j hj=>(hclose j hj).trans (min_le_right _ _)) hforce hk hdeg
  have hz:=hnoise w N T L hL hw
  have hχ:=hkernel s₀ r w N T L hL hq hw
  let E:=K*ρ^T*I+K*L
  have hE : 0≤E:=by dsimp [E];positivity
  have hppow : ρp^T≤ρ^T:=pow_le_pow_left₀ hρp.le (le_max_left _ _) T
  have hrpow : ρr^T≤ρ^T:=pow_le_pow_left₀ hρr.le ((le_max_left _ _).trans (le_max_right _ _)) T
  have hzpow : ρz^T≤ρ^T:=pow_le_pow_left₀ hρz.le
    ((le_max_left ρz ρk).trans ((le_max_right ρr (max ρz ρk)).trans (le_max_right _ _))) T
  have hkpow : ρk^T≤ρ^T:=pow_le_pow_left₀ hρk.le
    ((le_max_right ρz ρk).trans ((le_max_right ρr (max ρz ρk)).trans (le_max_right _ _))) T
  have hCpK : Cp≤K:=by dsimp [K];linarith
  have hCrK : 2*Cr≤K:=by dsimp [K];linarith
  have hCzK : Cz≤K:=by dsimp [K];linarith
  have hCkK : Ck≤K:=by dsimp [K];linarith
  have hpE : ‖WithLp.toLp 2 (physicalHistory p q (Paper002.closedRun p q truth s₀ r w (N+T)))‖≤E:=by
    have hi:=mul_le_mul_of_nonneg_right (mul_le_mul hCpK hppow (pow_nonneg hρp.le T) hK.le) hI
    have hl:=mul_le_mul_of_nonneg_right hCpK hL
    dsimp only [E]
    nlinarith only [hp,hi,hl]
  have hrE : ‖WithLp.toLp 2 (R (N+T))‖≤E:=by
    change ‖WithLp.toLp 2 (R (N+T))‖≤Cr*ρr^T*(‖WithLp.toLp 2 (R N)‖+I)+Cr*L at hr
    have hri:=mul_le_mul_of_nonneg_left hRI (mul_nonneg hCr.le (pow_nonneg hρr.le T))
    have hi:=mul_le_mul_of_nonneg_right (mul_le_mul hCrK hrpow (pow_nonneg hρr.le T) hK.le) hI
    have hl:=mul_le_mul_of_nonneg_right (show Cr≤K by linarith) hL
    dsimp only [E]
    nlinarith only [hr,hri,hi,hl]
  have hzE : ‖WithLp.toLp 2 (Z (N+T))‖≤E:=by
    change ‖WithLp.toLp 2 (Z (N+T))‖≤Cz*ρz^T*‖WithLp.toLp 2 (Z N)‖+Cz*L at hz
    have hzi:=mul_le_mul_of_nonneg_left hZI (mul_nonneg hCz.le (pow_nonneg hρz.le T))
    have hi:=mul_le_mul_of_nonneg_right (mul_le_mul hCzK hzpow (pow_nonneg hρz.le T) hK.le) hI
    have hl:=mul_le_mul_of_nonneg_right hCzK hL
    dsimp only [E]
    nlinarith only [hz,hzi,hi,hl]
  have hχE : ‖WithLp.toLp 2 (χ (N+T))‖≤E:=by
    change ‖WithLp.toLp 2 (χ (N+T))‖≤Ck*ρk^T*‖WithLp.toLp 2 (χ N)‖+Ck*L at hχ
    have hχi:=mul_le_mul_of_nonneg_left hχI (mul_nonneg hCk.le (pow_nonneg hρk.le T))
    have hi:=mul_le_mul_of_nonneg_right (mul_le_mul hCkK hkpow (pow_nonneg hρk.le T) hK.le) hI
    have hl:=mul_le_mul_of_nonneg_right hCkK hL
    dsimp only [E]
    nlinarith only [hχ,hχi,hi,hl]
  have hphysnorm : ‖WithLp.toLp 2 (physicalHistory p q (Paper002.closedRun p q truth s₀ r w (N+T)))‖^2=
      GuoBursts.physicalHistorySquare p q (Paper002.closedRun p q truth s₀ r w (N+T)):=physical_history_closed_norm p q _
  have hpsq:=pow_le_pow_left₀ (norm_nonneg _) hpE 2
  have hrsq:=pow_le_pow_left₀ (norm_nonneg _) hrE 2
  have hzsq:=pow_le_pow_left₀ (norm_nonneg _) hzE 2
  have hχsq:=pow_le_pow_left₀ (norm_nonneg _) hχE 2
  have heq:=hblocks (N+T)
  rw [hphysnorm] at hpsq
  change ‖WithLp.toLp 2 (A (N+T))‖≤C*ρ^T*I+C*L
  have hnorm : ‖WithLp.toLp 2 (A (N+T))‖≤2*E:=by
    nlinarith only [heq,hpsq,hrsq,hzsq,hχsq,hE,norm_nonneg (WithLp.toLp 2 (A (N+T)))]
  exact hnorm.trans_eq (by dsimp [E,C];ring)

end GramCov.FrozenTracking
