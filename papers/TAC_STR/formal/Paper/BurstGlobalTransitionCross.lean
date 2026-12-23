import Paper.BurstGlobalTransitionComplete
import Paper.BurstGlobalCrossApplication
import Paper.BurstActualKnownCross
import Paper.SourceIdealApplication
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal MatrixOrder
namespace GramCov.FrozenTracking
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy GramCov.FrozenDerivative GramCov.GrowthState Paper002.Moment.BurstWindow
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
-- latex/main.tex:995-1055. One actual C3/A3/known-cross event after the original global N.
theorem source_global_transition_cross_event (p q m k : ℕ)
    (e : Fin (m+(k+1)) ≃ Fin (p+(q+1))) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (hAc : Ac.coeff 0=0) (Dpoly : ℝ[X]) (hmodelA : 1-impulseOutputPolynomial p q truth=1+Dpoly*Ac)
    (hmodelB : impulseInputPolynomial p q truth=Dpoly*Bc)
    (hDpoly : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z Dpoly≠0) (hdk : Dpoly.natDegree≤k)
    (l : ℕ) (Fmat : GramCov.RLS.Mat l) (cn : Vec l)
    (hcn : ∀i,Summable (fun j=>|((Fmat^j)*ᵥcn) i|))
    (Ch ρ τ : ℝ) (hCh : 0≤Ch) (hρ : 0≤ρ) (hρ1 : ρ<1) (hτ : 0≤τ) (hτ1 : τ<1)
    (hdec : ∀(x : Vec l) (t : ℕ),‖WithLp.toLp 2 ((Fmat^t)*ᵥx)‖≤Ch*ρ^t*‖WithLp.toLp 2 x‖)
    (a A Y v s K η : ℝ) (ha : 0<a) (hA : 0≤A)
    (hv : 0<v) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hη : 0<η) (hY : 0≤Y) (δphysical : ℝ) (hδphysical : 0<δphysical) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let G:=actualImpulseGram p q truth Γs (p+(q+1))
    let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
    let P : Mat (m+(k+1)):=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    ∃ (cD : ℕ → ℝ) (δ c C B D R Cφ Kcross : ℝ),Summable (fun j=>|cD j|) ∧
      (Dpoly:PowerSeries ℝ)*PowerSeries.mk cD=1 ∧ 0<Kcross ∧ 0<δ ∧ 0<c ∧ 0<C ∧ 0<B ∧ 0<D ∧ 1≤R ∧ 0<Cφ ∧
      ∀ (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState p q) (r w : ℕ → Ω → ℝ),
      (∀ ω,(s₀ ω).1.2.PosDef) → Measurable[F 0] s₀ →
      (∀ n,Measurable[F 0] (r n)) → (∀ n,Measurable[F (n+1)] (w n)) → ∀N : ℕ,
      (∀ n,N≤n → μ[w n|F n]=ᵐ[μ]fun _=>0) →
      (∀ n,N≤n → μ[(fun ω=>w n ω^2)|F n]=ᵐ[μ]fun _=>v) →
      (∀ n,N≤n → positiveConditionalMoment (F n) μ (fun ω=>ENNReal.ofReal (|w n ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K) →
      ∀(T : Ω → ℕ),Measurable[F N] T → ∃ E : Set Ω,MeasurableSet E ∧
        ((fun _=>1-3*η)≤ᵐ[μ]μ[E.indicator (fun _=>(1:ℝ))|F N]) ∧
        ∀ ω∈E,∀ (κ Λ L J : ℝ),
        0≤κ → 1≤Λ → 1≤L → 0≤J → R≤J*Λ → D≤a*L/2 → ((T ω):ℝ)≤J*Λ →
        GuoBursts.physicalHistorySquare p q (Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N)≤A*J*Λ →
        let run:=fun j=>Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (N+j)
        let θ:=fun j=>(run j).1.1
        let M₀:=Γᵀ*(run 0).1.2*Γ
        let M:=fun j=>Γᵀ*(run j).1.2*Γ
        let ec:=fun j=>coordinateVector (canonicalError p q m k truth (run j).1.1 Ac Bc S W hbij)
        ‖WithLp.toLp 2 (actualFullKernelState p q (m+(k+1)) truth (Γ*(1-P))
          (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N)‖^2≤A*L →
        (∀ j<(T ω),|r (N+j) ω|≤Y) →
        (∀ x : Vec (m+(k+1)),a*(L*‖WithLp.toLp 2 x‖^2+J*‖WithLp.toLp 2 (P*ᵥx)‖^2)≤x ⬝ᵥ(M₀*ᵥx)) →
        ec 0 ⬝ᵥ(M₀*ᵥec 0)≤A*κ → B*(κ+R+Λ)/L<δ^2 →
        (∀ t≤(T ω),‖WithLp.toLp 2 (ec t)‖<δ ∧
          ‖WithLp.toLp 2 (ec t)‖^2≤B*(κ+R+Λ)/L ∧
          Paper002.closedGain p q (run t)≠0 ∧
          ‖WithLp.toLp 2 ((run t).1.1-truth)‖≤δphysical ∧
          ec t ⬝ᵥ(M t*ᵥec t)≤(2*(v+1))*(A*κ+R+Real.log ((M t).det/M₀.det)) ∧
          (∑j∈Finset.range t,‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth (s₀ ω)
            (fun j=>r j ω) (fun j=>w j ω) (N+j))‖^2)≤Cφ*J*Λ ∧
          (∑j∈Finset.range t,(w (N+j) ω)^2)≤D*((t:ℝ)+1) ∧
          ∀ x : Vec (m+(k+1)),
            c*(L+(t:ℝ)/Λ)*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M t*ᵥx) ∧
            x ⬝ᵥ(M t*ᵥx)≤(1+C*Λ)*(x ⬝ᵥ(M₀*ᵥx))+C*((t:ℝ)+R)*‖WithLp.toLp 2 x‖^2) ∧

        let qglobal:=polynomialFilter Bc (actualInputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))-
          polynomialFilter Ac (actualOutputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))
        ‖WithLp.toLp 2 (weakEndState qglobal N k)‖^2≤A*J*Λ →
        ∀(ξ : ℕ → Vec l) (Cξ Apre : ℝ),0≤Cξ → 0≤Apre → Apre≤J*Λ →
        (∀j,‖WithLp.toLp 2 (ξ j)‖≤Cξ*τ^j) →
        let z:=fun j=>GramCov.linearNoiseRun Fmat cn (fun j (_ : Unit)=>w j ω) j ()
        ‖WithLp.toLp 2 (z N)‖^2+Cξ^2*τ^(2*N)≤A*Apre →
        ∀Zprior : Matrix (Fin l) (Fin (k+1)) ℝ,
        let Z:=fun n=>Zprior+crossPrefix (fun t=>z t+ξ t)
          (fun t=>fun i : Fin (k+1)=>qglobal ((t:ℤ)-(i:ℤ))) n
        ‖GramCov.euclideanOperator (Z (N+T ω))‖^2≤
          4*‖GramCov.euclideanOperator (Z N)‖^2+4*((l*(k+1):ℕ):ℝ)*Kcross*J*Λ+
            4*((l*(k+1):ℕ):ℝ)*Kcross^2*Apre*J*Λ+16*((l*(k+1):ℕ):ℝ)*Kcross^2*
              (B*(κ+R+Λ)/L)*J^2*Λ^2 := by
  dsimp only
  obtain ⟨δ,c,C,B,D,R,Cφ,hδ,hc,hC,hBpos,hD,hR,hCφ,hbound⟩:=
    source_global_transition_complete_probability (μ:=μ) p q m k e truth hB Ac Bc S W hbij
      a A Y v s K η ha hA hv hs hs4 hK hη hY δphysical hδphysical
  let Ko:=((k+1:ℕ)*(1+v*∑i : Fin l,(∑'j,|((Fmat^j)*ᵥcn) i|)^2))/η
  have hKo : 0≤Ko:=by dsimp [Ko];positivity
  obtain ⟨cD,Kcross,hcD,hinv,hKcross,hcross⟩:=source_global_terminal_cross_budget p q m k l truth
    Dpoly Ac Bc hmodelA hmodelB hDpoly hdk S W hbij Fmat cn hcn Ch ρ τ hCh hρ hρ1 hτ hτ1 hdec
    A Y D Cφ Ko hA hD.le hCφ.le hKo
  refine ⟨cD,δ,c,C,B,D,R,Cφ,Kcross,hcD,hinv,hKcross,hδ,hc,hC,hBpos,hD,hR,hCφ,?_⟩
  intro F s₀ r w hI hs₀ hr hw N hmean hvar hhigh T hTm
  obtain ⟨E,hE,hEP,hEB⟩:=hbound F s₀ r w hI hs₀ hr hw N hmean hvar hhigh
  obtain ⟨H,hH,hHP,hHB⟩:=source_actual_known_cross_event_after μ F p q l k truth s₀ hs₀ r w hr hw
    Dpoly Ac Bc hAc cD Fmat cn hcn N v hv hmean
    (fun j hj=>by simpa only [pow_two] using hvar j hj) T hTm η hη
  refine ⟨E∩H,hE.inter hH,?_,?_⟩
  · have hp:=conditional_intersection_variable_lower μ (F N) (F.le N) E H hE hH
      (fun _=>2*η) (fun _=>η) hEP hHP
    convert hp using 1 <;> ext ω <;> ring
  · intro ω hω κ Λ L J hκ hΛ hL hJ hRJ hDL hTJ hphysical hχ href hprior hV hsmall
    have hclosed:=hEB ω hω.1 (T ω) κ Λ L J hκ hΛ hL hJ hRJ hDL hTJ hphysical hχ href hprior hV hsmall
    refine ⟨hclosed,?_⟩
    dsimp only
    intro hweak ξ Cξ Apre hCξ hApre hAJ hξ hstate Zprior
    have hJΛ : 1≤J*Λ:=hR.trans hRJ
    have hJ0 : 0<J:=by
      have hh : 0<J*Λ:=lt_of_lt_of_le zero_lt_one hJΛ
      rcases mul_pos_iff.mp hh with h|h
      · exact h.1
      · linarith only [h.2,hΛ]
    have hL0 : 0<L:=lt_of_lt_of_le zero_lt_one hL
    have hΔ : 0≤B*(κ+R+Λ)/L:=by positivity
    have hknown : (∑i : Fin l,∑j : Fin (k+1),(crossPrefix
        (fun t=>GramCov.linearNoiseRun Fmat cn (fun j (_ : Unit)=>w (N+j) ω) t ())
        (fun (t : ℕ)=>fun i : Fin (k+1)=>initialKnownWeakSignal Dpoly cD
          (fun u : ℤ=>(polynomialFilter Bc (actualInputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))-
            polynomialFilter Ac (actualOutputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))) ((N:ℤ)+u))
          (natInnovationSignal (fun j=>r (N+j) ω)) ((t:ℤ)-(i:ℤ))) (T ω) i j)^2)≤
        Ko*((k+1:ℕ)+∑t∈Finset.range (T ω),‖WithLp.toLp 2 (fun i : Fin (k+1)=>initialKnownWeakSignal Dpoly cD
          (fun u : ℤ=>(polynomialFilter Bc (actualInputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))-
            polynomialFilter Ac (actualOutputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))) ((N:ℤ)+u))
          (natInnovationSignal (fun j=>r (N+j) ω)) ((t:ℤ)-(i:ℤ)))‖^2):=by
      have hh:=hHB ω hω.2
      dsimp only at hh
      rw [Finset.sum_comm] at hh
      simpa only [crossPrefix,Matrix.sum_apply,Matrix.vecMulVec_apply,source_noise_run_pathwise,Ko] using hh
    exact hcross (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) ξ Cξ hCξ hξ N (T ω) Apre J Λ
      (B*(κ+R+Λ)/L) hApre hJ0 (zero_le_one.trans hΛ) hΔ hJΛ hAJ
      (hTJ.trans (by nlinarith only [show 0≤J*Λ by positivity]))
      (fun j hj=>(hclosed j hj.le).2.2.1)
      (fun j hj=>(hclosed j hj.le).2.1)
      (hclosed (T ω) le_rfl).2.2.2.2.2.1 hweak href
      (hclosed (T ω) le_rfl).2.2.2.2.2.2.1 hstate hknown Zprior

end GramCov.FrozenTracking
