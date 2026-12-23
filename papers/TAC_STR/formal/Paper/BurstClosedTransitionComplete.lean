import Paper.BurstClosedTransitionProbability
import Paper.BurstActualRawEnergy
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal MatrixOrder
namespace GramCov.FrozenTracking
open GramCov.LocalEnergy GramCov.FrozenDerivative GramCov.GrowthState Paper002.Moment.BurstWindow
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
-- latex/main.tex:1003-1038. One actual C3/A3 event retains noexit, raw energy, physical stability, and the real LS energy.
theorem source_closed_transition_complete_probability (p q m k : ℕ)
    (e : Fin (m+(k+1)) ≃ Fin (p+(q+1))) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (a A Y v s K η : ℝ) (ha : 0<a) (hA : 0≤A)
    (hv : 0<v) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hη : 0<η) (hY : 0≤Y) (δphysical : ℝ) (hδphysical : 0<δphysical) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let G:=actualImpulseGram p q truth Γs (p+(q+1))
    let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
    let P : Mat (m+(k+1)):=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    ∃ δ c C B D R Cφ : ℝ,0<δ ∧ 0<c ∧ 0<C ∧ 0<B ∧ 0<D ∧ 1≤R ∧ 0<Cφ ∧
      ∀ (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState p q) (r w : ℕ → Ω → ℝ),
      (∀ ω,(s₀ ω).1.2.PosDef) → Measurable[F 0] s₀ →
      (∀ n,Measurable[F 0] (r n)) → (∀ n,Measurable[F (n+1)] (w n)) →
      (∀ n,μ[w n|F n]=ᵐ[μ]fun _=>0) →
      (∀ n,μ[(fun ω=>w n ω^2)|F n]=ᵐ[μ]fun _=>v) →
      (∀ n,positiveConditionalMoment (F n) μ (fun ω=>ENNReal.ofReal (|w n ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K) →
      ∃ E : Set Ω,MeasurableSet E ∧
        ((fun _=>1-2*η)≤ᵐ[μ]μ[E.indicator (fun _=>(1:ℝ))|F 0]) ∧
        ∀ ω∈E,∀ (T : ℕ) (κ Λ L J : ℝ),
        0≤κ → 1≤Λ → 1≤L → 0≤J → R≤J*Λ → D≤a*L/2 → (T:ℝ)≤J*Λ →
        GuoBursts.physicalHistorySquare p q (s₀ ω)≤A*J*Λ →
        let run:=Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω)
        let θ:=fun j=>(run j).1.1
        let M₀:=Γᵀ*(s₀ ω).1.2*Γ
        let M:=fun j=>Γᵀ*(run j).1.2*Γ
        let ec:=fun j=>coordinateVector (canonicalError p q m k truth (run j).1.1 Ac Bc S W hbij)
        ‖WithLp.toLp 2 (plantKernelBoundaryState p q (m+(k+1)) truth (Γ*(1-P))
          (varyingOutputSignal p q truth θ (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))
          (varyingInputSignal p q truth θ (s₀ ω) (fun j=>r j ω) (fun j=>w j ω)) (fun j=>w j ω) 0)‖^2≤A*L →
        (∀ j<T,|r j ω|≤Y) →
        (∀ x : Vec (m+(k+1)),a*(L*‖WithLp.toLp 2 x‖^2+J*‖WithLp.toLp 2 (P*ᵥx)‖^2)≤x ⬝ᵥ(M₀*ᵥx)) →
        ec 0 ⬝ᵥ(M₀*ᵥec 0)≤A*κ → B*(κ+R+Λ)/L<δ^2 →
        ∀ t≤T,‖WithLp.toLp 2 (ec t)‖<δ ∧
          ‖WithLp.toLp 2 (ec t)‖^2≤B*(κ+R+Λ)/L ∧
          Paper002.closedGain p q (run t)≠0 ∧
          ‖WithLp.toLp 2 ((run t).1.1-truth)‖≤δphysical ∧
          ec t ⬝ᵥ(M t*ᵥec t)≤(2*(v+1))*(A*κ+R+Real.log ((M t).det/M₀.det)) ∧
          (∑j∈Finset.range t,‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth (s₀ ω)
            (fun j=>r j ω) (fun j=>w j ω) j)‖^2)≤Cφ*J*Λ ∧
          (∑j∈Finset.range t,(w j ω)^2)≤D*((t:ℝ)+1) ∧
          ∀ x : Vec (m+(k+1)),
            c*(L+(t:ℝ)/Λ)*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M t*ᵥx) ∧
            x ⬝ᵥ(M t*ᵥx)≤(1+C*Λ)*(x ⬝ᵥ(M₀*ᵥx))+C*((t:ℝ)+R)*‖WithLp.toLp 2 x‖^2 := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let G:=actualImpulseGram p q truth Γs (p+(q+1))
  let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
  let P : Mat (m+(k+1)):=Matrix.reindex e.symm e.symm (rangeProjection G hG)
  have hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0:=by
    intro z hz
    simpa only [Polynomial.eval_map,Polynomial.aeval_def,trueInputCoefficients,input_polynomial_ofFn] using hB z hz
  obtain ⟨b,D,hb,hD,hfuture⟩:=source_future_plant_kernel_information_event (μ:=μ)
    p q (m+(k+1)) e truth hmin Γ (source_coordinate_bijective p q m k Ac Bc S W hbij).1 v s K η hv hs hs4 hK hη
  obtain ⟨δ0,c,C,B,hδ0,hc,hC,hBpos,hpath⟩:=source_closed_transition_prefix p q m k e truth hB Ac Bc S W hbij
    a b A Y D (2*(v+1)) ha hb hA hD.le (by positivity)
  obtain ⟨Rls,hRls,hls⟩:=source_transition_canonical_ls_event (μ:=μ) p q m k e truth Ac Bc S W hbij
    v s K η hv hs hs4 hη
  obtain ⟨δraw,Craw,hδraw,hCraw,hraw⟩:=source_actual_raw_prefix_energy p q truth hB
  have htruth : truth (Fin.natAdd p 0)≠0:=by
    have hh:=hB 0 (by simp)
    simpa [trueInputCoefficients,←Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.zero_lt_succ q)] using hh
  obtain ⟨δball,hδball,hball⟩:=source_canonical_prefix_ball p q m k truth Ac Bc S W hbij htruth
    (min δphysical δraw) (lt_min hδphysical hδraw)
  let δ:=min δ0 δball
  have hδ : 0<δ:=lt_min hδ0 hδball
  let Cφ:=Craw*(A+Y^2+2*D+1)
  have hCφ : 0<Cφ:=by dsimp [Cφ];positivity
  let R:=1+Rls
  have hR : 1≤R:=by dsimp [R];linarith
  refine ⟨δ,c,C,B,D,R,Cφ,hδ,hc,hC,hBpos,hD,hR,hCφ,?_⟩
  intro F s₀ r w hI hs₀ hr hw hmean hvar hhigh
  obtain ⟨E,hE,hEP,hEB⟩:=hfuture F w hw hvar hmean hhigh 0
  obtain ⟨H,hH,hHP,hHB⟩:=hls F s₀ r w hI hs₀ hr hw hmean hvar hhigh
  refine ⟨E∩H,hE.inter hH,?_,?_⟩
  · have hp:=conditional_intersection_variable_lower μ (F 0) (F.le 0) E H hE hH (fun _=>η) (fun _=>η) hEP hHP
    simpa only [two_mul] using hp
  · intro ω hω T κ Λ L J hκ hΛ hL hJ hRJ hDL hTJ hphysical
    let run:=Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω)
    let M₀:=Γᵀ*(s₀ ω).1.2*Γ
    let M:=fun j=>Γᵀ*(run j).1.2*Γ
    let ec:=fun j=>coordinateVector (canonicalError p q m k truth (run j).1.1 Ac Bc S W hbij)
    intro hχ href hprior hV hsmall
    have hclosed : ∀t≤T,‖WithLp.toLp 2 (ec t)‖<δ0 ∧
        ‖WithLp.toLp 2 (ec t)‖^2≤B*(κ+R+Λ)/L ∧ ∀x : Vec (m+(k+1)),
        c*(L+(t:ℝ)/Λ)*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M t*ᵥx) ∧
        x ⬝ᵥ(M t*ᵥx)≤(1+C*Λ)*(x ⬝ᵥ(M₀*ᵥx))+C*((t:ℝ)+R)*‖WithLp.toLp 2 x‖^2 := by
      apply hpath (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) T κ R Λ L J D
        (hI ω) hκ (zero_le_one.trans hR) hΛ hL hJ hRJ hD.le hDL hTJ hphysical hχ href
      · intro t ht
        have hh:=(hEB ω hω.1 t).1
        simp only [Nat.zero_add] at hh
        exact hh.trans (mul_le_mul_of_nonneg_left (by linarith : (t:ℝ)+1≤(t:ℝ)+R) hD.le)
      · exact hprior
      · intro t ht x
        have hP:=(pulled_projection_properties e (rangeProjection G hG)
          (range_projection_symmetric G hG) (range_projection_idempotent G hG))
        have hx : P*ᵥ(x-P*ᵥx)=0:=by rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,hP.2,sub_self]
        have hh:=(hEB ω hω.1 t).2
          (varyingOutputSignal p q truth (fun j=>(Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) j).1.1)
            (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))
          (varyingInputSignal p q truth (fun j=>(Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) j).1.1)
            (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))
          (varying_signal_plant_equation p q truth _ (s₀ ω) (fun j=>r j ω) (fun j=>w j ω)) (x-P*ᵥx) hx
        simpa only [Nat.zero_add,varying_regressor_signal_coordinates,actual_closed_varying_regressor] using hh
      · intro t ht hg
        have hh:=hHB ω hω.2 t hg
        simp only [Paper002.closedRun] at hh hV
        have hRlsR : Rls≤R:=by dsimp [R];linarith
        exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hV,hRlsR]) (by positivity))
      · exact hsmall.trans_le (pow_le_pow_left₀ hδ.le (min_le_left _ _) 2)
    have hcan (j : ℕ) (hj : j≤T) : ‖WithLp.toLp 2 (ec j)‖<δ:=by
      have hh:=(hclosed j hj).2.1
      nlinarith only [hh,hsmall,hδ,norm_nonneg (WithLp.toLp 2 (ec j))]
    have hactual (j : ℕ) (hj : j≤T) : Paper002.closedGain p q (run j)≠0 ∧
        ‖WithLp.toLp 2 ((run j).1.1-truth)‖≤min δphysical δraw:=by
      exact hball (run j).1.1 ((hcan j hj).trans_le (min_le_right _ _))
    intro t ht
    have hnoise : (∑j∈Finset.range t,(w j ω)^2)≤D*((t:ℝ)+1):=by
      simpa only [Nat.zero_add] using (hEB ω hω.1 t).1
    have hgain : ∀j<t,Paper002.closedGain p q (run j)≠0:=fun j hj=>(hactual j (hj.le.trans ht)).1
    have hLS:=hHB ω hω.2 t hgain
    have hLSfinal : ec t ⬝ᵥ(M t*ᵥec t)≤(2*(v+1))*(A*κ+R+Real.log ((M t).det/M₀.det)):=by
      have hRlsR : Rls≤R:=by dsimp [R];linarith
      have hV0 : ec 0 ⬝ᵥ(M₀*ᵥec 0)≤A*κ:=hV
      have hLS0 : ec t ⬝ᵥ(M t*ᵥec t)≤(2*(v+1))*
          ((ec 0 ⬝ᵥ(M₀*ᵥec 0))+Rls+Real.log ((M t).det/M₀.det)):=hLS
      exact hLS0.trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (add_le_add hV0 hRlsR) _) (by positivity))
    have hrawenergy:=hraw (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) t hgain
      (fun j hj=>(hactual j (hj.le.trans ht)).2.trans (min_le_right _ _))
    have hrenergy : (∑j∈Finset.range t,(r j ω)^2)≤Y^2*(t:ℝ):=by
      calc
        _≤∑j∈Finset.range t,Y^2:=by
          apply Finset.sum_le_sum
          intro j hj
          have hh:=href j ((Finset.mem_range.mp hj).trans_le ht)
          nlinarith only [hh,hY,abs_nonneg (r j ω),sq_abs (r j ω)]
        _=_:=by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul];ring
    have htt : (t:ℝ)≤T:=by exact_mod_cast ht
    have htJ : (t:ℝ)≤J*Λ:=htt.trans hTJ
    have hJΛ : 1≤J*Λ:=hR.trans hRJ
    have hforce : (∑j∈Finset.range t,((r j ω)^2+(w j ω)^2))≤(Y^2+2*D)*J*Λ:=by
      rw [Finset.sum_add_distrib]
      have hrr:=mul_le_mul_of_nonneg_left htJ (sq_nonneg Y)
      have hww:=mul_le_mul_of_nonneg_left (show (t:ℝ)+1≤2*(J*Λ) by linarith only [htJ,hJΛ]) hD.le
      nlinarith only [hrenergy,hnoise,hrr,hww]
    have henergy : (∑j∈Finset.range t,‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth (s₀ ω)
        (fun j=>r j ω) (fun j=>w j ω) j)‖^2)≤Cφ*J*Λ:=by
      have hm:=mul_le_mul_of_nonneg_left (add_le_add hphysical hforce) hCraw.le
      have hz : 0≤Craw*J*Λ:=by positivity
      dsimp only [Cφ]
      nlinarith only [hrawenergy,hm,hz]
    exact ⟨hcan t ht,(hclosed t ht).2.1,(hactual t ht).1,(hactual t ht).2.trans (min_le_left _ _),
      hLSfinal,henergy,hnoise,(hclosed t ht).2.2⟩

end GramCov.FrozenTracking
