import Paper.SourceEntryMartingale

set_option autoImplicit false
set_option maxHeartbeats 9000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
  MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal ProbabilityTheory Classical

/-- The actual two cross series are localized to the original initially measurable entry event; no inverse or prior bound is imposed outside that event. -/
theorem source_actual_cross_on_entry {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (hmin : ∀z : ℂ,‖z‖≤1→((Paper002.Moment.BurstWindow.impulseInputPolynomial p q truth).map Complex.ofRealHom).eval z≠0)
    (Ac Bc : ℝ[X]) (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (F : GramCov.RLS.Mat m) (c : Vec m) (hc : ∀i,Summable (fun j=>|((F^j)*ᵥc) i|))
    (Y : ℝ) (hY : 0≤Y) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let E:=strongEmbedding m (k+1)
    ∃Q : ℝ,0≤Q ∧ ∀(ℱ : Filtration ℕ mΩ)
    (Entry : Set Ω) (hEntry : MeasurableSet[ℱ 0] Entry)
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[ℱ 0] s₀) (hS : ∀ω∈Entry,(s₀ ω).1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[ℱ 0] (r j)) (hrY : ∀j ω,|r j ω|≤Y)
    (hw : ∀j,Measurable[ℱ (j+1)] (w j)) (hmean : ∀j,μ[w j|ℱ j]=ᵐ[μ]fun _=>0)
    (v : ℝ) (hv : 0<v) (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|ℱ j]=ᵐ[μ]fun _=>v)
    (L H D : Ω→ℝ) (hLm : Measurable[ℱ 0] L) (hHm : Measurable[ℱ 0] H) (hDm : Measurable[ℱ 0] D)
    (Cstop K c0 δ : ℝ) (hCstop : 0≤Cstop) (hK : 0≤K) (hc0 : 0<c0)
    (hL : ∀ω,1≤L ω) (hH : ∀ω,L ω≤H ω) (hD : ∀ω,0≤D ω) (hDL : ∀ω,D ω≤L ω),
    let M0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
    let run:=fun t ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) t
    let M:=fun t ω=>Γᵀ*(run t ω).1.2*Γ
    let ee:=fun t ω=>canonicalError p q m k truth (run t ω).1.1 Ac Bc S W hbij
    let e:=fun t ω=>coordinateVector (ee t ω)
    let β:=fun t ω=>Eᵀ*ᵥe t ω
    let rr:=fun t ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 t) (r t ω)
    let Rraw:=fun t ω=>Eᵀ*(GramCov.initialReferenceEnvelope (M0 ω) (E*Eᵀ) (fun j=>rr j ω) t)⁻¹
    let R:=fun t ω=>if ω∈Entry then Rraw t ω else 0
    let BB:=fun t ω=>referenceEnvelope (M0 ω) (E*Eᵀ) (fun j=>rr j ω) (H ω) t
    let keepraw:=sourceAdmissible ee (fun t ω=>Paper002.closedGain p q (run t ω)) BB M D H δ c0 Cstop
    let keep:=fun t ω=>ω∈Entry ∧ keepraw t ω
    let CC:=fun t ω=>GramCov.referenceCross (fun j : Fin t=>linearNoiseRun F c w j.val ω) (fun j=>rr j.val ω)
    let u:=fun t ω=>‖WithLp.toLp 2 ((R t ω*E)*ᵥ(CC t ω*ᵥe t ω))‖^2+
      ‖WithLp.toLp 2 (R t ω*ᵥ((CC t ω)ᵀ*ᵥβ t ω))‖^2
    let f:=fun t=>{ω|keep t ω}.indicator (u t)
    let X:=fun ω=>∑'t,f t ω
    let κ:=v*∑i,(∑'j,|((F^j)*ᵥc) i|)^2
    (∀ω∈Entry,∀x,L ω*coordinateSquare x≤x ⬝ᵥ(M0 ω*ᵥx))→
    (∀t ω,ω∈Entry→‖euclideanOperator (Rraw t ω)‖≤K/(L ω+t))→
    (∀ᵐω∂μ,Summable (fun t=>f t ω)) ∧ Integrable X μ ∧ (0≤ᵐ[μ]X) ∧
    (μ[X|ℱ 0]≤ᵐ[μ]fun ω=>2*(Cstop/c0)*(κ*K^2*((m+(k+1):ℕ):ℝ)+κ*K^2*Q^2)*(D ω+1)/L ω) ∧
    (∀ᵐω∂μ,∀N : ℕ,(∀t<N,keep t ω)→(∑t∈Finset.range N,u t ω)≤X ω) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let E:=strongEmbedding m (k+1)
  obtain ⟨Cr,hCr,href⟩:=actual_true_reference_uniform p q truth hmin
  let Q:=‖euclideanOperator Γᵀ‖*Cr*Y
  have hQ : 0≤Q:=mul_nonneg (mul_nonneg (norm_nonneg _) hCr) hY
  refine ⟨Q,hQ,?_⟩
  intro ℱ Entry hEntry s₀ hs hS r w hr hrY hw hmean v hv hvar L H D hLm hHm hDm Cstop K c0 δ hCstop hK hc0 hL hH hD hDL
  let M0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
  let run:=fun t ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) t
  let M:=fun t ω=>Γᵀ*(run t ω).1.2*Γ
  let ee:=fun t ω=>canonicalError p q m k truth (run t ω).1.1 Ac Bc S W hbij
  let e:=fun t ω=>coordinateVector (ee t ω)
  let β:=fun t ω=>Eᵀ*ᵥe t ω
  let rr:=fun t ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 t) (r t ω)
  let Rraw:=fun t ω=>Eᵀ*(GramCov.initialReferenceEnvelope (M0 ω) (E*Eᵀ) (fun j=>rr j ω) t)⁻¹
  let R:=fun t ω=>if ω∈Entry then Rraw t ω else 0
  let BB:=fun t ω=>referenceEnvelope (M0 ω) (E*Eᵀ) (fun j=>rr j ω) (H ω) t
  let keepraw:=sourceAdmissible ee (fun t ω=>Paper002.closedGain p q (run t ω)) BB M D H δ c0 Cstop
  let keep:=fun t ω=>ω∈Entry ∧ keepraw t ω
  let CC:=fun t ω=>GramCov.referenceCross (fun j : Fin t=>linearNoiseRun F c w j.val ω) (fun j=>rr j.val ω)
  let u:=fun t ω=>‖WithLp.toLp 2 ((R t ω*E)*ᵥ(CC t ω*ᵥe t ω))‖^2+
    ‖WithLp.toLp 2 (R t ω*ᵥ((CC t ω)ᵀ*ᵥβ t ω))‖^2
  let f:=fun t=>{ω|keep t ω}.indicator (u t)
  intro hprior hRentry
  have hR (t : ℕ) (ω : Ω) : ‖euclideanOperator (R t ω)‖≤K/(L ω+t):=by
    by_cases hω : ω∈Entry
    · simpa only [R,if_pos hω] using hRentry t ω hω
    · have hz : euclideanOperator (0:Matrix (Fin m) (Fin (m+(k+1))) ℝ)=0:=by
        ext x i
        change ((0:Matrix (Fin m) (Fin (m+(k+1))) ℝ)*ᵥWithLp.ofLp x) i=0
        simp
      simp only [R,if_neg hω,hz,norm_zero]
      exact div_nonneg hK (by have hn : 0≤(t:ℝ):=Nat.cast_nonneg t;linarith [hL ω])
  have hM0m : Measurable[ℱ 0] M0:=@fixed_congruence_measurable Ω (ℱ 0) _ _ Γ _ hs.fst.snd
  have hrrm (j : ℕ) : Measurable[ℱ 0] (rr j):=@source_true_reference_initial_measurable Ω (ℱ 0) p q _ truth Γ r hr j
  have hrrQ (j : ℕ) (ω : Ω) : ‖WithLp.toLp 2 (rr j ω)‖≤Q:=by
    have hh:=(euclideanOperator Γᵀ).le_opNorm
      (WithLp.toLp 2 (Paper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)))
    rw [euclidean_operator_apply] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (href (fun i=>r i ω) Y hY (fun i=>hrY i ω) j)
      (norm_nonneg _)).trans_eq (by dsimp only [Q];ring))
  have hRm (t : ℕ) (i : Fin m) (j : Fin (m+(k+1))) : Measurable[ℱ 0] (fun ω=>R t ω i j):=
    by
      have hh:=source_actual_reference_inverse_measurable ℱ p q m k truth Ac Bc S W s₀ hs r hr t i j
      have he : (fun ω=>R t ω i j)=Entry.piecewise (fun ω=>Rraw t ω i j) (fun _=>0):=by
        funext ω
        by_cases hω : ω∈Entry <;> simp [R,Set.piecewise,hω]
      rw [he]
      exact hh.piecewise hEntry measurable_const
  have hRs (t : ℕ) (ω : Ω) (x : Vec (m+(k+1))) : ‖WithLp.toLp 2 (R t ω*ᵥx)‖^2≤
      K^2/(L ω+t)^2*‖WithLp.toLp 2 x‖^2:=
    operator_action_square (R t ω) K (L ω+t) hK
      (by have hn : 0≤(t:ℝ):=Nat.cast_nonneg t;linarith [hL ω]) (hR t ω) x
  have hPs (t : ℕ) (ω : Ω) (x : Vec m) : ‖WithLp.toLp 2 ((R t ω*E)*ᵥx)‖^2≤
      K^2/(L ω+t)^2*‖WithLp.toLp 2 x‖^2:=by
    have hh:=hRs t ω (E*ᵥx)
    rw [GramCov.AuxiliaryDrift.embedding_preserves_square E (strong_embedding_isometry m (k+1))] at hh
    simpa only [←Matrix.mulVec_mulVec] using hh
  have heem (j : ℕ) : Measurable[ℱ j] (ee j):=source_coordinate_error_adapted ℱ p q m k truth Ac Bc S W hbij s₀ hs r w hr hw j
  have hMm (j : ℕ) : Measurable[ℱ j] (M j):=@fixed_congruence_measurable Ω (ℱ j) _ _ Γ _
    (source_closed_run_adapted ℱ p q truth s₀ hs r w hr hw j).fst.snd
  have hBm (j : ℕ) : Measurable[ℱ j] (BB j):=
    (@GramCov.LocalEnergy.reference_envelope_measurable Ω (ℱ 0) _ M0 (E*Eᵀ) rr H hM0m hrrm hHm j).mono
      (ℱ.mono (Nat.zero_le j)) le_rfl
  have hgainm (j : ℕ) : Measurable[ℱ j] (fun ω=>Paper002.closedGain p q (run j ω)):=
    (measurable_pi_apply (Fin.natAdd p 0)).comp (source_closed_run_adapted ℱ p q truth s₀ hs r w hr hw j).fst.fst
  have hkeep (j : ℕ) : MeasurableSet {ω|keep j ω}:=
    by
      have hb : MeasurableSet {ω|keepraw j ω}:=(ℱ.le j) _ (source_admissible_measurable ℱ ee _ BB M D H δ c0 Cstop heem hgainm hBm hMm hDm hHm j)
      exact ((ℱ.le 0) _ hEntry).inter hb
  have henergies (t : ℕ) (ω : Ω) (ht : keep t ω) :=
    source_actual_stopped_cross_energy p q m k truth Ac Bc S W hbij (s₀ ω) (hS ω ht.1)
      (fun i=>r i ω) (fun i=>w i ω) (L ω) (H ω) (D ω) Cstop c0 (hL ω) (hH ω) (hDL ω)
      hCstop hc0 t (hprior ω ht.1) ht.2.2.2.1 ht.2.2.2.2
  have hzm (t : ℕ) : Measurable (fun ω=>linearNoiseRun F c w t ω):=by
    apply measurable_pi_lambda
    intro i
    simp only [linear_noise_prefix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.measurable_sum _ (fun j hj=>((hw j).mono (ℱ.le (j+1)) le_rfl).mul_const _)
  have hCm (t : ℕ) (i : Fin m) (j : Fin (m+(k+1))) : Measurable (fun ω=>CC t ω i j):=by
    simp only [CC,GramCov.referenceCross,Matrix.sum_apply,Matrix.vecMulVec_apply]
    exact Finset.measurable_sum _ (fun a ha=>((measurable_pi_apply i).comp (hzm a.val)).mul
      ((measurable_pi_apply j).comp ((hrrm a.val).mono (ℱ.le 0) le_rfl)))
  have hem (t : ℕ) : Measurable (e t):=(@coordinate_vector_measurable Ω (ℱ t) _ _ (ee t) (heem t)).mono (ℱ.le t) le_rfl
  have hβm (t : ℕ) : Measurable (β t):=fixed_matrix_mulVec_measurable Eᵀ (e t) (hem t)
  have hPam (t : ℕ) (i j : Fin m) : Measurable (fun ω=>(R t ω*E) i j):=by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ (fun l hl=>((hRm t i l).mono (ℱ.le 0) le_rfl).mul_const _)
  have hu (t : ℕ) : AEStronglyMeasurable (u t) μ:=by
    have hl:=source_rectangular_action_measurable (fun ω=>R t ω*E) (hPam t)
      (fun ω=>CC t ω*ᵥe t ω) (source_rectangular_action_measurable (CC t) (hCm t) (e t) (hem t))
    have hr:=source_rectangular_action_measurable (R t)
      (fun i j=>(hRm t i j).mono (ℱ.le 0) le_rfl)
      (fun ω=>(CC t ω)ᵀ*ᵥβ t ω) (source_rectangular_action_measurable (fun ω=>(CC t ω)ᵀ)
        (fun i j=>hCm t j i) (β t) (hβm t))
    exact (((euclidean_norm_measurable _ hl).pow_const 2).add
      ((euclidean_norm_measurable _ hr).pow_const 2)).stronglyMeasurable.aestronglyMeasurable
  have hh:=actual_reference_cross_series_complete μ ℱ w v hv (fun j=>(hw j).stronglyMeasurable) hmean hvar
    F c hc rr (fun j i=>((measurable_pi_apply i).comp (hrrm j)).stronglyMeasurable)
    Q K (Cstop/c0) 1 hQ hK (div_nonneg hCstop hc0.le) zero_le_one hrrQ L H D hL hH hD
    (fun ω=>by simpa only [one_mul] using hDL ω) hLm hHm hDm R (fun t ω=>R t ω*E)
    (fun t i j=>(hRm t i j).stronglyMeasurable) hRs hPs e β keep hkeep
    (fun t ω ht=>(henergies t ω ht).1) (fun t ω ht=>(henergies t ω ht).2) hu
  dsimp only at hh
  refine ⟨hh.1,hh.2.1,ae_of_all μ (fun ω=>tsum_nonneg (fun t=>Set.indicator_nonneg
    (fun _ _=>add_nonneg (sq_nonneg _) (sq_nonneg _)) ω)),?_,?_⟩
  · convert hh.2.2 using 1 <;> funext ω <;> ring
  · filter_upwards [hh.1] with ω hsum
    intro N hbefore
    have hs:=hsum.sum_le_tsum (Finset.range N) (fun t ht=>Set.indicator_nonneg
      (fun _ _=>add_nonneg (sq_nonneg _) (sq_nonneg _)) ω)
    calc
      _=∑t∈Finset.range N,f t ω:=by
        apply Finset.sum_congr rfl
        intro t ht
        exact (Set.indicator_of_mem (show ω∈{ω|keep t ω} from hbefore t (Finset.mem_range.mp ht)) (u t)).symm
      _≤_:=hs


end GramCov.RecordMeasure
