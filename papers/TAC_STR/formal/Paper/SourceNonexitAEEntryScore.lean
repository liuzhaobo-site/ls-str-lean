import Paper.SourceComparisonEvent
set_option autoImplicit false
set_option maxHeartbeats 14000000
open Matrix MeasureTheory ProbabilityTheory Polynomial
open GramCov.RLS GramCov.LocalEnergy GramCov.FrozenTracking Paper002.Moment
open scoped BigOperators MatrixOrder
namespace GramCov.Nonexit

theorem source_actual_nonexit_ae_entry_score_probability (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (Smap : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : Mat m) (hbij : Function.Bijective (GramCov.FrozenDerivative.actualParameterMap p (q+1) m k Ac Bc Smap W))
    (hmin : ∀z : ℂ,‖z‖≤1→((Paper002.Moment.BurstWindow.impulseInputPolynomial p q truth).map Complex.ofRealHom).eval z≠0)
    (Y c0 c1 C1 s Cs δ : ℝ) (hY : 0≤Y) (hc1 : 0<c1) (hc01 : c0≤c1) (hC1 : 0≤C1)
    (hs : 2<s) (hCs : 0≤Cs) (hδ : 0<δ) :
    ∃Q : ℝ,0<Q ∧ ∀{Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (F : Filtration ℕ mΩ) (Entry : Set Ω) (_hE : MeasurableSet[F 0] Entry) (s₀ : Ω→Paper002.ClosedState p q) (_hs₀ : Measurable[F 0] s₀)
      (r w : ℕ→Ω→ℝ) (_hr : ∀j,Measurable[F 0] (r j)) (_hrb : ∀j ω,ω∈Entry→|r j ω|≤Y)
      (_hw : ∀j,Measurable[F (j+1)] (w j)) (_hI : ∀ω∈Entry,(s₀ ω).1.2.PosDef)
      (L H : Ω→ℝ) (_hLm : Measurable[F 0] L) (_hHm : Measurable[F 0] H)
      (_hL : ∀ω∈Entry,1≤L ω) (_hH : ∀ω∈Entry,L ω≤H ω) (G : Set Ω) (_hG : MeasurableSet G),
      let Γ:=sourceCoordinateMatrix p q m k Ac Bc Smap W
      let run:=fun n ω=>Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
      let e:=fun n ω=>GramCov.FrozenTracking.coordinateVector (GramCov.FrozenTracking.canonicalError p q m k truth (run n ω).1.1 Ac Bc Smap W hbij)
      let M:=fun n ω=>Γᵀ*(run n ω).1.2*Γ
      let rr:=fun n ω=>Γᵀ*ᵥPaper002.closedPhi p q (GramCov.FrozenTracking.fixedStateRun p q truth truth (fun j=>r j ω) 0 n) (r n ω)
      let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
      let B:=fun n ω=>referenceEnvelope (Γᵀ*(s₀ ω).1.2*Γ) P (fun j=>rr j ω) (H ω) n
      let good:=fun n ω=>‖WithLp.toLp 2 (e n ω)‖<δ ∧ ∀x : Vec (m+(k+1)),c0*(x ⬝ᵥ(B n ω*ᵥx))≤x ⬝ᵥ(M n ω*ᵥx)
      (∀ω∈Entry,∀x,L ω*Paper002.coordinateSquare x≤x ⬝ᵥ((Γᵀ*(s₀ ω).1.2*Γ)*ᵥx))→
      (∀ω∈Entry,Paper002.energy (s₀ ω).1.2 ((s₀ ω).1.1-truth)/L ω≤δ^2/16)→
      (∀ᵐω∂μ,ω∈G→ω∈Entry→∀N : ℕ,(∀j<N,good j ω)→c1 • B N ω≤M N ω ∧ M N ω≤C1 • B N ω)→
      (∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)→
      (∀j,Paper002.positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal Cs)→
      MeasurableSet {ω|∃N : ℕ,¬good N ω} ∧
      (∀ᵐω∂μ,ω∈Entry→μ[((G∩Entry)∩{ω|∃N : ℕ,¬good N ω}).indicator (fun _=>(1:ℝ))|F 0] ω≤
        Q*C1^(s/2)*((L ω)^(1-s/2)+(1+Real.log (1+H ω/L ω))*(L ω)^(-(s/2)))) := by
  classical
  obtain ⟨Q,hQ,hscore⟩:=source_actual_nonexit_entry_score_probability p q m k truth Ac Bc Smap W hbij hmin Y c0 c1 C1 s Cs δ hY hc1 hc01 hC1 hs hCs hδ
  refine ⟨Q,hQ,?_⟩
  intro Ω mΩ μ inst F Entry hE s₀ hs₀ r w hr hrb hw hI L H hLm hHm hL hH G hG
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc Smap W
  let run:=fun n ω=>Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
  let e:=fun n ω=>coordinateVector (canonicalError p q m k truth (run n ω).1.1 Ac Bc Smap W hbij)
  let M:=fun n ω=>Γᵀ*(run n ω).1.2*Γ
  let rr:=fun n ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun j=>r j ω) 0 n) (r n ω)
  let E:=strongEmbedding m (k+1)
  let B:=fun n ω=>referenceEnvelope (Γᵀ*(s₀ ω).1.2*Γ) (E*Eᵀ) (fun j=>rr j ω) (H ω) n
  let good:=fun n ω=>‖WithLp.toLp 2 (e n ω)‖<δ ∧ ∀x : Vec (m+(k+1)),c0*(x ⬝ᵥ(B n ω*ᵥx))≤x ⬝ᵥ(M n ω*ᵥx)
  let C : Set Ω:={ω|∀N : ℕ,(∀j<N,good j ω)→c1 • B N ω≤M N ω ∧ M N ω≤C1 • B N ω}
  let Bad : Set Ω:={ω|∃N : ℕ,¬good N ω}
  intro hprior hentry hcompare hmean hhigh
  have hsN (N : ℕ) : Measurable (run N):=(source_closed_run_adapted F p q truth s₀ hs₀ r w hr hw N).mono (F.le N) le_rfl
  have heN (N : ℕ) : Measurable (e N):=(@coordinate_vector_measurable Ω (F N) _ _ _ (source_coordinate_error_adapted F p q m k truth Ac Bc Smap W hbij s₀ hs₀ r w hr hw N)).mono (F.le N) le_rfl
  have hMN (N : ℕ) : Measurable (M N):=fixed_congruence_measurable Γ _ (hsN N).fst.snd
  have hA:=fixed_congruence_measurable Γ (fun ω=>(s₀ ω).1.2) (hs₀.mono (F.le 0) le_rfl).fst.snd
  have hrr (N : ℕ) : Measurable (rr N):=source_true_reference_initial_measurable p q (m+(k+1)) truth Γ r (fun j=>(hr j).mono (F.le 0) le_rfl) N
  have hBN (N : ℕ) : Measurable (B N):=reference_envelope_measurable _ (E*Eᵀ) _ H hA hrr (hHm.mono (F.le 0) le_rfl) N
  have hC:MeasurableSet C:=actual_prefix_comparison_event_measurable e B M heN hBN hMN δ c0 c1 C1
  have hc:=hscore μ F Entry hE s₀ hs₀ r w hr hrb hw hI L H hLm hHm hL hH (G∩C) (hG.inter hC) hprior hentry
    (fun ω hω _ N hpast=>hω.2 N hpast) hmean hhigh
  dsimp only at hc
  change MeasurableSet Bad ∧ (∀ᵐω∂μ,ω∈Entry→μ[(((G∩C)∩Entry)∩Bad).indicator (fun _=>(1:ℝ))|F 0] ω≤
    Q*C1^(s/2)*((L ω)^(1-s/2)+(1+Real.log (1+H ω/L ω))*(L ω)^(-(s/2)))) at hc
  have hevent : ((G∩Entry)∩Bad).indicator (fun _=>(1:ℝ))=ᵐ[μ](((G∩C)∩Entry)∩Bad).indicator (fun _=>(1:ℝ)):=by
    filter_upwards [hcompare] with ω hh
    by_cases hg:ω∈G
    · by_cases he:ω∈Entry
      · have hhC:ω∈C:=hh hg he
        by_cases hb:ω∈Bad <;> simp [hg,he,hhC,hb]
      · simp [he]
    · simp [hg]
  have hce:=condExp_congr_ae hevent (m:=F 0)
  refine ⟨hc.1,?_⟩
  filter_upwards [hce,hc.2] with ω hce htail
  intro he
  rw [hce]
  exact htail he

end GramCov.Nonexit
