import Paper.SourceB3ScoreProbability
import Paper.SourceConditionalCapture
import Paper.SourceScoreTailThreshold
set_option autoImplicit false
set_option maxHeartbeats 14000000
open Matrix MeasureTheory ProbabilityTheory Polynomial
open GramCov.RLS GramCov.LocalEnergy GramCov.FrozenTracking Paper002.Moment
open scoped BigOperators MatrixOrder
namespace GramCov.Nonexit

theorem source_actual_local_capture_probability (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (Smap : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : Mat m) (hbij : Function.Bijective (GramCov.FrozenDerivative.actualParameterMap p (q+1) m k Ac Bc Smap W))
    (hmin : ∀z : ℂ,‖z‖≤1→((Paper002.Moment.BurstWindow.impulseInputPolynomial p q truth).map Complex.ofRealHom).eval z≠0)
    (Y c0 c1 C1 s Cs δ : ℝ) (hY : 0≤Y) (hc1 : 0<c1) (hc01 : c0≤c1) (hC1 : 0≤C1)
    (hs : 2<s) (hCs : 0≤Cs) (hδ : 0<δ) (η ζ : ℝ) (hζ : 0<ζ) :
    ∃Lstar : ℝ,1≤Lstar ∧ ∀{Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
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
      (∀ᵐω∂μ,ω∈G→ω∈Entry→∀N : ℕ,(∀j<N,good j ω)→∀x : Vec (m+(k+1)), c1*(x ⬝ᵥ(B N ω*ᵥx))≤x ⬝ᵥ(M N ω*ᵥx) ∧ x ⬝ᵥ(M N ω*ᵥx)≤C1*(x ⬝ᵥ(B N ω*ᵥx)))→
      (∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)→
      (∀j,Paper002.positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal Cs)→
      (∀ω∈Entry,Lstar≤L ω)→(∀ω∈Entry,Real.log (H ω/L ω)/L ω≤1)→
      (∀ᵐω∂μ,ω∈Entry→1-η≤μ[G.indicator (fun _=>(1:ℝ))|F 0] ω)→
      MeasurableSet {ω|∀N : ℕ,‖WithLp.toLp 2 (e N ω)‖<δ} ∧
      (∀ᵐω∂μ,ω∈Entry→1-η-ζ≤μ[{ω|∀N : ℕ,‖WithLp.toLp 2 (e N ω)‖<δ}.indicator (fun _=>(1:ℝ))|F 0] ω) := by
  classical
  obtain ⟨Q,hQ,hscore⟩:=source_actual_nonexit_b3_score_probability p q m k truth Ac Bc Smap W hbij hmin Y c0 c1 C1 s Cs δ hY hc1 hc01 hC1 hs hCs hδ
  obtain ⟨Lstar,hLstar,hSmall⟩:=original_entry_score_tail_threshold s Q C1 ζ hs hQ.le hC1 hζ
  refine ⟨Lstar,hLstar,?_⟩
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
  let Bad : Set Ω:={ω|∃N : ℕ,¬good N ω}
  let Capture : Set Ω:={ω|∀N : ℕ,‖WithLp.toLp 2 (e N ω)‖<δ}
  intro hprior hentry hcompare hmean hhigh hLL hlog hPG
  have hs:=hscore μ F Entry hE s₀ hs₀ r w hr hrb hw hI L H hLm hHm hL hH G hG hprior hentry hcompare hmean hhigh
  change MeasurableSet Bad ∧ (∀ᵐω∂μ,ω∈Entry→μ[((G∩Entry)∩Bad).indicator (fun _=>(1:ℝ))|F 0] ω≤
    Q*C1^(s/2)*((L ω)^(1-s/2)+(1+Real.log (1+H ω/L ω))*(L ω)^(-(s/2)))) at hs
  have hTail : ∀ᵐω∂μ,ω∈Entry→μ[((G∩Entry)∩Bad).indicator (fun _=>(1:ℝ))|F 0] ω≤ζ:=by
    filter_upwards [hs.2] with ω hh
    intro he
    exact (hh he).trans (hSmall (L ω) (H ω) (hLL ω he) (hH ω he) (hlog ω he))
  have hP:=conditional_nonexit_from_entry_score_bound μ (F 0) (F.le 0) Entry G Bad hE hG hs.1 η (fun _=>ζ) hPG hTail
  have heN (N : ℕ) : Measurable (e N):=(@coordinate_vector_measurable Ω (F N) _ _ _ (source_coordinate_error_adapted F p q m k truth Ac Bc Smap W hbij s₀ hs₀ r w hr hw N)).mono (F.le N) le_rfl
  have hCap : MeasurableSet Capture:=by
    change MeasurableSet {ω|∀N : ℕ,‖WithLp.toLp 2 (e N ω)‖<δ}
    rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro N
    exact measurableSet_lt (euclidean_norm_measurable (e N) (heN N)) measurable_const
  have hincl : Badᶜ⊆Capture:=by
    intro ω hω N
    have hn : good N ω:=by
      by_contra hh
      exact hω ⟨N,hh⟩
    exact hn.1
  have hmono:=condExp_mono (m:=F 0) ((integrable_const (μ:=μ) (1:ℝ)).indicator hs.1.compl)
    ((integrable_const (μ:=μ) (1:ℝ)).indicator hCap)
    (ae_of_all μ (fun ω=>by
      by_cases hb:ω∈Badᶜ
      · simp only [Set.indicator_of_mem hb,Set.indicator_of_mem (hincl hb),le_refl]
      · simp only [Set.indicator_of_notMem hb]
        exact Set.indicator_nonneg (fun _ _=>zero_le_one) _))
  refine ⟨hCap,?_⟩
  filter_upwards [hP,hmono] with ω hp hm
  intro he
  exact (hp he).trans hm

end GramCov.Nonexit
