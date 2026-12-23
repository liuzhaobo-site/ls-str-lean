import Paper.SourceNonexitAEEntryScore
import Paper.SourceQuadraticComparison
set_option autoImplicit false
set_option maxHeartbeats 12000000
open Matrix MeasureTheory ProbabilityTheory Polynomial
open GramCov.RLS GramCov.LocalEnergy GramCov.FrozenTracking Paper002.Moment
open scoped BigOperators MatrixOrder
namespace GramCov.Nonexit

theorem source_actual_nonexit_b3_score_probability (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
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
      (∀ᵐω∂μ,ω∈G→ω∈Entry→∀N : ℕ,(∀j<N,good j ω)→∀x : Vec (m+(k+1)), c1*(x ⬝ᵥ(B N ω*ᵥx))≤x ⬝ᵥ(M N ω*ᵥx) ∧ x ⬝ᵥ(M N ω*ᵥx)≤C1*(x ⬝ᵥ(B N ω*ᵥx)))→
      (∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)→
      (∀j,Paper002.positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal Cs)→
      MeasurableSet {ω|∃N : ℕ,¬good N ω} ∧
      (∀ᵐω∂μ,ω∈Entry→μ[((G∩Entry)∩{ω|∃N : ℕ,¬good N ω}).indicator (fun _=>(1:ℝ))|F 0] ω≤
        Q*C1^(s/2)*((L ω)^(1-s/2)+(1+Real.log (1+H ω/L ω))*(L ω)^(-(s/2)))) := by
  obtain ⟨Q,hQ,hscore⟩:=source_actual_nonexit_ae_entry_score_probability p q m k truth Ac Bc Smap W hbij hmin Y c0 c1 C1 s Cs δ hY hc1 hc01 hC1 hs hCs hδ
  refine ⟨Q,hQ,?_⟩
  intro Ω mΩ μ inst F Entry hE s₀ hs₀ r w hr hrb hw hI L H hLm hHm hL hH G hG
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc Smap W
  let run:=fun n ω=>Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
  let M:=fun n ω=>Γᵀ*(run n ω).1.2*Γ
  let rr:=fun n ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun j=>r j ω) 0 n) (r n ω)
  let E:=strongEmbedding m (k+1)
  let P:=E*Eᵀ
  let B:=fun n ω=>referenceEnvelope (Γᵀ*(s₀ ω).1.2*Γ) P (fun j=>rr j ω) (H ω) n
  intro hprior hentry hcompare hmean hhigh
  have hPs : Pᵀ=P:=by simp only [P,Matrix.transpose_mul,Matrix.transpose_transpose]
  have hPi : P*P=P:=by
    change (E*Eᵀ)*(E*Eᵀ)=E*Eᵀ
    rw [Matrix.mul_assoc,←Matrix.mul_assoc Eᵀ E Eᵀ,strong_embedding_isometry,Matrix.one_mul]
  have hA (ω : Ω) (he : ω∈Entry) : (Γᵀ*(s₀ ω).1.2*Γ).PosDef:=rectangular_congruence_positive Γ (s₀ ω).1.2 (hI ω he) (source_coordinate_bijective p q m k Ac Bc Smap W hbij).1
  have hB (N : ℕ) (ω : Ω) (he : ω∈Entry) : (B N ω).PosDef:=reference_envelope_positive _ P (hA ω he) hPs hPi _ (H ω) (zero_lt_one.trans_le ((hL ω he).trans (hH ω he))) N
  have hM (N : ℕ) (ω : Ω) (he : ω∈Entry) : (M N ω).PosDef:=source_closed_coordinate_positive p q m k truth Ac Bc Smap W hbij (s₀ ω) (hI ω he) (fun j=>r j ω) (fun j=>w j ω) N
  apply hscore μ F Entry hE s₀ hs₀ r w hr hrb hw hI L H hLm hHm hL hH G hG hprior hentry ?_ hmean hhigh
  filter_upwards [hcompare] with ω hc
  intro hg he N hpast
  exact positive_quadratic_comparison_order (B N ω) (M N ω) (hB N ω he).posSemidef (hM N ω he).posSemidef c1 C1 hc1.le hC1 (hc hg he N hpast)

end GramCov.Nonexit
