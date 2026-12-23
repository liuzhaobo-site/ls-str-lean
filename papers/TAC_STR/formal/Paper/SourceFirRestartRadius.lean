import Paper.SourceFirRandomInformationRadius
import Paper.SourceRestartModel
set_option autoImplicit false
set_option maxHeartbeats 9000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open Paper002.Moment.FirStoppedScore
open scoped BigOperators ENNReal ProbabilityTheory Classical
namespace GramCov.FirCooling
universe u

theorem source_fir_restart_nonexit_radius {q : ℕ} (b : Vec (q+1))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0) (D : FirFilterData b hB) :
    ∃δ : ℝ,0<δ ∧ δ≤D.radius ∧ ∀M Y s Ks : ℝ,0≤M→0≤Y→2<s→s<3→0≤Ks→
      ∃C Lstar : ℝ,0≤C ∧ 0<Lstar ∧
      ∀{Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
      (s₀ : Ω→Paper002.ClosedState 0 q) (hs : Measurable[F 0] s₀) (hI : ∀ω,(s₀ ω).1.2.PosDef)
      (r w : ℕ→Ω→ℝ),
      (∀j,Measurable[F 0] (r j))→(∀j,Measurable[F (j+1)] (w j))→(∀j ω,|r j ω|≤Y)→
      (∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)→
      (∀j,positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal Ks)→
      ∀N : ℕ,∀(E : Set Ω),MeasurableSet[F N] E→∀(L : Ω→ℝ),Measurable[F N] L→
      let truth:=Fin.append (fun i : Fin 0=>Fin.elim0 i) b
      let run:=fun n ω=>Paper002.closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
      (∀ω∈E,Lstar≤L ω)→
      (∀ω∈E,∀x : Vec (q+1),L ω*coordinateSquare x≤x ⬝ᵥ(firActualInformation q (run N ω)*ᵥx))→
      (∀ω∈E,∀i : Fin q,|(run N ω).2.2 i|≤M)→
      (∀ω∈E,(firActualParameter q (run N ω)-b) ⬝ᵥ
        (firActualInformation q (run N ω)*ᵥ(firActualParameter q (run N ω)-b))≤L ω*δ^2/32)→
      ∀ᵐω∂μ,ω∈E→μ[({v | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal
        (‖WithLp.toLp 2 (firActualParameter q (run (N+n) v)-b)‖)}).indicator (fun _=>(1:ℝ))|F N] ω≤C*(L ω)^(-(s-2)/4) := by
  classical
  obtain ⟨δ,hδ,hδD,hAll⟩:=source_fir_nonexit_random_information_radius.{u} b hB D
  refine ⟨δ,hδ,hδD,?_⟩
  intro M Y s Ks hM hY hs hs3 hKs
  obtain ⟨C,Lstar,hC,hLstar,hApply⟩:=hAll M Y s Ks hM hY hs hs3 hKs
  refine ⟨C,Lstar,hC,hLstar,?_⟩
  intro Ω mΩ μ inst F s₀ hsm hI r w hr hw hrb hmean hhigh N E hE L hLm
  dsimp only
  let truth:=Fin.append (fun i : Fin 0=>Fin.elim0 i) b
  let run:=fun n ω=>Paper002.closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
  intro hLarge hprior hhist henergy
  have hsmN:=GramCov.Restart.source_restart_initial_adapted F 0 q truth s₀ hsm r w hr hw N
  have hrN (j : ℕ) : Measurable[GramCov.shiftedFiltration F N 0] (r (N+j)):=by
    simpa only [GramCov.shiftedFiltration,Nat.add_zero] using (hr (N+j)).mono (F.mono (Nat.zero_le N)) le_rfl
  have hwN (j : ℕ) : Measurable[GramCov.shiftedFiltration F N (j+1)] (w (N+j)):=by
    simpa only [GramCov.shiftedFiltration,Nat.add_assoc] using hw (N+j)
  have hp:=hApply μ (GramCov.shiftedFiltration F N) E (by simpa only [GramCov.shiftedFiltration,Nat.add_zero] using hE)
    (run N) hsmN (fun j=>r (N+j)) (fun j=>w (N+j)) L hrN hwN (fun j ω=>hrb (N+j) ω)
    (by simpa only [GramCov.shiftedFiltration,Nat.add_zero] using hLm) hLarge
    (fun ω he=>Paper002.closed_information_positive 0 q truth (s₀ ω) (hI ω) (fun j=>r j ω) (fun j=>w j ω) N)
    hprior hhist henergy (fun j=>hmean (N+j)) (fun j=>hhigh (N+j))
  simpa only [GramCov.shiftedFiltration,Nat.add_zero,run,truth,GramCov.Restart.source_closed_run_restart] using hp
end GramCov.FirCooling
