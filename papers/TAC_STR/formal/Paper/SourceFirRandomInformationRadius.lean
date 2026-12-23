import Paper.SourceFirEntryRadius
import Mathlib.MeasureTheory.Function.Floor
set_option autoImplicit false
set_option maxHeartbeats 9000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open Paper002.Moment.FirStoppedScore
open scoped BigOperators ENNReal ProbabilityTheory Classical
namespace GramCov.FirCooling
universe u

theorem source_fir_nonexit_random_information_radius {q : ℕ} (b : Vec (q+1))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0) (D : FirFilterData b hB) :
    ∃δ : ℝ,0<δ ∧ δ≤D.radius ∧ ∀M Y s Ks : ℝ,0≤M→0≤Y→2<s→s<3→0≤Ks→
      ∃C Lstar : ℝ,0≤C ∧ 0<Lstar ∧
      ∀{Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
      (E : Set Ω) (hE : MeasurableSet[F 0] E) (s₀ : Ω→Paper002.ClosedState 0 q) (hs : Measurable[F 0] s₀)
      (r w : ℕ→Ω→ℝ) (L : Ω→ℝ),
      (∀j,Measurable[F 0] (r j))→(∀j,Measurable[F (j+1)] (w j))→(∀j ω,|r j ω|≤Y)→
      Measurable[F 0] L→(∀ω∈E,Lstar≤L ω)→
      (∀ω∈E,(s₀ ω).1.2.PosDef)→
      (∀ω∈E,∀x : Vec (q+1),L ω*coordinateSquare x≤x ⬝ᵥ(firActualInformation q (s₀ ω)*ᵥx))→
      (∀ω∈E,∀i : Fin q,|(s₀ ω).2.2 i|≤M)→
      (∀ω∈E,(firActualParameter q (s₀ ω)-b) ⬝ᵥ
        (firActualInformation q (s₀ ω)*ᵥ(firActualParameter q (s₀ ω)-b))≤L ω*δ^2/32)→
      (∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)→
      (∀j,positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal Ks)→
      let truth:=Fin.append (fun i : Fin 0=>Fin.elim0 i) b
      let run:=fun n ω=>Paper002.closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
      ∀ᵐω∂μ,ω∈E→μ[({v | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal
        (‖WithLp.toLp 2 (firActualParameter q (run n v)-b)‖)}).indicator (fun _=>(1:ℝ))|F 0] ω≤C*(L ω)^(-(s-2)/4) := by
  classical
  obtain ⟨δ,hδ,hδD,hAll⟩:=source_fir_nonexit_initial_event_radius.{u} b hB D
  refine ⟨δ,hδ,hδD,?_⟩
  intro M Y s Ks hM hY hs hs3 hKs
  obtain ⟨C,Lbase,hC,hLbase,hApply⟩:=hAll M Y s Ks hM hY hs hs3 hKs
  let α:=(s-2)/4
  let Cnew:=C*2^α
  let Lstar:=max (2*Lbase) 2
  have hCnew : 0≤Cnew:=mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  have hLstar : 0<Lstar:=lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_right _ _)
  refine ⟨Cnew,Lstar,hCnew,hLstar,?_⟩
  intro Ω mΩ μ inst F E hE s₀ hsm r w L hr hw hrb hLm hLarge hI hprior hhist henergy hmean hhigh
  dsimp only
  let En:=fun n : ℕ=>E∩{ω | ⌊L ω⌋₊=n}
  have hf : Measurable[F 0] (fun ω=>⌊L ω⌋₊):=by
    letI : MeasurableSpace Ω:=F 0
    exact hLm.nat_floor
  have hEn (n : ℕ) : MeasurableSet[F 0] (En n):=hE.inter (hf (measurableSet_singleton n))
  have hLtwo (ω : Ω) (he : ω∈E) : 2≤L ω:=(le_max_right _ _).trans (hLarge ω he)
  have hHalf (n : ℕ) (ω : Ω) (he : ω∈En n) : L ω/2≤(n:ℝ):=by
    have hf:=Nat.lt_floor_add_one (L ω)
    rw [he.2] at hf
    nlinarith only [hf,hLtwo ω he.1]
  have hEach (n : ℕ) : ∀ᵐω∂μ,ω∈En n→μ[({v | ENNReal.ofReal δ≤⨆j : ℕ,ENNReal.ofReal
      (‖WithLp.toLp 2 (firActualParameter q (Paper002.closedRun 0 q (Fin.append (fun i : Fin 0=>Fin.elim0 i) b) (s₀ v) (fun j=>r j v) (fun j=>w j v) j)-b)‖)}).indicator (fun _=>(1:ℝ))|F 0] ω≤C*(n:ℝ)^(-α):=by
    by_cases hn : Lbase≤(n:ℝ)
    · have hpN:=hApply (n:ℝ) hn μ F (En n) (hEn n) s₀ hsm r w hr hw hrb
      simp only [α,neg_div] at hpN ⊢
      apply hpN
      · exact fun ω he=>hI ω he.1
      · intro ω he x
        have hf : (n:ℝ)≤L ω:=by rw [←he.2];exact Nat.floor_le (zero_le_two.trans (hLtwo ω he.1))
        exact (mul_le_mul_of_nonneg_right hf (Finset.sum_nonneg (fun i hi=>sq_nonneg _))).trans (hprior ω he.1 x)
      · exact fun ω he i=>hhist ω he.1 i
      · intro ω he
        have hh:=mul_le_mul_of_nonneg_right (hHalf n ω he) (sq_nonneg δ)
        exact (henergy ω he.1).trans (by nlinarith only [hh])
      · exact hmean
      · exact hhigh
    · exact Filter.Eventually.of_forall (fun ω he=>False.elim (hn (by
        have hlarge:=(le_max_left _ _).trans (hLarge ω he.1)
        have hh:=hHalf n ω he
        nlinarith only [hlarge,hh])))
  filter_upwards [ae_all_iff.mpr hEach] with ω hp
  intro he
  let n:=⌊L ω⌋₊
  have hω : ω∈En n:=⟨he,rfl⟩
  have hb:=hp n hω
  have hlp : 0<L ω:=lt_of_lt_of_le zero_lt_two (hLtwo ω he)
  have hpower:=Real.rpow_le_rpow_of_nonpos (div_pos hlp (by norm_num : (0:ℝ)<2)) (hHalf n ω hω) (by dsimp only [α];linarith : -α≤0)
  apply hb.trans
  apply (mul_le_mul_of_nonneg_left hpower hC).trans_eq
  dsimp only [Cnew]
  have hexp : -(s-2)/4 = -α:=by dsimp only [α];ring
  rw [hexp]
  rw [Real.div_rpow hlp.le (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
  simp only [div_eq_mul_inv,inv_inv]
  ring
end GramCov.FirCooling
