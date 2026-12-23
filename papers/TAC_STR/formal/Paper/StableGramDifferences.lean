import Paper.StableLyapunov
import Paper.StableNoise
import LegacyPaper002.DifferenceMoment
set_option autoImplicit false
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

theorem linear_noise_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (fil : Filtration ℕ mΩ) {b : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (w : ℕ→Ω→ℝ) (hw : ∀j,StronglyMeasurable[fil (j+1)] (w j)) (n : ℕ) :
    ∀r,StronglyMeasurable[fil n] (fun ω=>GramCov.linearNoiseRun F c w n ω r) := by
  induction n with
  | zero => intro r;exact stronglyMeasurable_const
  | succ n ih =>
    intro r
    change StronglyMeasurable[fil (n+1)]
      (fun ω=>(F*ᵥGramCov.linearNoiseRun F c w n ω) r+w n ω*c r)
    simpa only [Matrix.mulVec,dotProduct,Pi.add_apply] using
      (Finset.stronglyMeasurable_fun_sum Finset.univ (fun i _=>
      ((ih i).mono (fil.mono (Nat.le_succ n))).const_mul (F r i))).add ((hw n).mul_const (c r))

theorem linear_noise_memLp_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {b : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (w : ℕ→Ω→ℝ) (hw : ∀j,MemLp (w j) 2 μ) (n : ℕ) (r : Fin b) :
    MemLp (fun ω=>GramCov.linearNoiseRun F c w n ω r) 2 μ := by
  simp_rw [GramCov.linear_noise_prefix]
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
    memLp_finset_sum (range n) (fun i _=>(hw i).mul_const (((F^(n-(i+1)))*ᵥc) r))

noncomputable def actualGramDifference {Ω : Type*} {b : ℕ}
    (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (w : ℕ→Ω→ℝ) (variance : ℝ) (j : ℕ) (ω : Ω) : GramCov.RLS.Mat b :=
  let z:=fun n=>GramCov.linearNoiseRun F c w n ω
  vecMulVec (z (j+1)) (z (j+1))-F*vecMulVec (z j) (z j)*Fᵀ-
    variance • vecMulVec c c

-- main.tex448–449: actual martingale differences are the two mixed terms plus centered noise square.
theorem actual_gram_difference_expansion {Ω : Type*} {b : ℕ}
    (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (w : ℕ→Ω→ℝ) (variance : ℝ) (j : ℕ) (ω : Ω) (r s : Fin b) :
    actualGramDifference F c w variance j ω r s=
      w j ω*(c r*(F*ᵥGramCov.linearNoiseRun F c w j ω) s+
        c s*(F*ᵥGramCov.linearNoiseRun F c w j ω) r)+
        (w j ω*w j ω-variance)*(c r*c s) := by
  unfold actualGramDifference
  dsimp only
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose]
  simp only [GramCov.linearNoiseRun,Matrix.sub_apply,Matrix.vecMulVec_apply,
    Matrix.smul_apply,smul_eq_mul,Pi.add_apply,Pi.smul_apply]
  ring

-- No additional innovation independence is required.
theorem actual_gram_difference_mean_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {b : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (w : ℕ→Ω→ℝ) (variance : ℝ)
    (hw : ∀j,StronglyMeasurable[fil (j+1)] (w j))
    (hL2 : ∀j,MemLp (w j) 2 μ)
    (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|fil j]=ᵐ[μ]fun _=>variance)
    (j : ℕ) (r s : Fin b) :
    μ[(fun ω=>actualGramDifference F c w variance j ω r s)|fil j]=ᵐ[μ]fun _=>0 := by
  let u:=fun i ω=>(F*ᵥGramCov.linearNoiseRun F c w j ω) i
  have hu (i : Fin b) : StronglyMeasurable[fil j] (u i) :=
    by simpa only [u,Matrix.mulVec,dotProduct] using
      Finset.stronglyMeasurable_fun_sum Finset.univ (fun k _=>(linear_noise_adapted fil F c w hw j k).const_mul (F i k))
  have hul (i : Fin b) : MemLp (u i) 2 μ :=
    by simpa only [u,Matrix.mulVec,dotProduct] using
      memLp_finset_sum Finset.univ (fun k _=>(linear_noise_memLp_two μ F c w hL2 j k).const_mul (F i k))
  let A:=fun ω=>c r*u s ω+c s*u r ω
  have hA : StronglyMeasurable[fil j] A:=((hu s).const_mul _).add ((hu r).const_mul _)
  have hAl : MemLp A 2 μ:=((hul s).const_mul _).add ((hul r).const_mul _)
  have hAw : Integrable (fun ω=>A ω*w j ω) μ:=hAl.integrable_mul (hL2 j)
  have hwI : Integrable (w j) μ:=(hL2 j).integrable (by norm_num)
  have hww : Integrable (fun ω=>w j ω*w j ω) μ:=(hL2 j).integrable_mul (hL2 j)
  have hcenter : μ[(fun ω=>w j ω*w j ω-variance)|fil j]=ᵐ[μ]fun _=>0 := by
    filter_upwards [condExp_sub hww (integrable_const variance) (fil j),hvar j] with ω hs hv
    simpa only [Pi.sub_apply,hv,condExp_const (fil.le j),sub_self] using hs
  have hcross : μ[(fun ω=>A ω*w j ω)|fil j]=ᵐ[μ]fun _=>0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hA hAw hwI,hmean j] with ω hp hm
    change (μ[(fun x=>A x*w j x)|fil j]) ω=A ω*(μ[w j|fil j]) ω at hp
    simpa only [hm,mul_zero] using hp
  have hlast : μ[(fun ω=>(w j ω*w j ω-variance)*(c r*c s))|fil j]=ᵐ[μ]fun _=>0 := by
    filter_upwards [condExp_smul (μ:=μ) (c r*c s) (fun ω=>w j ω*w j ω-variance) (fil j),hcenter] with ω hp hz
    simpa only [Pi.smul_apply,smul_eq_mul,hz,mul_zero,mul_comm] using hp
  have heq : (fun ω=>actualGramDifference F c w variance j ω r s)=
      (fun ω=>A ω*w j ω)+(fun ω=>(w j ω*w j ω-variance)*(c r*c s)) := by
    funext ω
    rw [actual_gram_difference_expansion]
    dsimp only [A,u,Pi.add_apply]
    ring
  rw [heq]
  have hlastI : Integrable (fun ω=>(w j ω*w j ω-variance)*(c r*c s)) μ :=
    (hww.sub (integrable_const variance)).mul_const (c r*c s)
  filter_upwards [condExp_add hAw hlastI (fil j),hcross,hlast] with ω ha hc hl
  simpa only [Pi.add_apply,hc,hl,add_zero] using ha

end GramCov.StableEstimates
