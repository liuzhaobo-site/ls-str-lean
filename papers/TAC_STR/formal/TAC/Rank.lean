import Paper.BurstNoiseLags
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
open Matrix MeasureTheory Paper002.Moment.BurstWindow
open scoped ProbabilityTheory
namespace TAC
-- main.tex 162. The initial zero convention makes the input equation triangular.
theorem arx_ideal (w u : ℕ → ℝ) (h0 : u 0 = w 0)
    (hu : ∀ n, u (n+1) + u n / 2 = w (n+1) + w n / 2) : u = w := by
  funext n
  induction n with
  | zero => exact h0
  | succ n ih => linarith [hu n]

theorem repeated_rank (v : ℝ) (hv : 0 < v) :
    (!![v,0,v,0;0,v,0,v;v,0,v,0;0,v,0,v] : Matrix (Fin 4) (Fin 4) ℝ).rank = 2 := by
  let A : Matrix (Fin 4) (Fin 2) ℝ := !![v,0;0,v;v,0;0,v]
  let B : Matrix (Fin 2) (Fin 4) ℝ := !![1,0,1,0;0,1,0,1]
  let C : Matrix (Fin 2) (Fin 4) ℝ := !![v⁻¹,0,0,0;0,v⁻¹,0,0]
  let D : Matrix (Fin 4) (Fin 2) ℝ := !![1,0;0,1;0,0;0,0]
  have ha : C*A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,C,Matrix.mul_apply,Fin.sum_univ_succ,hv.ne']
  have hb : B*D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B,D,Matrix.mul_apply,Fin.sum_univ_succ]
  have h : A*B = !![v,0,v,0;0,v,0,v;v,0,v,0;0,v,0,v] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,B,Matrix.mul_apply,Fin.sum_univ_succ]
  rw [← h]
  refine le_antisymm ((rank_mul_le_left _ _).trans A.rank_le_width) ?_
  have hl := (rank_mul_le_left (C*(A*B)) D).trans (rank_mul_le_right C (A*B))
  simpa [← Matrix.mul_assoc,ha,hb] using hl

theorem arx_covariance {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (w : ℕ → Ω → ℝ)
    (v : ℝ) (hv : 0<v) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hvar : ∀ n,μ[(fun ω => w n ω^2)|F n]=ᵐ[μ]fun _ => v)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ]fun _ => 0) (n : ℕ) :
    let X := fun ω => ![w (n+1) ω,w n ω,w (n+1) ω,w n ω]
    (∀ i, (∫ ω, X ω i ∂μ) = 0) ∧
    (Matrix.of fun i j => ∫ ω, X ω i * X ω j ∂μ).rank = 2 := by
  intro X
  have hz (j : ℕ) : (∫ ω, w j ω ∂μ) = 0 := by
    rw [← integral_condExp (F.le j),integral_congr_ae (hmean j),integral_zero]
  have hy (j : ℕ) : (∫ ω, w j ω * w j ω ∂μ) = v := by
    simp_rw [← sq]
    exact noise_second_moment F w v hvar j
  have hc : (∫ ω, w n ω * w (n+1) ω ∂μ) = 0 := by
    rw [← integral_condExp (F.le (n+1)),integral_congr_ae
      (noise_cross_conditional_mean F w v hv hw hvar hmean n (n+1) (by omega)),integral_zero]
  have hc' : (∫ ω, w (n+1) ω * w n ω ∂μ) = 0 := by
    simp_rw [mul_comm (w (n+1) _)]; exact hc
  constructor
  · intro i
    fin_cases i <;> simp [X,hz]
  · refine Eq.trans (congrArg Matrix.rank ?_) (repeated_rank v hv)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X,hy,hc,hc']
end TAC
