import LegacyPaper002.BurstSource

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open FirStoppedScore GuoGlobal

theorem information_trace {d : ℕ} (A : Mat d) (φ : ℕ → Vec d) (N : ℕ) :
    Matrix.trace (information A φ N)=Matrix.trace A+∑ j∈Finset.range N,coordinateSquare (φ j) := by
  induction N with
  | zero => simp [information]
  | succ N ih =>
    rw [information_successor,informationNext,Matrix.trace_add,ih,Finset.sum_range_succ]
    have houter : Matrix.trace (vecMulVec (φ N) (φ N))=coordinateSquare (φ N) := by
      simp [Matrix.trace,Matrix.vecMulVec,coordinateSquare,pow_two]
    rw [houter]
    ring

theorem information_window_trace {d : ℕ} (A : Mat d) (φ : ℕ → Vec d) (n k : ℕ) :
    Matrix.trace (information A φ (n+k))=Matrix.trace (information A φ n)+
      ∑ j∈Finset.range k,coordinateSquare (φ (n+j)) := by
  rw [information_trace,information_trace,Finset.sum_range_add]
  ring

theorem transformed_information {d : ℕ} (Γ A : Mat d) (φ : ℕ → Vec d) (N : ℕ) :
    Γᵀ*information A φ N*Γ=information (Γᵀ*A*Γ) (fun j => Γᵀ*ᵥφ j) N := by
  induction N with
  | zero => simp [information]
  | succ N ih =>
    rw [information_successor,informationNext,Matrix.mul_add,Matrix.add_mul,ih,
      information_successor,informationNext]
    congr 1
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
    have heq : φ N ᵥ* Γ=Γᵀ*ᵥφ N := by
      simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose Γᵀ (φ N)
    rw [heq]

theorem information_trace_energy_bound {d : ℕ} (A : Mat d) (φ : ℕ → Vec d) (N : ℕ) :
    Matrix.trace (information A φ N)≤(|Matrix.trace A|+1)*regressorEnergy φ N := by
  rw [information_trace]
  have hs : 0≤∑ j∈Finset.range N,coordinateSquare (φ j) := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  dsimp only [regressorEnergy]
  nlinarith only [le_abs_self (Matrix.trace A),mul_nonneg (abs_nonneg (Matrix.trace A)) hs]

theorem information_trace_from_burst_rows {d : ℕ} (A : Mat d) (φ : ℕ → Vec d)
    (n k : ℕ) (κ U C : ℝ) (hκ : 1≤κ) (hU : 0≤U) (hC : 0≤C)
    (hrows : ∀ j<k,coordinateSquare (φ (n+j))≤C*U*κ^j) :
    Matrix.trace (information A φ (n+k))≤Matrix.trace (information A φ n)+
      (k:ℝ)*C*U*κ^(k-1) := by
  rw [information_window_trace]
  apply add_le_add_left
  have hs : (∑ j∈Finset.range k,coordinateSquare (φ (n+j)))≤
      ∑ _j∈Finset.range k,C*U*κ^(k-1) := Finset.sum_le_sum fun j hj =>
    (hrows j (Finset.mem_range.mp hj)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hκ (by have hh := Finset.mem_range.mp hj;omega)) (mul_nonneg hC hU))
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_assoc] using hs

theorem transformed_burst_rows {d : ℕ} (Γ : Mat d) (φ : ℕ → Vec d)
    (n k : ℕ) (κ U C : ℝ) (hκ : 0≤κ) (hU : 0≤U) (hC : 0<C)
    (hrows : ∀ j<k,coordinateSquare (φ (n+j))≤C*U*κ^j) :
    ∃ D : ℝ,0<D ∧ ∀ j<k,coordinateSquare (Γᵀ*ᵥφ (n+j))≤D*U*κ^j := by
  let M := matrixAbsSum (Γ*Γᵀ)
  have hM : 0≤M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(M+1)*C,mul_pos (by linarith) hC,fun j hj => ?_⟩
  have hh := coordinate_square_matrix_bound Γᵀ (φ (n+j))
  simp only [Matrix.transpose_transpose] at hh
  have hb := mul_le_mul_of_nonneg_left (hrows j hj) hM
  have hscale : M*C≤(M+1)*C := by nlinarith only [hC]
  have hm := mul_le_mul_of_nonneg_right hscale (mul_nonneg hU (pow_nonneg hκ j))
  change coordinateSquare (Γᵀ*ᵥφ (n+j))≤M*coordinateSquare (φ (n+j)) at hh
  nlinarith only [hh,hb,hm]

end Paper002.Moment.BurstWindow
