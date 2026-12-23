import LegacyPaper002.BurstConvolution
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open FirStoppedScore GuoGlobal

theorem coordinate_square_finite_sum {m : ℕ} (v : ℕ → Vec m) (j : ℕ) :
    coordinateSquare (∑ i∈Finset.range j,v i)≤(j:ℝ)*∑ i∈Finset.range j,coordinateSquare (v i) := by
  simp only [coordinateSquare,Finset.sum_apply]
  calc
    (∑ k : Fin m,(∑ i∈Finset.range j,v i k)^2)≤
      ∑ k : Fin m,(j:ℝ)*∑ i∈Finset.range j,(v i k)^2 := by
        apply Finset.sum_le_sum
        intro k hk
        simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.range j) (fun _ => (1:ℝ)) (fun i => v i k)
    _=(j:ℝ)*∑ i∈Finset.range j,∑ k : Fin m,(v i k)^2 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]

theorem coordinate_square_smul {m : ℕ} (a : ℝ) (v : Vec m) :
    coordinateSquare (a • v)=a^2*coordinateSquare v := by
  simp only [coordinateSquare,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem finite_history_noise_error_budget {m : ℕ} (A : Mat m) (c : Vec m) (d : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (z : Vec m) (w : ℕ → ℝ),
      (∑ j∈Finset.range d,coordinateSquare (A^j*ᵥz+
        ∑ i∈Finset.range j,A^(j-1-i)*ᵥ(w i • c)))≤
          C*(coordinateSquare z+∑ i∈Finset.range d,w i^2) := by
  let M := 1+(∑ k∈Finset.range d,matrixAbsSum ((A^k)ᵀ*A^k))+
    ∑ k∈Finset.range d,coordinateSquare (A^k*ᵥc)
  have hM : 0<M := by
    have h1 : 0≤∑ k∈Finset.range d,matrixAbsSum ((A^k)ᵀ*A^k) := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0≤∑ k∈Finset.range d,coordinateSquare (A^k*ᵥc) := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp [M];linarith
  have hmatrix (k : ℕ) (hk : k<d) : matrixAbsSum ((A^k)ᵀ*A^k)≤M := by
    have hb := Finset.single_le_sum (fun i _ => show 0≤matrixAbsSum ((A^i)ᵀ*A^i) from
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hk)
    have hother : 0≤∑ i∈Finset.range d,coordinateSquare (A^i*ᵥc) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp [M];linarith
  have hnoise (k : ℕ) (hk : k<d) : coordinateSquare (A^k*ᵥc)≤M := by
    have hb := Finset.single_le_sum (fun i _ => show 0≤coordinateSquare (A^i*ᵥc) from
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hk)
    have hother : 0≤∑ i∈Finset.range d,matrixAbsSum ((A^i)ᵀ*A^i) := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [M];linarith
  let C := 1+2*(d:ℝ)*M*((d:ℝ)+1)
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨C,hC,fun z w => ?_⟩
  let W := ∑ i∈Finset.range d,w i^2
  have hW : 0≤W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz : 0≤coordinateSquare z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpoint (j : ℕ) (hj : j<d) : coordinateSquare (A^j*ᵥz+
      ∑ i∈Finset.range j,A^(j-1-i)*ᵥ(w i • c))≤2*M*((d:ℝ)+1)*(coordinateSquare z+W) := by
    have hi := (coordinate_square_matrix_bound (A^j) z).trans (mul_le_mul_of_nonneg_right (hmatrix j hj) hz)
    have he : (∑ i∈Finset.range j,coordinateSquare (A^(j-1-i)*ᵥ(w i • c)))≤M*W := by
      calc
        _≤∑ i∈Finset.range j,M*w i^2 := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Matrix.mulVec_smul,coordinate_square_smul]
          have hk : j-1-i<d := by omega
          have hb := mul_le_mul_of_nonneg_left (hnoise _ hk) (sq_nonneg (w i))
          nlinarith only [hb]
        _=M*∑ i∈Finset.range j,w i^2 := by rw [Finset.mul_sum]
        _≤M*W := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono hj.le) (fun i _ _ => sq_nonneg (w i))) hM.le
    have hb := coordinate_square_finite_sum (fun i => A^(j-1-i)*ᵥ(w i • c)) j
    have hjd : (j:ℝ)≤(d:ℝ) := by exact_mod_cast hj.le
    have he0 : 0≤∑ i∈Finset.range j,coordinateSquare (A^(j-1-i)*ᵥ(w i • c)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hb' := hb.trans ((mul_le_mul_of_nonneg_right hjd he0).trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg d)))
    have ha := coordinate_square_add_bound (A^j*ᵥz) (∑ i∈Finset.range j,A^(j-1-i)*ᵥ(w i • c))
    nlinarith only [ha,hi,hb',mul_nonneg hM.le hz,mul_nonneg hM.le hW,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hM.le) hz]
  calc
    _≤∑ _j∈Finset.range d,2*M*((d:ℝ)+1)*(coordinateSquare z+W) := Finset.sum_le_sum fun j hj => hpoint j (Finset.mem_range.mp hj)
    _=(2*(d:ℝ)*M*((d:ℝ)+1))*(coordinateSquare z+W) := by simp;ring
    _≤C*(coordinateSquare z+W) := by
      have hm := mul_le_mul_of_nonneg_right (show 2*(d:ℝ)*M*((d:ℝ)+1)≤C from by dsimp [C];linarith) (add_nonneg hz hW)
      exact hm

theorem actual_burst_error_budget (p q : ℕ) (truth : Vec (p+(q+1))) (d : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ),
      (∑ j∈Finset.range d,coordinateSquare (actualBurstError p q truth s₀ r w n j))≤
        C*(GuoBursts.physicalHistorySquare p q (closedRun p q truth s₀ r w n)+
          ∑ i∈Finset.range d,w (n+i)^2) := by
  obtain ⟨C,hC,hbound⟩ := finite_history_noise_error_budget (actualPlantMatrix p q truth) (plantNoiseVector p q) d
  refine ⟨C,hC,fun s₀ r w n => ?_⟩
  have hb := hbound (closedRegressor p q (closedRun p q truth s₀ r w n) 0) (fun i => w (n+i))
  simpa only [actualBurstError,GuoBursts.closed_regressor_square_decomposition,zero_pow (by norm_num : (2:ℕ)≠0),add_zero] using hb

end Paper002.Moment.BurstWindow
