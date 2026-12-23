import LegacyPaper002.LeverageSum

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology MatrixOrder
namespace Paper002.Moment

noncomputable def firProfile {d : ℕ} (ρ : ℝ) (ψ : ℕ → Vec d) : ℕ → Mat d
  | 0 => Matrix.vecMulVec (ψ 0) (ψ 0)
  | n+1 => Matrix.vecMulVec (ψ (n+1)) (ψ (n+1)) + ρ • firProfile ρ ψ n

noncomputable def profilePrefix {d : ℕ} (ρ : ℝ) (ψ : ℕ → Vec d) (n : ℕ) : Mat d :=
  ∑ j ∈ Finset.range n, firProfile ρ ψ j

noncomputable def regressorGram {d : ℕ} (ψ : ℕ → Vec d) (n : ℕ) : Mat d :=
  ∑ j ∈ Finset.range n, Matrix.vecMulVec (ψ j) (ψ j)

theorem outer_positive {d : ℕ} (x : Vec d) : (Matrix.vecMulVec x x).PosSemidef := by
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star x

theorem outer_trace {d : ℕ} (x : Vec d) : Matrix.trace (Matrix.vecMulVec x x)=coordinateSquare x := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.vecMulVec,Matrix.of_apply,coordinateSquare,pow_two]

theorem fir_profile_formula {d : ℕ} (ρ : ℝ) (ψ : ℕ → Vec d) (n : ℕ) :
    firProfile ρ ψ n = ∑ j ∈ Finset.range (n+1), (ρ^(n-j)) • Matrix.vecMulVec (ψ j) (ψ j) := by
  induction n with
  | zero => simp [firProfile]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self,pow_zero,one_smul]
    rw [firProfile,ih,Finset.smul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have he : n+1-j=(n-j)+1 := by have := Finset.mem_range.mp hj;omega
    rw [he,pow_succ,smul_smul,mul_comm ρ]

theorem fir_profile_positive {d : ℕ} (ρ : ℝ) (ψ : ℕ → Vec d) (hρ : 0 ≤ ρ) (n : ℕ) :
    (firProfile ρ ψ n).PosSemidef := by
  induction n with
  | zero => exact outer_positive (ψ 0)
  | succ n ih => exact (outer_positive _).add (ih.smul hρ)

theorem fir_profile_trace_bound {d : ℕ} (ρ B : ℝ) (ψ : ℕ → Vec d)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hB : ∀ n, coordinateSquare (ψ n) ≤ B) (n : ℕ) :
    Matrix.trace (firProfile ρ ψ n) ≤ B/(1-ρ) := by
  have hB0 : 0 ≤ B := (Finset.sum_nonneg (fun i _ => sq_nonneg (ψ 0 i))).trans (hB 0)
  have hd : 0 < 1-ρ := sub_pos.mpr hρ1
  have he : B+ρ*(B/(1-ρ))=B/(1-ρ) := by field_simp;ring
  induction n with
  | zero =>
    change Matrix.trace (Matrix.vecMulVec (ψ 0) (ψ 0)) ≤ _
    rw [outer_trace]
    exact (hB 0).trans ((le_div_iff₀ hd).mpr (by nlinarith))
  | succ n ih =>
    simp only [firProfile,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,outer_trace]
    exact (add_le_add (hB (n+1)) (mul_le_mul_of_nonneg_left ih hρ)).trans_eq he

theorem profile_prefix_identity {d : ℕ} (ρ : ℝ) (ψ : ℕ → Vec d) (n : ℕ) :
    profilePrefix ρ ψ (n+1) = regressorGram ψ (n+1)+ρ • profilePrefix ρ ψ n := by
  induction n with
  | zero => simp [profilePrefix,regressorGram,firProfile]
  | succ n ih =>
    have hs : profilePrefix ρ ψ (n+1+1)=profilePrefix ρ ψ (n+1)+firProfile ρ ψ (n+1) := by
      simp only [profilePrefix,Finset.sum_range_succ]
    have hu : regressorGram ψ (n+1+1)=regressorGram ψ (n+1)+Matrix.vecMulVec (ψ (n+1)) (ψ (n+1)) := by
      simp only [regressorGram,Finset.sum_range_succ]
    rw [hs,hu,firProfile]
    conv_lhs => rw [ih]
    have ht : profilePrefix ρ ψ (n+1)=profilePrefix ρ ψ n+firProfile ρ ψ n := by
      simp only [profilePrefix,Finset.sum_range_succ]
    rw [ht,smul_add]
    abel

theorem fir_known_comparison {d : ℕ} (ρ : ℝ) (ψ : ℕ → Vec d)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) (x : Vec d) :
    x ⬝ᵥ(regressorGram ψ n*ᵥx) ≤ x ⬝ᵥ(profilePrefix ρ ψ n*ᵥx) ∧
    x ⬝ᵥ(profilePrefix ρ ψ n*ᵥx) ≤ (1/(1-ρ))*(x ⬝ᵥ(regressorGram ψ n*ᵥx)) := by
  cases n with
  | zero => simp [profilePrefix,regressorGram]
  | succ n =>
    have hp : 0 ≤ x ⬝ᵥ(profilePrefix ρ ψ n*ᵥx) := by
      simp only [profilePrefix,Matrix.sum_mulVec,dotProduct_sum]
      exact Finset.sum_nonneg (fun j _ => by simpa only [star_trivial] using (fir_profile_positive ρ ψ hρ j).2 x)
    have hn : x ⬝ᵥ(profilePrefix ρ ψ n*ᵥx) ≤ x ⬝ᵥ(profilePrefix ρ ψ (n+1)*ᵥx) := by
      have hs : profilePrefix ρ ψ (n+1)=profilePrefix ρ ψ n+firProfile ρ ψ n := by
        simp only [profilePrefix,Finset.sum_range_succ]
      rw [hs,Matrix.add_mulVec,dotProduct_add]
      exact le_add_of_nonneg_right (by simpa only [star_trivial] using (fir_profile_positive ρ ψ hρ n).2 x)
    have hi := congrArg (fun A : Mat d => x ⬝ᵥ(A*ᵥx)) (profile_prefix_identity ρ ψ n)
    simp only [Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul] at hi
    constructor
    · nlinarith [mul_nonneg hρ hp]
    · rw [one_div_mul_eq_div,(le_div_iff₀ (sub_pos.mpr hρ1))]
      nlinarith [mul_le_mul_of_nonneg_left hn hρ]

theorem trace_inverse_bound {d : ℕ} (A H : Mat d) (hA : A.PosDef) (hH : H.PosSemidef)
    (L : ℝ) (hL : 0 < L)
    (hlower : ∀ x : Vec d, L*coordinateSquare x ≤ x ⬝ᵥ(A*ᵥx)) :
    Matrix.trace (A⁻¹*H) ≤ Matrix.trace H/L := by
  have hscalar : ((L:ℝ) • (1:Mat d)).PosDef := (Matrix.PosDef.one).smul hL
  have hquad (c : ℝ) (x : Vec d) : x ⬝ᵥ((c • (1:Mat d))*ᵥx)=c*coordinateSquare x := by
    simp only [Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,coordinateSquare,Finset.mul_sum,pow_two]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hinv : (L • (1:Mat d))⁻¹=L⁻¹ • (1:Mat d) := by
    apply Matrix.inv_eq_left_inv
    simp [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hL.ne']
  have hi (x : Vec d) : x ⬝ᵥ(A⁻¹*ᵥx) ≤ L⁻¹*coordinateSquare x := by
    have h := inverse_quadratic_antitone (L • (1:Mat d)) A hscalar hA
      (fun v => by rw [hquad];exact hlower v) x
    rwa [hinv,hquad] at h
  let U := (hH.1.eigenvectorUnitary : Mat d)
  have he : Matrix.trace (H*A⁻¹)=∑ i, hH.1.eigenvalues i*(Uᵀ*A⁻¹*U) i i := by
    conv_lhs => rw [← spectral_power_one H hH.1]
    rw [spectral_power_representation H hH.1 1,trace_mixed_diagonal]
    simp only [Real.rpow_one,U]
  rw [Matrix.trace_mul_comm,he]
  have hentry (i : Fin d) : (Uᵀ*A⁻¹*U) i i ≤ L⁻¹ := by
    have hx := hi (fun j => U j i)
    have hn : coordinateSquare (fun j => U j i)=1 := by
      simpa only [coordinateSquare] using orthogonal_col_squares U (eigenframe_orthogonal H hH.1) i
    rw [hn,mul_one] at hx
    convert hx using 1
    simp only [Matrix.mul_apply,Matrix.transpose_apply,dotProduct,Matrix.mulVec]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  calc
    _ ≤ ∑ i, hH.1.eigenvalues i*L⁻¹ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hentry i) (hH.eigenvalues_nonneg i))
    _ = Matrix.trace H/L := by
      have ht : (∑ i, hH.1.eigenvalues i)=Matrix.trace H := by
        simpa only [Real.rpow_one,spectral_power_one H hH.1] using (trace_spectral_power H hH.1 1).symm
      rw [← Finset.sum_mul,ht]
      ring

theorem inverse_quadratic_lower_bound {d : ℕ} (A : Mat d) (hA : A.PosDef)
    (L : ℝ) (hL : 0 < L)
    (hlower : ∀ x : Vec d, L*coordinateSquare x ≤ x ⬝ᵥ(A*ᵥx)) (x : Vec d) :
    x ⬝ᵥ(A⁻¹*ᵥx) ≤ coordinateSquare x/L := by
  have h := trace_inverse_bound A (Matrix.vecMulVec x x) hA (outer_positive x) L hL hlower
  rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm,outer_trace] at h
  exact h

theorem inverse_spectral_trace_bound {d : ℕ} (A : Mat d) (hA : A.PosDef)
    (L β : ℝ) (hL : 0 < L) (hb : 0 ≤ β)
    (hlower : ∀ x : Vec d, L*coordinateSquare x ≤ x ⬝ᵥ(A*ᵥx)) :
    Matrix.trace (spectralPower A⁻¹ β) ≤ d*L^(-β) := by
  have hP := hA.inv
  have heig (i : Fin d) : hP.1.eigenvalues i ≤ 1/L := by
    let e : Vec d := WithLp.ofLp (hP.1.eigenvectorBasis i)
    have hi := inverse_quadratic_lower_bound A hA L hL hlower e
    have hn : coordinateSquare e=1 := by
      rw [coordinate_square_euclidean]
      change ‖hP.1.eigenvectorBasis i‖^2=1
      rw [hP.1.eigenvectorBasis.orthonormal.norm_eq_one i]
      norm_num
    rw [hn] at hi
    rw [hP.1.eigenvalues_eq]
    simpa only [star_trivial,RCLike.re_to_real] using hi
  rw [trace_spectral_power A⁻¹ hP.1 β]
  calc
    _ ≤ ∑ _i : Fin d, (1/L)^β := Finset.sum_le_sum (fun i _ => Real.rpow_le_rpow (hP.eigenvalues_pos i).le (heig i) hb)
    _ = d*L^(-β) := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,one_div,Real.inv_rpow hL.le,Real.rpow_neg hL.le]

theorem fir_profile_leverage_bound {d : ℕ} (A₀ : Mat d) (h₀ : A₀.PosDef)
    (ρ B L : ℝ) (ψ : ℕ → Vec d) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hL : 0 < L)
    (hlower : ∀ x : Vec d, L*coordinateSquare x ≤ x ⬝ᵥ(A₀*ᵥx))
    (hB : ∀ n, coordinateSquare (ψ n) ≤ B) (n : ℕ) :
    Matrix.trace ((informationPrefix A₀ (firProfile ρ ψ) n)⁻¹*firProfile ρ ψ n) ≤ (B/(1-ρ))/L := by
  have hH := fir_profile_positive ρ ψ hρ
  apply (trace_inverse_bound _ _ (information_prefix_positive A₀ h₀ _ hH n) (hH n) L hL ?_).trans
    (div_le_div_of_nonneg_right (fir_profile_trace_bound ρ B ψ hρ hρ1 hB n) hL.le)
  intro x
  rw [information_prefix_quadratic]
  exact (hlower x).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => by simpa only [star_trivial] using (hH j).2 x)))

theorem fir_profile_fractional_sum {d : ℕ} (A₀ : Mat d) (h₀ : A₀.PosDef)
    (ρ D L a : ℝ) (ψ : ℕ → Vec d) (hρ : 0 ≤ ρ) (hD : 0 < D) (hDL : D ≤ L)
    (ha : 1 < a) (ha2 : a < 2)
    (hlower : ∀ x : Vec d, L*coordinateSquare x ≤ x ⬝ᵥ(A₀*ᵥx))
    (htrace : ∀ n, Matrix.trace (firProfile ρ ψ n) ≤ D) :
    (∑' n : ℕ, ENNReal.ofReal (Matrix.trace ((informationPrefix A₀ (firProfile ρ ψ) n)⁻¹*firProfile ρ ψ n)^a)) ≤
      ENNReal.ofReal ((2*D^(a-1)/(a-1))*d*L^(1-a)) := by
  have h := fir_leverage_summability A₀ h₀ (firProfile ρ ψ) (fir_profile_positive ρ ψ hρ)
    L D a hD hDL ha ha2 hlower htrace
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  have hb := inverse_spectral_trace_bound A₀ h₀ L (a-1) (hD.trans_le hDL) (by linarith) hlower
  have hc : 0 ≤ 2*D^(a-1)/(a-1) := div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hD.le _)) (by linarith)
  have hh := mul_le_mul_of_nonneg_left hb hc
  have he : -(a-1)=1-a := by ring
  simpa only [he,mul_assoc] using hh

theorem fir_zero_trace_leverage {d : ℕ} (A H : Mat d) (hH : H.PosSemidef)
    (ht : Matrix.trace H ≤ 0) : Matrix.trace (A⁻¹*H)=0 := by
  have hz : H=0 := hH.trace_eq_zero_iff.mp (le_antisymm ht (by
    exact Finset.sum_nonneg (fun i _ => positive_diagonal _ hH i)))
  simp [hz]

theorem fir_profile_measurable {Ω : Type*} [MeasurableSpace Ω] (m : MeasurableSpace Ω)
    {d : ℕ} (ρ : ℝ) (ψ : ℕ → Ω → Vec d)
    (hψ : ∀ n, Measurable[m] (ψ n)) (n : ℕ) :
    Measurable[m] (fun ω => firProfile ρ (fun j => ψ j ω) n) := by
  have ho (n : ℕ) : Measurable[m] (fun ω => Matrix.vecMulVec (ψ n ω) (ψ n ω)) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    exact ((measurable_pi_apply i).comp (hψ n)).mul ((measurable_pi_apply j).comp (hψ n))
  induction n with
  | zero => exact ho 0
  | succ n ih =>
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    change Measurable[m] (fun ω => ψ (n+1) ω i*ψ (n+1) ω j+ρ*(firProfile ρ (fun k => ψ k ω) n) i j)
    exact (((measurable_pi_apply i).comp (hψ (n+1))).mul ((measurable_pi_apply j).comp (hψ (n+1)))).add
      (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp ih)).const_mul ρ)

end Paper002.Moment
