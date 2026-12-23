import TAC.FirIdentity
namespace TAC.Fir8
open Paper002 Matrix TAC.FirNew GramCov.GrowthState TAC.FirActual
set_option maxHeartbeats 2500000
variable {d : ℕ}

-- main.tex 643–655. Transfer a quadratic budget to the terminal metric.
theorem move (H : ℕ → Mat d) (a : Vec d) (ρ : ℝ) (hr : 0 < ρ)
    (hstep : ∀ j, ρ * energy (H j) a ≤ energy (H (j+1)) a)
    (j n : ℕ) (hj : j ≤ n) :
    ρ^(n-j)*energy (H j) a ≤ energy (H n) a := by
  induction n,hj using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [show n+1-j=n-j+1 by omega,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hr.le).trans (hstep n)

-- main.tex 643–656. A single uniform lag cost suffices.
theorem short (ρ : ℝ) (hr : 0 < ρ) (hr1 : ρ < 1) (i j q : ℕ) (hi : i ≤ j+q) :
    ((Real.sqrt ρ)^i)⁻¹ ≤ ((Real.sqrt ρ)^j)⁻¹ * ((Real.sqrt ρ)^q)⁻¹ := by
  rw [← mul_inv,← pow_add]
  apply inv_anti₀ (by positivity)
  exact (pow_le_pow_of_le_one
    (Real.sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt hr1.le) hi)

-- main.tex 643–647. Bound current and previous rows in the same metric.
theorem rows (H : ℕ → Mat d) (v z : ℕ → Vec d) (ρ : ℝ) (hr : 0 < ρ)
    (hstep : ∀ j a, ρ * energy (H j) a ≤ energy (H (j+1)) a)
    (hz : ∀ j a, (a ⬝ᵥ z j)^2 ≤ energy (H j) a)
    (n : ℕ) (hpre : ∀ j < n, ∀ a, (a ⬝ᵥ (v j-z j))^2 ≤ energy (H j) a)
    (a : Vec d) (ha : energy (H n) a = 1) (j : ℕ) (hj : j ≤ n) :
    |a ⬝ᵥ v j| ≤ 2*((Real.sqrt ρ)^(n-j))⁻¹ + |a ⬝ᵥ (v n-z n)| := by
  have aux (x : ℝ) (hx : x^2 ≤ energy (H j) a) : |x| ≤ ((Real.sqrt ρ)^(n-j))⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,sq_abs,← pow_mul,Nat.mul_comm _ 2,pow_mul,Real.sq_sqrt hr.le,mul_comm,one_pow]
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans
      ((move H a ρ hr (fun i => hstep i a) j n hj).trans ha.le)
  have hx := aux _ (hz j a)
  have he := abs_add_le (a ⬝ᵥ (v j-z j)) (a ⬝ᵥ z j)
  rw [dotProduct_sub,sub_add_cancel,← dotProduct_sub] at he
  rcases hj.eq_or_lt with rfl|hlt
  · linarith [abs_nonneg (a ⬝ᵥ z j)]
  · linarith [aux _ (hpre j hlt a),abs_nonneg (a ⬝ᵥ (v n-z n))]

-- main.tex 643–655. Propagate the update bound for all lags into the exit metric.
theorem lag_uniform (A M H : ℕ → Mat d) (v e z : ℕ → Vec d) (lam w ε : ℕ → ℝ)
    (s δ K L ρ : ℝ) (n j k q : ℕ) (hkj : k ≤ j) (hjn : j ≤ n) (hq : j ≤ k+q)
    (hs : 2 < s) (hd : 0 ≤ δ) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hr : 0 < ρ) (hr1 : ρ < 1) (ha : ∀ i, 0 ≤ lam i)
    (hp : ∀ i, (H i).PosSemidef)
    (hu : ∀ i, H (i+1) = ρ • H i + vecMulVec (z (i+1)) (z (i+1)) +
        (L*lam i^s) • (1 : Mat d))
    (hv : ∀ i < n, (A (i+1)).PosDef ∧ (M (i+1)).PosDef ∧
       (∀ x, (1/2:ℝ)*energy (A (i+1)) x ≤ energy (M (i+1)) x) ∧
       (∀ l ≤ i, i ≤ l+q → ∀ x, x ⬝ᵥ (vecMulVec (v l) (v l) *ᵥ x) ≤ K*energy (H i) x) ∧
       e (i+1) = e i + (ε i+w i) • ((M (i+1))⁻¹ *ᵥ v i) ∧
       lam i^(1+s/2) = trace ((A (i+1))⁻¹ * H i) ∧
       lam i * |w i| ≤ δ * Real.sqrt L ∧ lam i * |ε i| ≤ δ * Real.sqrt L)
    (a : Vec d) (h : energy (H n) a = 1) (r : Fin d) :
    |a r * ((e j-e k) ⬝ᵥ v k)| ≤
      q * (4*K*δ*(((Real.sqrt ρ)^(n-j))⁻¹ * ((Real.sqrt ρ)^q)⁻¹)) := by
  have hq' : ((j-k:ℕ):ℝ) ≤ (q:ℝ) := by exact_mod_cast (by omega : j-k ≤ q)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hq' (by positivity))
  apply lag A M H v e lam w ε s δ K L _ _ k j hkj hs hd hk
  intro i hi hj
  obtain ⟨hA,hM,hc,hrw,he,hlam,hw,hε⟩ := hv i (by omega)
  refine ⟨hA,hM,hp i,hc,fun l h1 h2 => hrw l h2 (by omega),he,ha i,hlam,?_,hw,hε⟩
  exact (scaled ρ L s (lam i) (a r) hr hl (ha i) _
    ((propagation H z lam ρ L s hr.le hl ha hp hu a i n (by omega) r).trans h.le)).trans
      (short ρ hr hr1 _ _ _ (by omega))

-- main.tex 641–645. Negative indices, with both history contributions.
theorem history (q : ℕ) (H : ℕ → Mat d) (a e Y : Vec d) (δ ρ U : ℝ)
    (hr : 0 < ρ) (hr1 : ρ < 1) (hd : 0 ≤ δ)
    (hstep : ∀ j, ρ * energy (H j) a ≤ energy (H (j+1)) a)
    (h0 : ∀ k, U^2 * (a k)^2 ≤ energy (H 0) a)
    (he : ∀ k, |e k| ≤ δ) (hy : ∀ k, |Y k| ≤ U)
    (n j : ℕ) (hj : j ≤ q) (ha : energy (H n) a = 1) :
    let R := ((Real.sqrt ρ)^(n-j))⁻¹ * ((Real.sqrt ρ)^q)⁻¹
    |a ⬝ᵥ Y| ≤ d * R ∧ ∀ i, |a i * (e ⬝ᵥ Y)| ≤ d * δ * R := by
  intro R
  have haux (k) : |a k| * U ≤ R := by
    refine le_trans ?_ (short ρ hr hr1 n (n-j) q (by omega))
    rw [← one_div,le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,mul_pow,sq_abs,← pow_mul,Nat.mul_comm _ 2,pow_mul,Real.sq_sqrt hr.le,
      mul_comm ((a k)^2),mul_comm _ (ρ^n),one_pow]
    have ht := move H a ρ hr hstep 0 n (Nat.zero_le _)
    rw [Nat.sub_zero] at ht
    exact (mul_le_mul_of_nonneg_left (h0 k) (by positivity)).trans (ht.trans ha.le)
  constructor
  · have hb (k) : |a k * Y k| ≤ R := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hy k) (abs_nonneg _)).trans (haux k)
    simpa [dotProduct] using (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
      (Finset.sum_le_sum (s:=Finset.univ) fun k _ => hb k)
  · intro i
    have hb (k) : |a i * (e k * Y k)| ≤ δ*R := by
      rw [abs_mul,abs_mul,mul_left_comm]
      exact mul_le_mul (he k) ((mul_le_mul_of_nonneg_left (hy k) (abs_nonneg _)).trans (haux i))
        (by positivity) hd
    rw [dotProduct,Finset.mul_sum,mul_assoc]
    simpa using (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
      (Finset.sum_le_sum (s:=Finset.univ) fun k _ => hb k)

-- main.tex 637–662. Combine the physical residual identity, the uniform lag
-- estimate and the initial history bound. Constants are independent of time.
theorem uniform (q : ℕ) (θ : Vec (0+(q+1))) (s : ClosedState 0 q) (r w : ℕ → ℝ)
    (hg : θ (Fin.natAdd 0 0) ≠ 0)
    (H A : ℕ → Mat (0+(q+1))) (lam : ℕ → ℝ) (ν δ K L ρ U : ℝ)
    (hs : 2 < ν) (hd : 0 ≤ δ) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hr : 0 < ρ) (hr1 : ρ < 1) (ha : ∀ i, 0 ≤ lam i)
    (hp : ∀ i, (H i).PosSemidef) (n : ℕ) :
    let u : ClosedState 0 q := ((θ,s.1.2),s.2)
    let v := closedTrajectory 0 q θ s r w
    let z := closedTrajectory 0 q θ u r 0
    let D := fun i => v i - z i
    let M := fun i => (closedRun 0 q θ s r w i).1.2
    let e := fun i => (closedRun 0 q θ s r w i).1.1 - θ
    let ε := closedResidual 0 q θ s r w
    let B := Polynomial.ofFn (q+1) (trueInputCoefficients 0 q θ)
    let b := ((Real.sqrt ρ)^q)⁻¹
    let d := ((0+(q+1):ℕ) : ℝ)
    (∀ j ≤ n, closedGain 0 q (closedRun 0 q θ s r w j) ≠ 0) →
    (∀ i, H (i+1) = ρ • H i + vecMulVec (z (i+1)) (z (i+1)) +
        (L*lam i^ν) • (1 : Mat (0+(q+1)))) →
    (∀ j a, ρ * energy (H j) a ≤ energy (H (j+1)) a) →
    (∀ j a, (a ⬝ᵥ z j)^2 ≤ energy (H j) a) →
    (∀ j < n, ∀ a, (a ⬝ᵥ D j)^2 ≤ energy (H j) a) →
    (∀ j ≤ n, ∀ k, |e j k| ≤ δ) →
    (∀ a k, U^2 * (a k)^2 ≤ energy (H 0) a) →
    (∀ j, ∀ i : Fin (0+(q+1)), j < i.val → ∀ k, |past q θ s r w j i k| ≤ U) →
    (∀ i < n, (A (i+1)).PosDef ∧ (M (i+1)).PosDef ∧
       (∀ x, (1/2:ℝ)*energy (A (i+1)) x ≤ energy (M (i+1)) x) ∧
       (∀ l ≤ i, i ≤ l+q → ∀ x, x ⬝ᵥ (vecMulVec (v l) (v l) *ᵥ x) ≤ K*energy (H i) x) ∧
       e (i+1) = e i + (ε i+w i) • ((M (i+1))⁻¹ *ᵥ v i) ∧
       lam i^(1+ν/2) = trace ((A (i+1))⁻¹ * H i) ∧
       lam i * |w i| ≤ δ * Real.sqrt L ∧ lam i * |ε i| ≤ δ * Real.sqrt L) →
    ∀ a, energy (H n) a = 1 → ∀ j ≤ n,
    |PowerSeries.coeff j ((B : PowerSeries ℝ)*PowerSeries.mk (fun t => a ⬝ᵥ D t))| ≤
      d*δ*((Real.sqrt ρ)^(n-j))⁻¹ * ((2+2*d+q*(4*K))*b + |a ⬝ᵥ D n|) := by
  intro u v z D M e ε B b d hgain hu hstep hz hpre he h0 hhist hv a han j hj
  let R := ((Real.sqrt ρ)^(n-j))⁻¹ * b
  let W := (2+d)*R + |a ⬝ᵥ D n|
  let P := d*δ*R + q*(4*K*δ*R)
  have hR : 0 ≤ R := by unfold R b; positivity
  have hD : 0 ≤ d := by unfold d; positivity
  have hn (i : Fin (0+(q+1))) (hi : j < i.val) :=
    history q H a (e j) (past q θ s r w j i) δ ρ U hr hr1 hd (fun t => hstep t a)
      (h0 a) (he j hj) (hhist j i hi) n j (by omega) han
  refine (physical_bound q θ s r w hg a j (fun t ht => hgain t (ht.trans hj))
    δ W P hd (he j hj) ?_ ?_ ?_).trans ?_
  · intro i
    by_cases hi : i.val ≤ j
    · rw [past_row q θ s r w j i hi]
      refine (rows H v z ρ hr hstep hz n hpre a han _ (Nat.sub_le j i.val |>.trans hj)).trans ?_
      have hx : ((Real.sqrt ρ)^(n-(j-i.val)))⁻¹ ≤ R := short ρ hr hr1 _ _ _ (by omega)
      unfold W D
      linarith [mul_nonneg hD hR]
    · unfold W
      exact (hn i (by omega)).1.trans (by change d*R ≤ _; linarith [abs_nonneg (a ⬝ᵥ D n)])
  · intro i hi
    rw [past_row q θ s r w j i hi]
    refine (lag_uniform A M H v e z lam w ε ν δ K L ρ n j _ q (Nat.sub_le j i.val)
      hj (by omega) hs hd hk hl hr hr1 ha hp hu hv a han i).trans ?_
    exact le_add_of_nonneg_left (by positivity)
  · intro i hi
    exact ((hn i hi).2 i).trans (le_add_of_nonneg_right (by positivity))
  · have ht : 1 ≤ ((Real.sqrt ρ)^(n-j))⁻¹ := one_le_inv₀ (by positivity) |>.mpr
      (pow_le_one₀ (Real.sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt hr1.le))
    change d * (δ * W + P) ≤ _
    unfold W P R
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ d*δ*|a ⬝ᵥ D n| by positivity)]


open Polynomial GramCov.SourceWeak
-- main.tex 657–662. Absorb an arbitrary prefactor without changing the target.
theorem inverse_scaled (B : ℝ[X]) (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z B ≠ 0) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
      ∀ (D : PowerSeries ℝ) (n : ℕ) (M δ D0 : ℝ), 0 ≤ M → 0 < δ → 0 ≤ D0 →
      (∀ i ≤ n, ρ^i * |PowerSeries.coeff (n-i) ((B : PowerSeries ℝ)*D)| ≤
        D0 * (Real.sqrt ρ)^i * (M + |PowerSeries.coeff n D|)) →
      C*D0 ≤ 1/2 → C*D0*M ≤ Real.sqrt δ/2 →
      |PowerSeries.coeff n D| ≤ Real.sqrt δ := by
  obtain ⟨c,_,_,⟨ρ,K,hρ,hρ1,hK,hc⟩,hinv⟩ := minimum_phase_causal_inverse B hB
  have hr : Real.sqrt ρ < 1 := by simpa using Real.sqrt_lt_sqrt hρ.le hρ1
  let C := K * (1 - Real.sqrt ρ)⁻¹
  have hC : 0 < C := mul_pos hK (inv_pos.mpr (sub_pos.mpr hr))
  refine ⟨ρ,C,hρ,hρ1,hC,?_⟩
  intro D n M δ D0 hM _hδ hd hb hs ht
  let E := (B : PowerSeries ℝ)*D
  let R := M + |PowerSeries.coeff n D|
  have hR : 0 ≤ R := add_nonneg hM (abs_nonneg _)
  have he : PowerSeries.mk c * E = D := by
    unfold E
    rw [← mul_assoc,mul_comm (PowerSeries.mk c),hinv,one_mul]
  have h : |PowerSeries.coeff n D| ≤ C*D0*R := by
    calc
      _ = |PowerSeries.coeff n (PowerSeries.mk c * E)| := by rw [he]
      _ ≤ ∑ i ∈ Finset.range (n+1), |c i * PowerSeries.coeff (n-i) E| := by
        rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp only [PowerSeries.coeff_mk]
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (n+1), (Real.sqrt ρ)^i * (K*D0*R) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)).trans ?_
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left (hb i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) hK.le).trans
          (by unfold R; exact le_of_eq (by ring))
      _ ≤ C*D0*R := by
        rw [← Finset.sum_mul]
        have hh := hasSum_geometric_of_lt_one (Real.sqrt_nonneg ρ) hr
        have hg := hh.summable.sum_le_tsum
          (Finset.range (n+1)) (fun i _ => pow_nonneg (Real.sqrt_nonneg _) i)
        rw [hh.tsum_eq] at hg
        exact (mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ K*D0*R)).trans
          (by unfold C; exact le_of_eq (by ring))
  unfold R at h
  linarith [mul_le_mul_of_nonneg_right hs (abs_nonneg (PowerSeries.coeff n D))]

-- main.tex 657–662. Normalize in the terminal metric.
theorem exclude_scaled (B : Polynomial ℝ) (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z B ≠ 0) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
      ∀ (n : ℕ) (δ M : ℝ) (H : Mat d) (x : ℕ → Vec d), 0 < δ → 0 ≤ M →
      C*(d*δ) ≤ 1/2 → C*(d*δ)*M ≤ Real.sqrt δ/2 → H.PosDef →
      (∀ a : Vec d, a ⬝ᵥ (H *ᵥ a) = 1 →
        ∀ i ≤ n, ρ^i * |PowerSeries.coeff (n-i) ((B : PowerSeries ℝ)*
          PowerSeries.mk (fun t => a ⬝ᵥ x t))| ≤
            d*δ*(Real.sqrt ρ)^i*(M + |a ⬝ᵥ x n|)) →
      ∀ v : Vec d, (v ⬝ᵥ x n)^2 ≤ δ*(v ⬝ᵥ (H *ᵥ v)) := by
  obtain ⟨ρ,C,hr,hr1,hc,h⟩ := inverse_scaled B hB
  refine ⟨ρ,C,hr,hr1,hc,?_⟩
  intro n δ M H x hd hm hs ht hp hb v
  by_cases hv : v = 0
  · simp [hv]
  let r := Real.sqrt (v ⬝ᵥ (H *ᵥ v))
  have hpos : 0 < v ⬝ᵥ (H *ᵥ v) := by simpa using hp.2 v hv
  have hrp : 0 < r := Real.sqrt_pos.mpr hpos
  have he : r^2 = v ⬝ᵥ (H *ᵥ v) := Real.sq_sqrt hpos.le
  let a := r⁻¹ • v
  have ha : a ⬝ᵥ (H *ᵥ a) = 1 := by
    simp only [a,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,← he]
    field_simp
  have hu := h (PowerSeries.mk (fun t => a ⬝ᵥ x t)) n M δ (d*δ) hm hd (by positivity)
    (by simpa using hb a ha) hs ht
  rw [PowerSeries.coeff_mk] at hu
  have hy := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,Real.sq_sqrt hd.le,show a = r⁻¹ • v from rfl,smul_dotProduct,smul_eq_mul,mul_pow,inv_pow,inv_mul_le_iff₀ (by positivity)] at hy
  rw [← he,mul_comm δ]
  exact hy


-- main.tex 657–662. Preserve the original threshold despite the dimension factor.
theorem absorb (B : Polynomial ℝ) (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z B ≠ 0) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
      ∀ (δ M : ℝ) (H : ℕ → Mat d) (x : ℕ → Vec d), 0 < δ → 0 ≤ M →
      C*(d*δ) ≤ 1/2 → C*(d*δ)*M ≤ Real.sqrt δ/2 → (∀ n, (H n).PosDef) →
      (∀ n, (∀ j < n, ∀ v, (v ⬝ᵥ x j)^2 ≤ δ*(v ⬝ᵥ (H j *ᵥ v))) →
        ∀ a : Vec d, a ⬝ᵥ (H n *ᵥ a) = 1 → ∀ i ≤ n,
        ρ^i * |PowerSeries.coeff (n-i) ((B : PowerSeries ℝ)*
          PowerSeries.mk (fun t => a ⬝ᵥ x t))| ≤
            d*δ*(Real.sqrt ρ)^i*(M + |a ⬝ᵥ x n|)) →
      ∀ n, ∀ v : Vec d, (v ⬝ᵥ x n)^2 ≤ δ*(v ⬝ᵥ (H n *ᵥ v)) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,h⟩ := exclude_scaled (d:=d) B hB
  refine ⟨ρ,C,hρ,hρ1,hC,?_⟩
  intro δ M H x hd hm hs ht hp hb n
  induction n using Nat.strong_induction_on with
  | h n ih => exact h n δ M (H n) x hd hm hs ht (hp n) (hb n ih)


-- main.tex 657–662. Convert the lag-weighted projection from uniform to absorb.
theorem weight (ρ D M y x : ℝ) (hr : 0 < ρ) (n i : ℕ) (hi : i ≤ n)
    (h : |y| ≤ D*((Real.sqrt ρ)^(n-(n-i)))⁻¹ * (M+|x|)) :
    ρ^i * |y| ≤ D*(Real.sqrt ρ)^i*(M+|x|) := by
  rw [show n-(n-i)=i by omega] at h
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hr.le i)).trans_eq ?_
  have he : ρ^i = ((Real.sqrt ρ)^i)^2 := by
    rw [← pow_mul,Nat.mul_comm i 2,pow_mul,Real.sq_sqrt hr.le]
  rw [he]
  field_simp
end TAC.Fir8
