import Paper.EnergyControl
import Paper.JointRemainder

set_option autoImplicit false
open Real Matrix Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.LocalEnergy

theorem actual_ce_residual_square (p q : ℕ) (truth : Vec (p+(q+1)))
    (s : Paper002.ClosedState p q) (r δ : ℝ) (hδ : 0≤δ)
    (hgain : Paper002.closedGain p q s≠0)
    (herror : ‖WithLp.toLp 2 (s.1.1-truth)‖≤δ) :
    (Paper002.closedPhi p q s r ⬝ᵥ truth-r)^2≤
      δ^2*coordinateSquare (Paper002.closedPhi p q s r) := by
  have he := Paper002.closed_ce p q s r hgain
  have hc := GramCov.dot_square_le_energy (Paper002.closedPhi p q s r) (truth-s.1.1)
  have hsym : (∑ i, (truth-s.1.1) i^2)=coordinateSquare (s.1.1-truth) := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [Pi.sub_apply]
    ring
  have hnorm : coordinateSquare (s.1.1-truth)≤δ^2 := by
    rw [coordinate_square_euclidean]
    nlinarith [norm_nonneg (WithLp.toLp 2 (s.1.1-truth))]
  rw [dotProduct_sub,he,hsym] at hc
  have hphi : 0≤(∑ i, (Paper002.closedPhi p q s r i)^2) :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (Paper002.closedPhi p q s r i))
  have hh := mul_le_mul_of_nonneg_left hnorm hphi
  exact hc.trans (by simpa only [coordinateSquare,mul_comm] using hh)

theorem stable_energy_absorption (E E' f C ρ a : ℝ)
    (hE : 0≤E) (hE' : 0≤E') (hf : 0≤f) (hC : 0<C)
    (hρ : 0≤ρ) (hρ1 : ρ<1) (ha : 0≤a) (hasmall : a≤(1-ρ)/4)
    (hstep : E'≤ρ*E+a*(E+E')+C*f) :
    E'≤((1+ρ)/2)*E+2*C*f := by
  have ha1 : a≤1/4 := by linarith
  have hcoeff : ρ+a≤((1+ρ)/2)*(1-a) := by
    nlinarith [mul_nonneg ha (show 0≤1-ρ by linarith)]
  have hmul := mul_le_mul_of_nonneg_right hcoeff hE
  have hforce : C*f≤(1-a)*(2*C*f) := by
    nlinarith [mul_nonneg hC.le hf]
  have hsmall : 0<1-a := by linarith
  nlinarith only [hstep,hmul,hforce,hsmall]

theorem actual_common_stable_energy (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ, ‖z‖≤1 →
      ((Polynomial.ofFn (q+1) (GramCov.GrowthState.trueInputCoefficients p q truth)).map
        Complex.ofRealHom).eval z≠0) :
    ∃ M δ C κ : ℝ,1≤M ∧ 0<δ ∧ 0<C ∧ 0<κ ∧ κ<1 ∧
      ∀ (s : Paper002.ClosedState p q) (r w : ℝ),
      Paper002.closedGain p q s≠0 → ‖WithLp.toLp 2 (s.1.1-truth)‖≤δ →
      GramCov.GrowthState.trueplantStateEnergy p q truth hB M (Paper002.closedStep p q truth s r w)≤
        κ*GramCov.GrowthState.trueplantStateEnergy p q truth hB M s+C*(r^2+w^2) := by
  obtain ⟨M,C,ρ,hM,hC,hρ,hρ1,hphysical,hstep⟩ :=
    GramCov.GrowthState.trueplant_energy_exists p q truth hB
  let B : ℝ := ((2 : ℝ)^p)^2
  have hB0 : 0<B := by dsimp [B]; positivity
  let δ : ℝ := min 1 ((1-ρ)/(8*C*B))
  have hden : 0<8*C*B := by positivity
  have hδ : 0<δ := lt_min zero_lt_one (div_pos (by linarith) hden)
  have hδ1 : δ≤1 := min_le_left _ _
  have hδbound : (8*C*B)*δ≤1-ρ := by
    have h := (le_div_iff₀ hden).mp (min_le_right (1 : ℝ) ((1-ρ)/(8*C*B)))
    nlinarith
  have hsmall : C*B*δ^2≤(1-ρ)/4 := by
    have hh : δ^2≤δ := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hh (mul_nonneg hC.le hB0.le)
    nlinarith
  refine ⟨M,δ,2*C,(1+ρ)/2,hM,hδ,by positivity,by positivity,by linarith,?_⟩
  intro s r w hgain herror
  let E := GramCov.GrowthState.trueplantStateEnergy p q truth hB M s
  let E' := GramCov.GrowthState.trueplantStateEnergy p q truth hB M (Paper002.closedStep p q truth s r w)
  have hE : 0≤E := GramCov.GrowthState.trueplant_energy_nonnegative p q truth hB M s
  have hE' : 0≤E' := GramCov.GrowthState.trueplant_energy_nonnegative p q truth hB M _
  have hreg : coordinateSquare (Paper002.closedPhi p q s r)≤B*(E+E') :=
    GramCov.GrowthState.actual_regressor_two_energy_bound p q truth hB M hM s r w
  have hres := actual_ce_residual_square p q truth s r δ hδ.le hgain herror
  have herr := hres.trans (mul_le_mul_of_nonneg_left hreg (sq_nonneg δ))
  have hraw := hstep s r w
  have hinput : E'≤ρ*E+(C*B*δ^2)*(E+E')+C*(r^2+w^2) := by
    dsimp only [E,E'] at herr ⊢
    nlinarith [mul_le_mul_of_nonneg_left herr hC.le]
  exact stable_energy_absorption E E' (r^2+w^2) C ρ (C*B*δ^2) hE hE'
    (add_nonneg (sq_nonneg r) (sq_nonneg w)) hC hρ.le hρ1 (by positivity) hsmall hinput

theorem finite_energy_telescope (E f : ℕ → ℝ) (κ C : ℝ) (N : ℕ)
    (hstep : ∀ j<N,E (j+1)≤κ*E j+C*f j) :
    E N+(1-κ)*(∑ j ∈ Finset.range N,E j)≤E 0+C*∑ j ∈ Finset.range N,f j := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hi := ih (fun j hj => hstep j (by omega))
    have hs := hstep N (by omega)
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    nlinarith

theorem finite_regressor_energy {d : ℕ} (φ : ℕ → Vec d) (E f : ℕ → ℝ)
    (κ C B : ℝ) (hκ : 0≤κ) (hκ1 : κ<1) (hB : 0≤B) (hE : ∀ n,0≤E n)
    (N : ℕ) (hstep : ∀ j<N,E (j+1)≤κ*E j+C*f j)
    (hreg : ∀ j<N,coordinateSquare (φ j)≤B*(E j+E (j+1))) :
    regressorEnergy φ N≤1+(2*B/(1-κ))*(E 0+C*∑ j ∈ Finset.range N,f j) := by
  have hg : 0<1-κ := by linarith
  have ht := finite_energy_telescope E f κ C N hstep
  have hs := GramCov.GrowthState.shifted_energy_sum E N
  have hraw : (1-κ)*((∑ j ∈ Finset.range N,E j)+(∑ j ∈ Finset.range N,E (j+1)))≤
      2*(E 0+C*∑ j ∈ Finset.range N,f j) := by
    nlinarith [mul_nonneg (show 0≤1+κ by linarith) (hE N),mul_nonneg hg.le (hE 0)]
  have hbound : (∑ j ∈ Finset.range N,E j)+(∑ j ∈ Finset.range N,E (j+1))≤
      (2/(1-κ))*(E 0+C*∑ j ∈ Finset.range N,f j) := by
    rw [show (2/(1-κ))*(E 0+C*∑ j ∈ Finset.range N,f j)=
      (2*(E 0+C*∑ j ∈ Finset.range N,f j))/(1-κ) by ring]
    apply (le_div_iff₀ hg).mpr
    nlinarith only [hraw]
  have hr := Finset.sum_le_sum (fun j hj => hreg j (Finset.mem_range.mp hj))
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at hr
  have hmul := mul_le_mul_of_nonneg_left hbound hB
  dsimp only [regressorEnergy]
  calc
    _ ≤ 1+B*((2/(1-κ))*(E 0+C*∑ j ∈ Finset.range N,f j)) := add_le_add_left (hr.trans hmul) 1
    _ = _ := by ring

theorem actual_local_regressor_prefix (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ, ‖z‖≤1 →
      ((Polynomial.ofFn (q+1) (GramCov.GrowthState.trueInputCoefficients p q truth)).map
        Complex.ofRealHom).eval z≠0) :
    ∃ M δ K : ℝ,1≤M ∧ 0<δ ∧ 0<K ∧
      ∀ (s₀ : Paper002.ClosedState p q) (r w : ℕ → ℝ) (Y : ℝ) (N : ℕ),
      (∀ j<N,|r j|≤Y) →
      (∀ j<N,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w j)≠0) →
      (∀ j<N,‖WithLp.toLp 2 ((Paper002.closedRun p q truth s₀ r w j).1.1-truth)‖≤δ) →
      regressorEnergy (Paper002.closedTrajectory p q truth s₀ r w) N≤
        K*(1+GramCov.GrowthState.trueplantStateEnergy p q truth hB M s₀+
          Y^2*(N : ℝ)+∑ j ∈ Finset.range N,(w j)^2) := by
  obtain ⟨M,δ,C,κ,hM,hδ,hC,hκ,hκ1,hstep⟩ := actual_common_stable_energy p q truth hB
  let B : ℝ := ((2 : ℝ)^p)^2
  let D : ℝ := 2*B/(1-κ)
  let K : ℝ := 1+D+D*C
  have hB0 : 0<B := by dsimp [B];positivity
  have hg : 0<1-κ := by linarith
  have hD : 0<D := div_pos (mul_pos (by norm_num) hB0) hg
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨M,δ,K,hM,hδ,hK,?_⟩
  intro s₀ r w Y N hr hgain herror
  let E : ℕ → ℝ := fun j => GramCov.GrowthState.trueplantStateEnergy p q truth hB M
    (Paper002.closedRun p q truth s₀ r w j)
  let f : ℕ → ℝ := fun j => (r j)^2+(w j)^2
  have hE (j : ℕ) : 0≤E j := GramCov.GrowthState.trueplant_energy_nonnegative p q truth hB M _
  have hfinite := finite_regressor_energy (Paper002.closedTrajectory p q truth s₀ r w) E f
    κ C B hκ.le hκ1 hB0.le hE N
    (fun j hj => hstep _ (r j) (w j) (hgain j hj) (herror j hj))
    (fun j hj => GramCov.GrowthState.closed_regressor_two_energy_bound p q truth hB M hM s₀ r w j)
  have hRef : (∑ j ∈ Finset.range N,(r j)^2)≤Y^2*(N : ℝ) := by
    calc
      _ ≤ ∑ j ∈ Finset.range N,Y^2 := by
        apply Finset.sum_le_sum
        intro j hj
        have h := mul_self_le_mul_self (abs_nonneg (r j)) (hr j (Finset.mem_range.mp hj))
        simpa only [←pow_two,sq_abs] using h
      _ = _ := by simp [mul_comm]
  have hforce := mul_le_mul_of_nonneg_left hRef (mul_nonneg hD.le hC.le)
  have hKD : D≤K := by dsimp [K];nlinarith [mul_nonneg hD.le hC.le]
  have hKDC : D*C≤K := by dsimp [K];linarith
  have hK1 : 1≤K := by dsimp [K];nlinarith [mul_nonneg hD.le hC.le]
  have h0 := mul_le_mul_of_nonneg_right hKD (hE 0)
  have hr0 := mul_le_mul_of_nonneg_right hKDC (mul_nonneg (sq_nonneg Y) (Nat.cast_nonneg N))
  have hw0 := mul_le_mul_of_nonneg_right hKDC
    (Finset.sum_nonneg (fun j (_ : j∈Finset.range N) => sq_nonneg (w j)))
  change regressorEnergy _ N≤1+D*(E 0+C*∑ j ∈ Finset.range N,f j) at hfinite
  simp only [f,Finset.sum_add_distrib] at hfinite
  change regressorEnergy _ N≤K*(1+E 0+Y^2*(N : ℝ)+∑ j ∈ Finset.range N,(w j)^2)
  nlinarith only [hfinite,hforce,hK1,h0,hr0,hw0]

end GramCov.LocalEnergy
