import TAC.Energy11
namespace TAC
open Paper002 Paper002.Moment Paper002.Moment.BurstWindow Matrix Finset GramCov.NoiseSquare
set_option maxHeartbeats 2500000
variable (p q : ℕ) (θ : Vec (p+(q+1)))

-- main.tex 315–328, 342–377. Bounds at every finite stopped prefix, including the exit.
theorem sharp12
    (hB : ∀z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q θ)).map Complex.ofRealHom).eval z≠0)
    (k : ℕ) (Y σ ν C : ℝ) (hC : 0 ≤ C) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ∀ (s : ClosedState p q), s.1.2.PosDef →
    ∀ (r w c : ℕ → ℝ), (∀ j, |r j| ≤ Y) → ∀ L : ℕ, 1 ≤ L →
    (∀ x, (L:ℝ)*coordinateSquare x ≤ energy s.1.2 x) →
    coordinateSquare (closedTrajectory p q θ s r w 0) ≤ L →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → δ ≤ ε →
    energy s.1.2 (s.1.1-θ) ≤ (δ/4)^4*L/16 →
    (∀ t, |∑ j ∈ range t, (w j^2-σ^2)| ≤ (δ/4)^2*((L:ℝ)+t)) →
    (∀ j, closedGain p q (closedRun p q θ s r w j) ≠ 0) →
    mixed11 p q θ s r w c k L σ ν C (δ/4) → two11 p q θ s r w c L (δ/4) →
    bounds11 p q θ s r w c L (2*δ) D ∧
    (let run := closedRun p q θ s r w
     let h := fun i => leverage (run i).1.2 (closedTrajectory p q θ s r w i)
     let A := comparison9 p q θ s r L
     ∀ t, (∀ i < t, h i < 2*δ ∧ energy (A i) ((run i).1.1-θ) < (2*δ)^2*clock9 L i/4) →
       energy (A t)⁻¹ ((run t).1.2 *ᵥ ((run t).1.1-θ)) ≤ (δ/2)^4*clock9 L t) := by
  obtain ⟨ε,H,hε,hH,hlog⟩ := stopped_log11 p q θ hB Y σ
  let a := min (ν/2) 2
  let M := centeredMomentConstant (σ^2) a * (1+k)
  have hm : 0 ≤ M := by unfold M centeredMomentConstant; positivity
  let B := (σ^2 + M)*(2*H)
  let R := 16+4*B
  let P := 1+(1+C)*σ^2*R
  let D := 1+B+C*R+P^2+R
  have hb : 0 ≤ B := by unfold B; positivity
  have hr0 : 0 < R := by unfold R; positivity
  have hp : 0 < P := by unfold P; positivity
  refine ⟨min (min (ε/2) (1/2)) (1/(4*P)),D,by positivity,by unfold D; positivity,?_⟩
  intro s hi r w c hr L hL hlo hv δ hd hd1 hs hV hw hg hu ht
  have hd2 : 2*δ ≤ 1 := by linarith [((le_min_iff.mp hs).1.trans (min_le_right _ _))]
  have hε' : 2*δ ≤ ε := by linarith [((le_min_iff.mp hs).1.trans (min_le_left _ _))]
  let run := closedRun p q θ s r w
  let h := fun i => leverage (run i).1.2 (closedTrajectory p q θ s r w i)
  let e := closedResidual p q θ s r w
  let d := perturb11 p q θ c e
  let A := comparison9 p q θ s r L
  have aux (t : ℕ)
      (hstop : ∀ i < t, h i < 2*δ ∧ energy (A i) ((run i).1.1-θ) < (2*δ)^2*clock9 L i/4) :
      (∑ j ∈ range t, h j * w j^2) ≤ D*clock9 L t ∧
      (∑ j ∈ range t, coordinateSquare (d j)) ≤ D*clock9 L t ∧
      coordinateSquare (∑ j ∈ range t, w j • d j) ≤ D*(2*δ)^6*(clock9 L t)^2 ∧
      energy (A t)⁻¹ ((run t).1.2 *ᵥ ((run t).1.1-θ)) ≤ (δ/4)^4*clock9 L t ∧
      (∑ j ∈ range t, e j^2) ≤ D*clock9 L t := by
    have hd4 : 0 ≤ δ/4 := by positivity
    have hd4' : δ/4 ≤ 1 := by linarith
    have hℓ := ((clock_bounds L).2 t).1
    have hl := (Nat.cast_nonneg L : (0:ℝ) ≤ L).trans hℓ
    have h3 : (δ/4)^3 ≤ 1 := pow_le_one₀ hd4 hd4'
    have h4 : (δ/4)^4 ≤ 1 := pow_le_one₀ hd4 hd4'
    have hx := hlog s hi r w hr L t hL hlo hv (2*δ) (by positivity) hd2 hε'
      ((hw t).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hd4 (show δ/4 ≤ 2*δ by linarith) 2) (by positivity))) (fun j _ => hg j) (fun j hj => (hstop j hj).2)
    have hb' : (σ^2+(δ/4)^3*M)*(2*Real.log ((run t).1.2.det / s.1.2.det)) ≤ B*clock9 L t := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2))
        (show 0 ≤ σ^2+(δ/4)^3*M by positivity)).trans ?_
      unfold B
      rw [mul_assoc (σ^2+M),mul_assoc (2:ℝ)]
      exact mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_of_le_one_left hm h3)) (by positivity)
    obtain ⟨h1,h2,h5,h6⟩ := hu t (fun j hj => (hstop j hj).1.le.trans hd2)
    have hV' : energy (run 0).1.2 ((run 0).1.1-θ) ≤ (δ/4)^4*L/16 := hV
    have hn : 0 ≤ energy (run t).1.2 ((run t).1.1-θ) := by
      simpa [energy,run] using (closed_information_positive p q θ s hi r w t).posSemidef.2 ((run t).1.1-θ)
    have h3' : (δ/4)^3*(L:ℝ) ≤ clock9 L t :=
      (mul_le_of_le_one_left (Nat.cast_nonneg L) h3).trans hℓ
    have h4' : (δ/4)^4*(L:ℝ) ≤ clock9 L t :=
      (mul_le_of_le_one_left (Nat.cast_nonneg L) h4).trans hℓ
    have he : (∑ j ∈ range t, e j^2) ≤ R * clock9 L t := by
      unfold R
      linarith only [h6,hV',hn,h3',h4',hl,hb']
    have hm' : ‖WithLp.toLp 2 (∑ j ∈ range t, w j • d j)‖ ≤ (δ/4)^3*(P*clock9 L t) := by
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      unfold P
      rw [add_mul (1:ℝ) ((1+C)*σ^2*R),one_mul,mul_assoc ((1+C)*σ^2)]
      exact add_le_add hℓ (mul_le_mul_of_nonneg_left he (by positivity))
    have hm'' : ‖WithLp.toLp 2 (∑ j ∈ range t, w j • d j)‖ ≤ (δ/4)^2*clock9 L t/4 := by
      have ht' := (le_div_iff₀ (by positivity : 0 < 4*P)).mp ((le_min_iff.mp hs).2)
      have ht4 : (δ/4)*(4*P) ≤ 1 := by linarith only [ht']
      linarith only [hm',mul_le_mul_of_nonneg_right ht4 (mul_nonneg (sq_nonneg (δ/4)) hl)]
    refine ⟨?_,?_,?_,normal_score11 p q θ s hi c r w L t (δ/4) hV (ht t).1 hm'',?_⟩
    · have hle : 1+B ≤ D := by unfold D; linarith [mul_nonneg hC hr0.le,sq_nonneg P]
      exact h5.trans ((add_le_add h3' hb').trans (by
        rw [← one_add_mul]
        exact mul_le_mul_of_nonneg_right hle hl))
    · simp_rw [coordinate_square_euclidean]
      have hle : C*R ≤ D := by unfold D; linarith [sq_nonneg P]
      refine h2.trans ((mul_le_mul_of_nonneg_left he hC).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle hl
    · rw [coordinate_square_euclidean]
      refine (pow_le_pow_left₀ (norm_nonneg _) hm' 2).trans (le_trans ?_
        (show D*(δ/4)^6*(clock9 L t)^2 ≤ D*(2*δ)^6*(clock9 L t)^2 from
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hd4 (by linarith) _) (by unfold D; positivity)) (sq_nonneg _)))
      have hle : P^2 ≤ D := by unfold D; linarith [mul_nonneg hC hr0.le]
      linarith only [mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (δ/4)^6*(clock9 L t)^2)]
    · exact he.trans (mul_le_mul_of_nonneg_right (by unfold D; linarith [mul_nonneg hC hr0.le,sq_nonneg P]) hl)
  have weaken (t : ℕ) (b : ℝ) (hb : δ/4 ≤ b) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (show 0 ≤ δ/4 by positivity) hb 4)
      ((Nat.cast_nonneg L).trans ((clock_bounds L).2 t).1)
  constructor
  · intro t hx
    obtain ⟨a,b,c,d,e⟩ := aux t hx
    exact ⟨a,b,c,d.trans (weaken t _ (by linarith)),e⟩
  · intro _ _ _ t hx
    exact (aux t hx).2.2.2.1.trans (weaken t _ (by linarith))
end TAC
