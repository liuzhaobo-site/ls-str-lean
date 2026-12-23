import TAC.Fir8
namespace TAC.Fir8
open Paper002 Matrix TAC.FirNew GramCov.GrowthState TAC.FirActual
set_option maxHeartbeats 1600000

-- main.tex 637–662. Only use the error bound through the first exit.
theorem physical (q : ℕ) (θ : Vec (0+(q+1)))
    (hg : θ (Fin.natAdd 0 0) ≠ 0)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z
      (Polynomial.ofFn (q+1) (trueInputCoefficients 0 q θ)) ≠ 0) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
    ∀ (s : ClosedState 0 q) (r w : ℕ → ℝ)
    (H A : ℕ → Mat (0+(q+1))) (lam : ℕ → ℝ) (ν δ K L U : ℝ),
    let u : ClosedState 0 q := ((θ,s.1.2),s.2)
    let v := closedTrajectory 0 q θ s r w
    let z := closedTrajectory 0 q θ u r 0
    let D := fun i => v i - z i
    let M := fun i => (closedRun 0 q θ s r w i).1.2
    let e := fun i => (closedRun 0 q θ s r w i).1.1 - θ
    let ε := closedResidual 0 q θ s r w
    let b := ((Real.sqrt ρ)^q)⁻¹
    let d := ((0+(q+1):ℕ) : ℝ)
    let Q := (2+2*d+q*(4*K))*b
    let P := fun n => ∀ j < n, ∀ a, (a ⬝ᵥ D j)^2 ≤ δ*energy (H j) a
    2 < ν → 0 < δ → δ ≤ 1 → 0 ≤ K → 0 ≤ L →
    C*(d*δ) ≤ 1/2 → C*(d*δ)*Q ≤ Real.sqrt δ/2 →
    s.1.2.PosDef → (∀ i, 0 ≤ lam i) → (∀ i, (H i).PosDef) →
    (∀ j, closedGain 0 q (closedRun 0 q θ s r w j) ≠ 0) →
    (∀ i, H (i+1) = ρ • H i + vecMulVec (z (i+1)) (z (i+1)) +
        (L*lam i^ν) • (1 : Mat (0+(q+1)))) →
    (∀ j a, ρ * energy (H j) a ≤ energy (H (j+1)) a) →
    (∀ j a, (a ⬝ᵥ z j)^2 ≤ energy (H j) a) →
    (∀ a k, U^2 * (a k)^2 ≤ energy (H 0) a) →
    (∀ j, ∀ i : Fin (0+(q+1)), j < i.val → ∀ k, |past q θ s r w j i k| ≤ U) →
    (∀ n, P n → ∀ k, |e n k| ≤ δ) →
    (∀ i, P (i+1) → (A (i+1)).PosDef ∧
       (∀ x, (1/2:ℝ)*energy (A (i+1)) x ≤ energy (M (i+1)) x) ∧
       (∀ l ≤ i, i ≤ l+q → ∀ x, x ⬝ᵥ (vecMulVec (v l) (v l) *ᵥ x) ≤ K*energy (H i) x) ∧
       lam i^(1+ν/2) = trace ((A (i+1))⁻¹ * H i) ∧
       lam i * |w i| ≤ δ * Real.sqrt L ∧ lam i * |ε i| ≤ δ * Real.sqrt L) →
    ∀ n, ∀ a, (a ⬝ᵥ D n)^2 ≤ δ*energy (H n) a := by
  obtain ⟨ρ,C,hr,hr1,hc,hh⟩ := absorb (d:=0+(q+1)) _ hB
  refine ⟨ρ,C,hr,hr1,hc,?_⟩
  intro s r w H A lam ν δ K L U u v z D M e ε b d Q P hs hd hd1 hk hl h1 h2 hi ha hp hgain hu hstep hz h0 hhist he hv
  apply hh δ Q H D hd (by unfold Q b d; positivity) h1 h2 hp
  intro n hn a han i hi'
  apply weight ρ (d*δ) Q _ _ hr n i hi'
  refine uniform q θ s r w hg H A lam ν δ K L ρ U hs hd.le hk hl hr hr1 ha
    (fun j => (hp j).posSemidef) n (fun j _ => hgain j) hu hstep hz ?_ ?_ h0 hhist ?_ a han _ (Nat.sub_le _ _)
  · intro j hj x
    exact (hn j hj x).trans (mul_le_of_le_one_left (by simpa [energy] using (hp j).posSemidef.2 x) hd1)
  · exact fun j hj => he j (fun k hk => hn k (hk.trans_le hj))
  · intro j hj
    obtain ⟨hj1,hj2,hj3,hj4⟩ := hv j (fun k hk => hn k (hk.trans_le hj))
    have hpos := closed_information_positive 0 q θ s hi r w
    exact ⟨hj1,hpos _,hj2,hj3,actual_update 0 q θ _ (hpos j) (hgain j) (r j) (w j),hj4⟩
end TAC.Fir8
