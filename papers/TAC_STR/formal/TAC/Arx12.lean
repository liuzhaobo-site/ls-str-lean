import TAC.Joint12
import TAC.Entry12
namespace TAC
open Asymptotics Paper002 Paper002.Moment Paper002.Moment.BurstWindow MeasureTheory Filter Matrix Real Finset
open scoped ProbabilityTheory
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
universe u

-- Lemma 2, main.tex 196–206, 562–577. ARX, all deterministic restart times.
theorem arx_local12
    {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q : ℕ) (θ : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q θ)).map Complex.ofRealHom).eval z≠0)
    (s : Paper002.ClosedState p q) (hi : s.1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hm : ∀j,μ[w j|Paper002.fullReferenceFiltration r w hr hw j]=ᵐ[μ]fun _=>0)
    (hv : ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (hp : 0 < p) (k : ℕ) (hlev : ∀ᵐ ω ∂μ, ω ∈ levels μ r w hr hw ν k)
    (hd : ∀ᵐ ω ∂μ, ∀ j, closedGain p q
      (closedRun p q θ s (fun l => r l ω) (fun l => w l ω) j) ≠ 0)
    (Δ : ℝ) (hΔ : 0 < Δ) :
    let run := fun n ω => closedRun p q θ s (fun j => r j ω) (fun j => w j ω) n
    let v := fun ω => closedTrajectory p q θ s (fun j => r j ω) (fun j => w j ω)
    let V := fun ω n => energy (run n ω).1.2 ((run n ω).1.1-θ)
    let M := fun ω => information s.1.2 (v ω)
    let L := fun ω n => smallestEigenvalue (by omega) (M ω n)
      (information_positive_all _ (v ω) hi n).isHermitian
    let D := fun ω n => Real.log (1+‖GramCov.euclideanOperator (M ω n)‖ / L ω n)
    let ε := fun ω => closedResidual p q θ s (fun j => r j ω) (fun j => w j ω)
    let F := fullReferenceFiltration r w hr hw
    let err := fun n ω => ‖WithLp.toLp 2 ((run n ω).1.1-θ)‖
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ Δ^2/16 ∧ ∀ n : ℕ, ∀ᵐ ω ∂μ,
      1+V ω n+GuoBursts.physicalHistorySquare p q (run n ω)+D ω n ≤ a₀*L ω n →
      1/2 ≤ μ[({x | (∃ z : ℚ, (z:ℝ) < Δ ∧ ∀ i ≥ n, err i x ≤ z) ∧
        (fun t => ∑ j ∈ range t, ε x j^2) =O[atTop] (fun t => Real.log (t:ℝ))}.indicator
        (fun _ => (1:ℝ))) | F n] ω := by
  intro run v V M L D ε F err
  have hb : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z (impulseInputPolynomial p q θ) ≠ 0 := by
    intro z hz
    simpa only [Polynomial.eval_map,Polynomial.aeval_def,GramCov.GrowthState.trueInputCoefficients,
      input_polynomial_ofFn] using hB z hz
  have hg : θ (Fin.natAdd p 0) ≠ 0 := by
    have h0 := hb 0 (by simp)
    simpa [impulseInputPolynomial,Fin.sum_univ_succ] using h0
  -- Lemmas 4–6. All constants are chosen before the time and the stratum.
  obtain ⟨c,_,hc,_,hinv⟩ := GramCov.SourceWeak.minimum_phase_causal_inverse _ hb
  obtain ⟨C,K,b,R,hC,hK,hb',hR,hevent⟩ := joint11 p q θ hp hg c hc hinv hB μ s hi r w hr hw σ ν hν hσ k hm hv
  obtain ⟨α,U,hα,hU,hen⟩ := energy11 p q θ hB k k σ ν C hC
  obtain ⟨β,W,hβ,hW,hsum⟩ := sum11 p q hp θ hg hB c hc hinv k σ U hσ
  let Z := max (4*U) W
  have hz : 1 ≤ Z := hW.trans (le_max_right _ _)
  obtain ⟨H,J,Q,hH,hJ,hQ,hstop⟩ := stopped11 p q θ hB k b R Z hb' hR hz
  obtain ⟨P,hP,hout⟩ := physical_nonexit p q θ hg hb J hJ
  obtain ⟨δ,hδ,hd1,ha,hb2,hg2,hsmall,h1,h2,h3,h4⟩ :=
    radius11 (min α Δ) β _ H P C σ (lt_min hα hΔ) hβ (abs_pos.mpr hg) hH hP hC
  obtain ⟨T,hT,he⟩ := hevent δ hδ hd1 h4
  obtain ⟨a,ha',hs⟩ := stratum11 T K Q δ σ hT hK hQ hδ
  have hda := ha.trans (min_le_left _ _)
  have hdd := ha.trans (min_le_right _ _)
  obtain ⟨a₀,ha₀,hΔ₀,hentry₀⟩ := history_entry12 p q θ hg k a Δ ha' hΔ
  refine ⟨a₀,ha₀,hΔ₀,?_⟩
  intro n
  let I := {ω | 1+V ω n+coordinateSquare (v ω n)+D ω n ≤ a*L ω n}
  have hI : MeasurableSet[F n] I := entry11 p q θ μ s hi r w hr hw n a
  have hpos ω : (run n ω).1.2.PosDef := closed_information_positive p q θ s hi _ _ n
  have hM ω : (run n ω).1.2 = M ω n := closed_information p q θ s _ _ n
  have hM' : Measurable[F n] (fun ω => M ω n) := by
    simp only [M,v,← closed_information]
    exact (closed_run_adapted p q θ s r w hr hw n).fst.snd
  have hL : Measurable[F n] (fun ω => L ω n) :=
    GramCov.FirCooling.smallest_eigenvalue_measurable (mΩ := F n) (by omega) _ hM'
      (fun ω => (information_positive_all _ (v ω) hi n).isHermitian)
  have hLp (ω) : 0 < L ω n := GramCov.FirCooling.smallest_eigenvalue_positive
    (by omega) _ _ (information_positive_all _ (v ω) hi n)
  let G := fun j : ℕ => I ∩ {ω | (j:ℝ) ≤ L ω n ∧ L ω n < (j:ℝ)+1}
  let S := {x | (∃ z : ℚ, (z:ℝ) < Δ ∧ ∀ i ≥ n, err i x ≤ z) ∧
        (fun t => ∑ j ∈ range t, ε x j^2) =O[atTop] (fun t => Real.log (t:ℝ))}
  have goal (j : ℕ) : ∀ᵐ ω ∂μ, ω ∈ G j →
      1/2 ≤ μ[S.indicator (fun _ => (1:ℝ)) | F n] ω := by
    have hG : MeasurableSet[F n] (G j) := hI.inter
      ((measurableSet_le measurable_const hL).inter (measurableSet_lt hL measurable_const))
    have hentry (ω) (hω : ω ∈ I) (hl : (j:ℝ) ≤ L ω n) (hu : L ω n < (j:ℝ)+1) :=
      hs j (L ω n) (V ω n) (coordinateSquare (v ω n)) ‖GramCov.euclideanOperator (M ω n)‖
        (GramCov.FirCooling.smallest_eigenvalue_positive (by omega) _ _ (information_positive_all _ (v ω) hi n))
        hl hu (by simpa [energy,V] using (hpos ω).posSemidef.2 ((run n ω).1.1-θ))
        (sum_nonneg fun _ _ => sq_nonneg _) (norm_nonneg _) hω
    by_cases hj : T ≤ (j:ℝ)
    · obtain ⟨E,hE,pE,eE⟩ := he n j hj
      refine local_joint12 μ p q θ hB s hi r w hr hw σ ν hσ hν hm hv
        (hlev.mono fun _ hl => ⟨k,Nat.cast_nonneg _,fun i => (hl i).2⟩)
        (hlev.mono fun _ hl => ⟨k,fun i => (hl i).1⟩) hd n (G j ∩ E)
        ((F.le _ _ hG).inter hE) (fun _ => 1/2) (fun x => x ∈ G j) Δ (δ/2)
        (by linarith) (restrict11 μ F n _ _ hG hE pE) ?_
      filter_upwards [hd,hlev] with ω hgain hlevel
      rintro ⟨⟨hω,hl,hu⟩,hωE⟩
      obtain ⟨_,hV,hK0,hQ0,hs0,hM0⟩ := hentry ω hω hl hu
      let y := fun i => r (n+i) ω
      let f := fun i => w (n+i) ω
      have hphi : closedTrajectory p q θ (run n ω) y f 0 = v ω n := rfl
      have hy (i) : |y i| ≤ (k:ℝ) := (hlevel _).1
      have hd' (i) : closedGain p q (closedRun p q θ (run n ω) y f i) ≠ 0 := by
        unfold run y f
        rw [run_tail]
        exact hgain _
      have hlo (x) : (j:ℝ)*coordinateSquare x ≤ energy (run n ω).1.2 x := by
        rw [hM]
        exact (mul_le_mul_of_nonneg_right hl (sum_nonneg fun _ _ => sq_nonneg _)).trans
          (GramCov.FirCooling.smallest_eigenvalue_quadratic_bound (by omega) _ (information_positive_all _ (v ω) hi n).isHermitian x)
      have h0 : coordinateSquare (v ω n) ≤ j := by
        have hx : 0 ≤ coordinateSquare (v ω n) := sum_nonneg fun _ _ => sq_nonneg _
        linarith [le_mul_of_one_le_left (show 0 ≤ 1+coordinateSquare (v ω n) by linarith) hK]
      have hj' : 1 ≤ j := by exact_mod_cast (by linarith : (1:ℝ) ≤ j)
      obtain ⟨hmix,htwo,hwin,hsq,hmass⟩ := eE ω hωE hlevel hgain hK0
      have en := hen (run n ω) (hpos ω) y f c hy j hj' hlo h0 δ hδ.le hd1 hda hV hsq hd' hmix htwo
      have su := hsum (run n ω) (hpos ω) y f hy j hj' δ hδ.le hd1 hb2 h0
        (by rw [hM]; exact hM0) hsq hmass htwo en
      have we := weighted11 p q θ (run n ω) (hpos ω) y f c j δ U hd1 en
      obtain ⟨hl',hv',hm'',hp',hpos',hgram,hscore,hnoise⟩ :=
        hstop (run n ω) y f j δ σ (hpos ω) hj' hδ.le hd1 hg2 hsmall hy hd' hlo hQ0 hs0 hwin
          (fun t ht => (we t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            ((Nat.cast_nonneg j).trans ((clock_bounds j).2 t).1)))
          (fun t ht => (su t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))))
          (fun t ht => (en t ht).2.2.2.1) hsq
      have ho := hout (run n ω) y f (hpos ω) hd' δ σ j (clock9 j) _ hδ hl' hv' hm'' hp' h1 h2 h3
        hpos' hgram hscore hnoise
      refine ⟨?_,δ,?_⟩
      · intro i hi'
        let t := i-n
        let x := (closedRun p q θ (run n ω) y f t).1.1 - θ
        have hx := (hgram t (fun j _ => ho j) x).2.1.trans_lt (ho t).2
        rw [coordinate_square_euclidean] at hx
        have hxx : ‖WithLp.toLp 2 x‖ ≤ δ/2 := by
          have hsq' : ‖WithLp.toLp 2 x‖^2 < (δ/2)^2 := by
            apply lt_of_mul_lt_mul_left _ (hp' t).le
            linarith only [hx]
          nlinarith
        simpa only [x,t,run,y,f,run_tail,Nat.add_sub_of_le hi'] using hxx
      filter_upwards [eventually_ge_atTop n] with i hi'
      have hh' := (ho (i-n)).1.le
      simp only [run,y,f,closedTrajectory,run_tail,Nat.add_sub_of_le hi'] at hh'
      exact hh'
    · filter_upwards with ω
      rintro ⟨hω,hl,hu⟩
      exact False.elim (hj (hentry ω hω hl hu).1)
  filter_upwards [ae_all_iff.mpr goal,hlev] with ω hh hl
  intro h
  apply hh ⌊L ω n⌋₊
  refine ⟨?_,Nat.floor_le (hLp ω).le,Nat.lt_floor_add_one _⟩
  refine hentry₀ (run n ω) (r n ω) (L ω n) (D ω n) (hl n).1 (hLp ω)
    (log_nonneg (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (hLp ω).le))) ?_ h
  rw [hM]
  intro x
  simpa [coordinateSquare,dotProduct,sq] using
    GramCov.FirCooling.smallest_eigenvalue_quadratic_bound (by omega) _
      (information_positive_all _ (v ω) hi n).isHermitian x
end TAC
