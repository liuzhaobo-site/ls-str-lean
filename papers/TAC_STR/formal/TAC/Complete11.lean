import TAC.Weighted11
import TAC.Sum11
import TAC.Radius11
import TAC.Stratum11
import TAC.Entry11
namespace TAC
open Paper002 Paper002.Moment.BurstWindow MeasureTheory Filter Matrix Real Finset
open scoped ProbabilityTheory
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
universe u
-- Theorem 1, main.tex 137–143 and 261–282. No local estimate is a premise.
theorem performance11 : Performance.{u} := by
  apply performance_from_strata
  intro Ω m μ inst p q θ hB s hi r w hr hw σ ν hσ hν hm hv hh href hd run v F V h M L D G k
  rcases Nat.eq_zero_or_pos p with hp|hp
  · subst p
    obtain ⟨a,ha,hu⟩ := fir_entry μ q θ hB s hi r w hr hw σ ν hσ hν hm hv k
    refine ⟨a,ha,fun n j => ?_⟩
    obtain ⟨S,hs,he,hp⟩ := hu n
    exact ⟨S,hs,he.mono fun _ h0 hx _ _ => h0 hx,hp.mono fun _ h0 hg he _ _ => h0 hg he⟩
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
    radius11 α β _ H P C σ hα hβ (abs_pos.mpr hg) hH hP hC
  obtain ⟨T,hT,he⟩ := hevent δ hδ hd1 h4
  obtain ⟨a,ha',hs⟩ := stratum11 T K Q δ σ hT hK hQ hδ
  refine ⟨a,ha',?_⟩
  intro n j
  let I := {ω | 1+V ω n+coordinateSquare (v ω n)+D ω n ≤ a*L ω n}
  have hI : MeasurableSet[F n] I := entry11 p q θ μ s hi r w hr hw n a
  have hpos ω : (run n ω).1.2.PosDef := closed_information_positive p q θ s hi _ _ n
  have hM ω : (run n ω).1.2 = M ω n := closed_information p q θ s _ _ n
  have hentry (ω) (hω : ω ∈ I) (hl : (j:ℝ) ≤ L ω n) (hu : L ω n < (j:ℝ)+1) :=
    hs j (L ω n) (V ω n) (coordinateSquare (v ω n)) ‖GramCov.euclideanOperator (M ω n)‖
      (GramCov.FirCooling.smallest_eigenvalue_positive (by omega) _ _ (information_positive_all _ (v ω) hi n))
      hl hu (by simpa [energy,V] using (hpos ω).posSemidef.2 ((run n ω).1.1-θ))
      (sum_nonneg fun _ _ => sq_nonneg _) (norm_nonneg _) hω
  by_cases hj : T ≤ (j:ℝ)
  · obtain ⟨E,hE,pE,eE⟩ := he n j hj
    refine ⟨I ∩ E,(F.le n _ hI).inter hE,?_,?_⟩
    · filter_upwards [hd] with ω hgain
      intro hω hl hu hlevel
      obtain ⟨_,hV,hK0,hQ0,hs0,hM0⟩ := hentry ω hω.1 hl hu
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
      obtain ⟨hmix,htwo,hwin,hsq,hmass⟩ := eE ω hω.2 hlevel hgain hK0
      have en := hen (run n ω) (hpos ω) y f c hy j hj' hlo h0 δ hδ.le hd1 ha hV hsq hd' hmix htwo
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
      refine ⟨δ,?_⟩
      filter_upwards [eventually_ge_atTop n] with i hi'
      have hh' := (ho (i-n)).1.le
      simp only [run,y,f,closedTrajectory,run_tail,Nat.add_sub_of_le hi'] at hh'
      exact hh'
    · filter_upwards [restrict11 μ F n I E hI hE pE] with ω hx
      exact fun _ h _ _ => hx h
  · refine ⟨∅,MeasurableSet.empty,ae_of_all μ fun _ h0 => False.elim h0,?_⟩
    filter_upwards with ω
    exact fun _ h hl hu => False.elim (hj (hentry ω h hl hu).1)
end TAC
