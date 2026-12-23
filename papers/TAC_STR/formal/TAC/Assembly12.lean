import TAC.Sharp12
import TAC.Transfer12
import TAC.Split12
import TAC.Glue12
namespace TAC
open Paper002 Paper002.Moment Paper002.Moment.BurstWindow Filter MeasureTheory Real Matrix Finset
open scoped ProbabilityTheory Topology
set_option maxHeartbeats 11000000
set_option maxRecDepth 5000
universe u
-- main.tex 305–328, 380–385 and 492–494. All three events use the paper clock.
variable (p q : ℕ) (θ : Vec (p+(q+1)))
def energyStatement (s : ClosedState p q) (r w : ℕ → ℝ) (L δ : ℝ) (c : ℕ → ℝ) (σ D : ℝ) : Prop :=
    ∀ t, prefix12 p q θ s r w L δ t →
      let run := closedRun p q θ s r w
      let h := fun i => leverage (run i).1.2 (closedTrajectory p q θ s r w i)
      let e := closedResidual p q θ s r w
      let d := perturb11 p q θ c e
      let B := inverseSqrt (comparison9 p q θ s r L t)
      let z := ideal9 p q θ s r
      (∑ i ∈ range t, (e i^2 + h i*w i^2 + ‖WithLp.toLp 2 (d i)‖^2)) ≤ 3*D*clock9 L t ∧
      ‖WithLp.toLp 2 (∑ i ∈ range t, w i • d i)‖ ≤ 8*√D*δ^3*clock9 L t ∧
      |∑ i ∈ range t, (w i^2-σ^2)| ≤ δ^2*(L+t) ∧
      ‖WithLp.toLp 2 (B *ᵥ ((run t).1.2 *ᵥ ((run t).1.1-θ)))‖ +
        ‖WithLp.toLp 2 (B *ᵥ (∑ i ∈ range t, (if i=0 then (0:ℝ) else w (i-1)) • z i))‖
        ≤ δ^2*√(clock9 L t)

def massStatement (s : ClosedState p q) (r w : ℕ → ℝ) (L δ : ℝ) (F : ℝ) : Prop :=
    ∀ t, prefix12 p q θ s r w L δ t →
      clock9 L t ≤ 2*F*(L+∑ i ∈ range t, ‖Arx.nv p q θ ((closedRun p q θ s r w i).1.1-θ)‖^2)

def gramStatement (s : ClosedState p q) (r w : ℕ → ℝ) (L δ : ℝ) (J : ℝ) : Prop :=
    ∀ t, prefix12 p q θ s r w L δ t → ∀ v, energy (comparison9 p q θ s r L t) v ≤
      2*J*energy (closedRun p q θ s r w t).1.2 v


theorem lemmas_four_to_six (hp : 0 < p)
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q θ)).map Complex.ofRealHom).eval z≠0)
    (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν) (k : ℕ) :
    ∃ (c : ℕ → ℝ) (U W J : ℝ), Summable (fun j => |c j|) ∧
    (impulseInputPolynomial p q θ : PowerSeries ℝ)*PowerSeries.mk c=1 ∧
    0 < U ∧ 0 < W ∧ 0 < J ∧
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ a : ℝ, 0 < a ∧ a ≤ δ^4/16 ∧
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : ClosedState p q) (hi : s.1.2.PosDef)
    (r w : ℕ → Ω → ℝ) (hr : ∀ i, Measurable (r i)) (hw : ∀ i, Measurable (w i)) (n : ℕ),
    let F := fullReferenceFiltration r w hr hw
    let run := fun i x => closedRun p q θ s (fun j => r j x) (fun j => w j x) i
    let v := fun x => closedTrajectory p q θ s (fun j => r j x) (fun j => w j x)
    let M := fun x => information s.1.2 (v x) n
    let L := fun x => smallestEigenvalue (by omega) (M x) (information_positive_all _ (v x) hi n).isHermitian
    let y := fun x i => r (n+i) x
    let f := fun x i => w (n+i) x
    (∀ i, μ[w i|F i] =ᵐ[μ] fun _ => 0) →
    (∀ i, positiveConditionalMoment (F i) μ (fun x => ENNReal.ofReal (w i x^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) →
    (∀ᵐ x ∂μ, x ∈ levels μ r w hr hw ν k) →
    (∀ᵐ x ∂μ, ∀ i, closedGain p q (run i x) ≠ 0) →
    ∃ E B G : Set Ω, MeasurableSet E ∧ MeasurableSet B ∧ MeasurableSet G ∧
      (∀ᵐ x ∂μ, 3/4 ≤ μ[E.indicator (fun _ => (1:ℝ)) | F n] x) ∧
      (∀ᵐ x ∂μ, 7/8 ≤ μ[B.indicator (fun _ => (1:ℝ)) | F n] x) ∧
      (∀ᵐ x ∂μ, 7/8 ≤ μ[G.indicator (fun _ => (1:ℝ)) | F n] x) ∧
      ∀ᵐ x ∂μ, 1+energy (M x) ((run n x).1.1-θ)+GuoBursts.physicalHistorySquare p q (run n x)+
        log (1+‖GramCov.euclideanOperator (M x)‖ / L x) ≤ a*L x → x ∈ E →
        energyStatement p q θ (run n x) (y x) (f x) (L x) δ c σ U ∧
        (x ∈ B → massStatement p q θ (run n x) (y x) (f x) (L x) δ W ∧
        (x ∈ G → gramStatement p q θ (run n x) (y x) (f x) (L x) δ J)) := by
  have hb : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z (impulseInputPolynomial p q θ) ≠ 0 := by
    intro z hz
    simpa only [Polynomial.eval_map,Polynomial.aeval_def,GramCov.GrowthState.trueInputCoefficients,
      input_polynomial_ofFn] using hB z hz
  have hg : θ (Fin.natAdd p 0) ≠ 0 := by
    have h0 := hb 0 (by simp)
    simpa [impulseInputPolynomial,Fin.sum_univ_succ] using h0
  -- Lemmas 4–6. All constants are chosen before the time and the stratum.
  obtain ⟨c,_,hc,_,hinv⟩ := GramCov.SourceWeak.minimum_phase_causal_inverse _ hb
  obtain ⟨C,K,b,R,hC,hK,hb',hR,hevent⟩ := split12.{u} p q θ hp hg c hc hinv hB σ ν hν hσ k
  obtain ⟨α,U,hα,hU,hen⟩ := sharp12 p q θ hB k k σ ν C hC
  obtain ⟨β,W,hβ,hW,hsum⟩ := sum11 p q hp θ hg hB c hc hinv k σ U hσ
  let Z := max (4*U) W
  have hz : 1 ≤ Z := hW.trans (le_max_right _ _)
  obtain ⟨H,J,Q,hH,hJ,hQ,hstop⟩ := stopped11 p q θ hB k b R Z hb' hR hz
  refine ⟨c,U,W,J,hc,hinv,hU,lt_of_lt_of_le one_pos hW,hJ,?_⟩
  obtain ⟨ε,hε,hε1,hα',hβ',hg',hH',_,_,_,hC'⟩ :=
    radius11 α β _ H 1 C σ hα hβ (abs_pos.mpr hg) hH one_pos hC
  have hlt : ∀ᶠ x in 𝓝[>] (0:ℝ), x < ε/2 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))
  filter_upwards [hlt,self_mem_nhdsWithin] with δ hδ hd
  have hd0 : 0 < δ := hd
  have hd1 : 2*δ ≤ 1 := by linarith
  have ha0 : 0 < δ/4 := by positivity
  have hsmall : 2*(δ/4)^3*((1+C)*σ^2) ≤ 1/4 := by
    refine le_trans ?_ hC'
    gcongr
    linarith
  obtain ⟨T,hT,he⟩ := hevent (δ/4) (2*δ) ha0 (by linarith) (by positivity) hd1 hsmall
  obtain ⟨a,ha',hs⟩ := stratum11 T K Q (δ/4) σ hT hK hQ ha0
  obtain ⟨a₀,ha₀,hcap,hentry⟩ := history_entry12 p q θ hg k a (δ^2) ha' (by positivity)
  refine ⟨a₀,ha₀,by simpa only [← pow_mul] using hcap,?_⟩
  intro Ω m μ inst s hi r w hr hw n F run v M L y f hm hv hlev hgain
  have hpos x : (run n x).1.2.PosDef := closed_information_positive p q θ s hi _ _ n
  have hM x : (run n x).1.2 = M x := closed_information p q θ s _ _ n
  have hL : Measurable[F n] L := by
    have hM' : Measurable[F n] M := by
      simp only [M,v,← closed_information]
      exact (closed_run_adapted p q θ s r w hr hw n).fst.snd
    exact GramCov.FirCooling.smallest_eigenvalue_measurable (mΩ := F n) (by omega) _ hM'
      (fun ω => (information_positive_all _ (v ω) hi n).isHermitian)
  have hLp (x) : 0 < L x := GramCov.FirCooling.smallest_eigenvalue_positive
    (by omega) _ _ (information_positive_all _ (v x) hi n)
  let j := fun i : ℕ => max ⌈T⌉₊ i
  choose A B G hA hB' hG pA pB pG eA eB eG using fun i : ℕ =>
    he μ s hi r w hr hw hm hv n (j i) ((Nat.le_ceil T).trans (Nat.cast_le.mpr (le_max_left _ _)))
  obtain ⟨A',hA',pA',eA'⟩ := select12 μ F n L hL hLp A hA _ pA
  obtain ⟨B',hB'',pB',eB'⟩ := select12 μ F n L hL hLp B hB' _ pB
  obtain ⟨G',hG',pG',eG'⟩ := select12 μ F n L hL hLp G hG _ pG
  refine ⟨A',B',G',hA',hB'',hG',pA',pB',pG',?_⟩
  filter_upwards [hlev,hgain] with x hx hgain'
  intro hent hxA
  let i := ⌊L x⌋₊
  have hl : (i:ℝ) ≤ L x := Nat.floor_le (hLp x).le
  have hu : L x < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hh := hentry (run n x) (r n x) (L x) (log (1+‖GramCov.euclideanOperator (M x)‖/L x))
    (hx n).1 (hLp x) (log_nonneg (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (hLp x).le)))
    (by
      rw [hM]
      intro z
      simpa [coordinateSquare,dotProduct,sq] using
        GramCov.FirCooling.smallest_eigenvalue_quadratic_bound (by omega) _
          (information_positive_all _ (v x) hi n).isHermitian z) (by rw [hM]; exact hent)
  obtain ⟨hTi,hV,hK0,hQ0,hs0,hM0⟩ := hs i (L x) _ (coordinateSquare (v x n))
    ‖GramCov.euclideanOperator (M x)‖ (hLp x) hl hu
    (by simpa [energy] using (hpos x).posSemidef.2 ((run n x).1.1-θ))
    (sum_nonneg fun _ _ => sq_nonneg _) (norm_nonneg _) hh
  have hj : j i = i := max_eq_right (Nat.ceil_le.mpr hTi)
  have hi' : 1 ≤ i := by exact_mod_cast (by linarith : (1:ℝ) ≤ i)
  have hK' := eA i x (eA' x hxA) hx hgain'
  rw [hj] at hK'
  obtain ⟨hmix,htwo,hsq⟩ := hK' hK0
  have hy (t) : |y x t| ≤ (k:ℝ) := (hx _).1
  have hd' (t) : closedGain p q (closedRun p q θ (run n x) (y x) (f x) t) ≠ 0 := by
    unfold run y f
    rw [run_tail]
    exact hgain' _
  have hlo (z) : (i:ℝ)*coordinateSquare z ≤ energy (run n x).1.2 z := by
    rw [hM]
    exact (mul_le_mul_of_nonneg_right hl (sum_nonneg fun _ _ => sq_nonneg _)).trans
      (GramCov.FirCooling.smallest_eigenvalue_quadratic_bound (by omega) _ (information_positive_all _ (v x) hi n).isHermitian z)
  have h0 : coordinateSquare (v x n) ≤ i := by
    have hxx : 0 ≤ coordinateSquare (v x n) := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [hK0,le_mul_of_one_le_left (show 0 ≤ 1+coordinateSquare (v x n) by linarith) hK]
  obtain ⟨en,hnorm⟩ := hen (run n x) (hpos x) (y x) (f x) c hy i hi' hlo h0 δ hd0.le
    (by linarith) (by linarith) hV hsq hd' hmix htwo
  have hw' (b : ℝ) (hb : δ/4 ≤ b) (t : ℕ) :
      |∑ j ∈ range t, (f x j^2-σ^2)| ≤ b^2*((i:ℝ)+t) :=
    (hsq t).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0.le hb 2) (by positivity))
  refine ⟨energy_transfer12 p q θ (run n x) (hpos x) (y x) i (L x) hi' hl hu (f x) c σ δ U
    hd0 hU.le en htwo hnorm (hw' δ (by linarith)),?_⟩
  intro hxB
  have hmass := eB i x (eB' x hxB) hx
  rw [hj] at hmass
  have hw2 := hw' (2*δ) (by linarith)
  have su := hsum (run n x) (hpos x) (y x) (f x) hy i hi' (2*δ) (by positivity) hd1
    (by linarith) h0 (by rw [hM]; exact hM0) hw2 hmass
    (two_mono12 p q θ _ _ _ _ _ _ hd0 htwo) en
  refine ⟨sum_transfer12 p q θ (run n x) (hpos x) (y x) i (L x) hi' hl hu (f x) δ W hd0
    (zero_le_one.trans hW) su,?_⟩
  intro hxG
  have we := weighted11 p q θ (run n x) (hpos x) (y x) (f x) c i (2*δ) U hd1 en
  have hpow : (δ/4)^2*i ≤ (2*δ)^2*(i:ℝ) := by gcongr; linarith
  apply gram_transfer12 p q θ (run n x) (hpos x) (y x) i (L x) hi' hl hu (f x) δ J σ hd0
  exact hstop (run n x) (y x) (f x) i (2*δ) σ (hpos x) hi' (by positivity) hd1
    (by linarith) (by nlinarith) hy hd' hlo (hQ0.trans hpow) (hs0.trans hpow)
    (eG i x (eG' x hxG) hx)
    (fun t ht => (we t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      ((Nat.cast_nonneg i).trans ((clock_bounds i).2 t).1)))
    (fun t ht => (su t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))))
    (fun t ht => (en t ht).2.2.2.1) hw2
end TAC
