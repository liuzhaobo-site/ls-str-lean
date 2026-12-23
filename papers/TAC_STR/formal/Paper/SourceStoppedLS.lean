import Paper.SourceUniformLS
set_option autoImplicit false
set_option maxHeartbeats 9000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking GramCov.GrowthState
open scoped BigOperators ENNReal ProbabilityTheory Topology MatrixOrder
namespace GramCov
open RLS
theorem source_ls_uniform_stopped_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v s K η : ℝ) (hv : 0 < v)
    (hs : 2 < s) (hs4 : s ≤ 4) (hη : 0 < η) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ (p q : ℕ) (truth : RLS.Vec (p+(q+1))) (F : Filtration ℕ mΩ)
        (s₀ : Ω → GramCov.ClosedState p q) (r w : ℕ → Ω → ℝ),
      (∀ ω, (s₀ ω).1.2.PosDef) → Measurable[F 0] s₀ →
      (∀ n, Measurable[F 0] (r n)) → (∀ n, Measurable[F (n+1)] (w n)) →
      (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
      (∀ n, μ[(fun ω => w n ω ^ 2) | F n] =ᵐ[μ] fun _ => v) →
      (∀ n, Paper002.positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal (|w n ω| ^ s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K) →
      let run := fun n ω => GramCov.closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let φ := fun n ω => GramCov.closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let e := fun n ω => GramCov.closedResidual p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let h := fun n ω => RLS.leverage (run n ω).1.2 (φ n ω)
      let V := fun n ω => RLS.energy (run n ω).1.2 ((run n ω).1.1 - truth)
      ∃G : Set Ω,MeasurableSet G ∧
        ((fun _=>1-η)≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|F 0]) ∧
        ∀ω∈G,∀N : ℕ,(∀j<N,GramCov.closedGain p q (run j ω)≠0)→
          V N ω+(∑j∈Finset.range N,(e j ω)^2/(1+h j ω))≤
            (2*(v+1))*(V 0 ω+R+Real.log ((run N ω).1.2.det/(s₀ ω).1.2.det)) := by
  obtain ⟨R, hR, hprob⟩ := actual_ls_uniform_coefficient μ v s K η hv hs hs4 hη
  refine ⟨R,hR,?_⟩
  intro p q truth F s₀ r w hM hs₀ hr hw hmean hvariance hhigh
  dsimp only
  let run := fun n ω => GramCov.closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let φ := fun n ω => GramCov.closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let e := fun n ω => φ n ω ⬝ᵥ truth - φ n ω ⬝ᵥ (run n ω).1.1
  let ε := fun n ω => GramCov.closedResidual p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let h := fun n ω => RLS.leverage (run n ω).1.2 (φ n ω)
  let V := fun n ω => RLS.energy (run n ω).1.2 ((run n ω).1.1 - truth)
  have hφ (n : ℕ) : Measurable[F n] (φ n) :=
    @measurable_closed_phi Ω (F n) p q _ _
      (closed_run_random_initial_adapted F p q truth s₀ hs₀ r w hr hw n)
      ((hr n).mono (F.mono (Nat.zero_le n)) le_rfl)
  have hp := hprob (p+(q+1)) truth F (fun ω => (s₀ ω).1.2) (fun ω => (s₀ ω).1.1) φ w hM
    hs₀.fst.snd hs₀.fst.fst hφ hw hmean hvariance hhigh
  dsimp only at hp
  have hi (n : ℕ) (ω : Ω) : RLS.information (s₀ ω).1.2 (fun j => φ j ω) n = (run n ω).1.2 :=
    (closed_information p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n).symm
  have ht (n : ℕ) (ω : Ω) : RLS.estimates (s₀ ω).1.2 (fun j => φ j ω)
      (fun j => φ j ω ⬝ᵥ truth + w j ω) (s₀ ω).1.1 n = (run n ω).1.1 :=
    (closed_estimates p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n).symm
  simp_rw [hi, ht] at hp
  let G : Set Ω:={ω | ∀N : ℕ,V N ω+(∑j∈Finset.range N,(e j ω)^2/(1+h j ω))≤
    (2*(v+1))*(V 0 ω+R+Real.log ((run N ω).1.2.det/(s₀ ω).1.2.det))}
  have hrun (N : ℕ) : Measurable[F N] (run N):=
    closed_run_random_initial_adapted F p q truth s₀ hs₀ r w hr hw N
  have hV (N : ℕ) : Measurable (V N):=by
    have hm:=((hrun N).mono (F.le N) le_rfl).fst.snd
    have ht:=(((hrun N).mono (F.le N) le_rfl).fst.fst).sub_const truth
    exact @GramCov.measurable_dot_product Ω mΩ _ _ _ ht (@GramCov.measurable_matrix_mulVec Ω mΩ _ _ _ hm ht)
  have hem (N : ℕ) : Measurable (e N):=by
    have hp:=(hφ N).mono (F.le N) le_rfl
    have ht:=((hrun N).mono (F.le N) le_rfl).fst.fst
    exact (@GramCov.measurable_dot_product Ω mΩ _ _ _ hp measurable_const).sub
      (@GramCov.measurable_dot_product Ω mΩ _ _ _ hp ht)
  have hhm (N : ℕ) : Measurable (h N):=by
    have hp:=(hφ N).mono (F.le N) le_rfl
    have hm:=((GramCov.measurable_matrix_inverse _).comp ((hrun N).mono (F.le N) le_rfl).fst.snd)
    exact @GramCov.measurable_dot_product Ω mΩ _ _ _ hp (@GramCov.measurable_matrix_mulVec Ω mΩ _ _ _ hm hp)
  have hG : MeasurableSet G:=by
    simp only [G,Set.setOf_forall]
    exact MeasurableSet.iInter (fun N=>measurableSet_le
      ((hV N).add (Finset.measurable_sum _ (fun j _=>(hem j).pow_const 2 |>.div (measurable_const.add (hhm j)))))
      (measurable_const.mul (((hV 0).add_const R).add
        (((continuous_id.matrix_det.measurable.comp (((hrun N).mono (F.le N) le_rfl).fst.snd)).div
          (continuous_id.matrix_det.measurable.comp (hs₀.mono (F.le 0) le_rfl).fst.snd)).log))))
  refine ⟨G,hG,hp,?_⟩
  intro ω hω N hgain
  have heps (j : ℕ) (hj : j<N) : e j ω=ε j ω:=by
    have hce:=closed_ce p q (run j ω) (r j ω) (hgain j hj)
    exact congrArg (fun x=>φ j ω ⬝ᵥtruth-x) hce
  have hh:=hω N
  convert hh using 1
  congr 1
  exact Finset.sum_congr rfl (fun j hj=>by rw [heps j (Finset.mem_range.mp hj)])

end GramCov
namespace GramCov.LocalEnergy
theorem reused_ls_uniform_stopped_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v s K η : ℝ) (hv : 0 < v)
    (hs : 2 < s) (hs4 : s ≤ 4) (hη : 0 < η) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ (p q : ℕ) (truth : Vec (p+(q+1))) (F : Filtration ℕ mΩ)
        (s₀ : Ω → Paper002.ClosedState p q) (r w : ℕ → Ω → ℝ),
      (∀ ω, (s₀ ω).1.2.PosDef) → Measurable[F 0] s₀ →
      (∀ n, Measurable[F 0] (r n)) → (∀ n, Measurable[F (n+1)] (w n)) →
      (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
      (∀ n, μ[(fun ω => w n ω ^ 2) | F n] =ᵐ[μ] fun _ => v) →
      (∀ n, Paper002.positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal (|w n ω| ^ s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K) →
      let run := fun n ω => Paper002.closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let φ := fun n ω => Paper002.closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let e := fun n ω => Paper002.closedResidual p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let h := fun n ω => Paper002.leverage (run n ω).1.2 (φ n ω)
      let V := fun n ω => Paper002.energy (run n ω).1.2 ((run n ω).1.1 - truth)
      ∃G : Set Ω,MeasurableSet G ∧
        ((fun _=>1-η)≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|F 0]) ∧
        ∀ω∈G,∀N : ℕ,(∀j<N,Paper002.closedGain p q (run j ω)≠0)→
          V N ω+(∑j∈Finset.range N,(e j ω)^2/(1+h j ω))≤
            (2*(v+1))*(V 0 ω+R+Real.log ((run N ω).1.2.det/(s₀ ω).1.2.det)) := by
  obtain ⟨R,hR,happly⟩ := GramCov.source_ls_uniform_stopped_probability μ v s K η hv hs hs4 hη
  refine ⟨R,hR,?_⟩
  intro p q truth F s₀ r w hM hs₀ hr hw hmean hvariance hhigh
  have h := happly p q truth F s₀ r w hM hs₀ hr hw hmean hvariance hhigh
  dsimp only at h ⊢
  simpa only [closed_run_reuse,closed_trajectory_reuse,closed_residual_reuse] using h

theorem actual_local_weighted_uniform_stopped_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ, ‖z‖≤1 →
      ((Polynomial.ofFn (q+1) (GramCov.GrowthState.trueInputCoefficients p q truth)).map
        Complex.ofRealHom).eval z≠0)
    (Y v s K : ℝ) (hv : 0<v) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) :
    ∃ M δ Cinfo : ℝ,1≤M ∧ 0<δ ∧ 0<Cinfo ∧
      ∀η : ℝ,0<η→∃Rls Rw : ℝ,0≤Rls ∧ 0≤Rw ∧
      ∀ (F : Filtration ℕ mΩ) (s₀ : Ω → Paper002.ClosedState p q) (r w : ℕ → Ω → ℝ),
      (∀ ω,(s₀ ω).1.2.PosDef) → Measurable[F 0] s₀ →
      (∀ j,Measurable[F 0] (r j)) → (∀ j ω,|r j ω|≤Y) →
      (∀ j,Measurable[F (j+1)] (w j)) →
      (∀ j,μ[w j|F j]=ᵐ[μ] fun _ => 0) →
      (∀ j,μ[(fun ω => w j ω^2)|F j]=ᵐ[μ] fun _ => v) →
      (∀ j,positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]
        fun _ => ENNReal.ofReal K) →
      ∃ G : Set Ω,MeasurableSet G ∧
        (fun _ => 1-η)≤ᵐ[μ] μ[G.indicator (fun _ => (1 : ℝ))|F 0] ∧
        let run := fun n ω => Paper002.closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n;
        let φ := fun n ω => Paper002.closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n;
        let e := fun n ω => Paper002.closedResidual p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n;
        let h := fun n ω => Paper002.leverage (run n ω).1.2 (φ n ω);
        let V := fun n ω => Paper002.energy (run n ω).1.2 ((run n ω).1.1-truth);
        ∀ ω ∈ G,∀ L H : ℝ,∀ N : ℕ,
          1≤L → L≤H → L • (1 : Mat (p+(q+1)))≤(s₀ ω).1.2 →
          (∀ j<N,Paper002.closedGain p q (run j ω)≠0) →
          (∀ j<N,‖WithLp.toLp 2 ((run j ω).1.1-truth)‖≤δ) →
          V N ω+(∑ j ∈ Finset.range N,e j ω^2/(1+h j ω))≤
            (2*(v+1))*(V 0 ω+Rls+((p+(q+1) : ℕ) : ℝ)*(Real.log (1+Cinfo)+1+
              GramCov.GrowthState.trueplantStateEnergy p q truth hB M (s₀ ω)+Rw+
              Real.log (H/L)+Real.log (1+(N : ℝ)/H))) := by
  classical
  obtain ⟨M,δ,Cinfo,hM,hδ,hCinfo,hinfo⟩ := actual_local_information_log p q truth hB Y (v+1)
    (by linarith)
  refine ⟨M,δ,Cinfo,hM,hδ,hCinfo,?_⟩
  intro η hη
  obtain ⟨Rls,hRls,hls⟩ := reused_ls_uniform_stopped_probability μ v s K (η/2) hv hs hs4 (by positivity)
  obtain ⟨Rw,hRw,hnoise⟩ := uniform_noise_energy_probability μ v s K (η/2) hv hs hs4 hK (by positivity)
  refine ⟨Rls,Rw,hRls,hRw,?_⟩
  intro F s₀ r w hA hs₀ hr hrbound hw hmean hvar hhigh
  dsimp only
  let run := fun n ω => Paper002.closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let φ := fun n ω => Paper002.closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let e := fun n ω => Paper002.closedResidual p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let h := fun n ω => Paper002.leverage (run n ω).1.2 (φ n ω)
  let V := fun n ω => Paper002.energy (run n ω).1.2 ((run n ω).1.1-truth)
  let B : Set Ω := {ω | ∀ N : ℕ,(∑ j ∈ Finset.range N,w j ω^2)≤(v+1)*(N : ℝ)+Rw}
  have hrun (n : ℕ) : Measurable[F n] (run n) := by
    simpa only [run,closed_run_reuse] using GramCov.closed_run_random_initial_adapted F p q truth s₀ hs₀ r w hr hw n
  have hphi (n : ℕ) : Measurable[F n] (φ n) := by
    exact @GramCov.measurable_closed_phi Ω (F n) p q _ _ (hrun n)
      ((hr n).mono (F.mono (Nat.zero_le n)) le_rfl)
  have he (n : ℕ) : Measurable (e n) := by
    change Measurable (fun ω => φ n ω ⬝ᵥ truth-r n ω)
    exact ((@GramCov.measurable_dot_product Ω (F n) _ _ _ (hphi n) measurable_const).mono
      (F.le n) le_rfl).sub ((hr n).mono (F.le 0) le_rfl)
  have hVm (n : ℕ) : Measurable (V n) := by
    let θ := fun ω => (run n ω).1.1-truth
    have hm : Measurable (fun ω => (run n ω).1.2) := ((hrun n).mono (F.le n) le_rfl).fst.snd
    have ht : Measurable θ := ((hrun n).mono (F.le n) le_rfl).fst.fst.sub measurable_const
    exact @GramCov.measurable_dot_product Ω mΩ _ _ _ ht
      (@GramCov.measurable_matrix_mulVec Ω mΩ _ _ _ hm ht)
  have hhm (n : ℕ) : Measurable (h n) := by
    have hm : Measurable (fun ω => (run n ω).1.2) := ((hrun n).mono (F.le n) le_rfl).fst.snd
    have hp : Measurable (φ n) := (hphi n).mono (F.le n) le_rfl
    exact @GramCov.measurable_dot_product Ω mΩ _ _ _ hp
      (@GramCov.measurable_matrix_mulVec Ω mΩ _ _ _ ((GramCov.measurable_matrix_inverse _).comp hm) hp)
  have hBm : MeasurableSet B := by
    simp only [B,Set.setOf_forall]
    exact MeasurableSet.iInter fun N => measurableSet_le
      (Finset.measurable_sum _ fun j _ => ((hw j).mono (F.le (j+1)) le_rfl).pow_const 2) measurable_const
  obtain ⟨A,hAm,hpA,hLSbound⟩:=hls p q truth F s₀ r w hA hs₀ hr hw hmean hvar hhigh
  have hpB := hnoise F w hw hvar hhigh
  have hp := GramCov.PredictableClock.conditional_intersection_lower (F 0) μ (F.le 0) A B hAm hBm
    (η/2) (η/2) hpA hpB
  refine ⟨A ∩ B,hAm.inter hBm,?_,?_⟩
  · simpa only [show η/2+η/2=η by ring] using hp
  · intro ω hω L H N hL hH hAL hgain herror
    have hi := hinfo (s₀ ω) (fun j => r j ω) (fun j => w j ω) Rw L H N (hA ω) hRw hL hH hAL
      (fun j _ => hrbound j ω) hgain herror (hω.2 N)
    have hs := hLSbound ω hω.1 N hgain
    have hc := mul_le_mul_of_nonneg_left hi (by positivity : 0≤2*(v+1))
    change V N ω+(∑ j ∈ Finset.range N,e j ω^2/(1+h j ω))≤_
    change Real.log ((run N ω).1.2.det/(s₀ ω).1.2.det)≤_ at hi
    nlinarith only [hs,hc]

theorem source_coordinate_weighted_uniform_stopped_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q m k : ℕ) (truth : Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Y v s K : ℝ) (hv : 0<v) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    ∃Kprior δ C : ℝ,1≤Kprior ∧ 0<δ ∧ 0≤C ∧
      ∀ηprob : ℝ,0<ηprob→∃R : ℝ,0≤R ∧
      ∀(F : Filtration ℕ mΩ) (s₀ : Ω→Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ),
      (∀ω,(s₀ ω).1.2.PosDef)→Measurable[F 0] s₀→
      (∀j,Measurable[F 0] (r j))→(∀j ω,|r j ω|≤Y)→
      (∀j,Measurable[F (j+1)] (w j))→(∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)→
      (∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>v)→
      (∀j,positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)→
      let run:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let e:=fun j ω=>canonicalError p q m k truth (run j ω).1.1 Ac Bc S W hbij
      let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
      let φ:=fun j ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let hh:=fun j ω=>Paper002.leverage (Paper002.information (A0 ω) (fun i=>φ i ω) j) (φ j ω)
      let ε:=fun j ω=>Paper002.closedResidual p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let V:=fun j ω=>coordinateVector (e j ω) ⬝ᵥ((Γᵀ*(run j ω).1.2*Γ)*ᵥcoordinateVector (e j ω))
      ∃G : Set Ω,MeasurableSet G ∧ ((fun _=>1-ηprob)≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|F 0]) ∧
        ∀ω∈G,∀(L H : ℝ) (N : ℕ),Kprior≤L→L≤H→
          (∀x : Vec (m+(k+1)),L*coordinateSquare x≤x ⬝ᵥ(A0 ω*ᵥx))→
          (∀j<N,Paper002.closedGain p q (run j ω)≠0)→(∀j<N,‖e j ω‖≤δ)→
          V N ω+(∑j∈Finset.range N,(ε j ω)^2/(1+hh j ω))≤
            C*(1+V 0 ω+‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2+R+
              Real.log (H/L)+Real.log (1+(N:ℝ)/H)) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  obtain ⟨M,δp,Cinfo,hM,hδp,hCinfo,hprob⟩:=
    actual_local_weighted_uniform_stopped_probability μ p q truth hB Y v s K hv hs hs4 hK
  let Cp:=2*(v+1)
  have hCp : 0≤Cp:=by dsimp only [Cp];positivity
  obtain ⟨Kprior,hKprior,hscale⟩:=source_physical_prior_scale p q m k Ac Bc S W hbij
  obtain ⟨Cinit,hCinit,hinit⟩:=observed_initial_state_energy_bound p q truth hB M hM
  let d:=((p+(q+1):ℕ):ℝ)
  let A:=1+d+d*Cinit
  have hd : 0≤d:=Nat.cast_nonneg _
  have hA1 : 1≤A:=by dsimp only [A];nlinarith only [hd,mul_nonneg hd hCinit]
  let δ:=δp/(1+‖parameterErrorEmbedding p q m k Ac Bc S W‖)
  have hδ : 0<δ:=div_pos hδp (by positivity)
  refine ⟨Kprior,δ,Cp*A,hKprior,hδ,mul_nonneg hCp (zero_le_one.trans hA1),?_⟩
  intro ηprob hη
  obtain ⟨Rls,Rw,hRls,hRw,hprobApply⟩:=hprob ηprob hη
  let R:=Rls+d*(Real.log (1+Cinfo)+1+Rw+Real.log Kprior)
  have hAd : d≤A:=by dsimp only [A];nlinarith only [mul_nonneg hd hCinit]
  have hAC : d*Cinit≤A:=by dsimp only [A];nlinarith only [hd]
  have hKp : 0<Kprior:=zero_lt_one.trans_le hKprior
  have hR : 0≤R:=by
    have hlogC : 0≤Real.log (1+Cinfo):=Real.log_nonneg (by linarith)
    have hlogK : 0≤Real.log Kprior:=Real.log_nonneg hKprior
    dsimp only [R]
    positivity
  refine ⟨R,hR,?_⟩
  intro F s₀ r w hI hs₀ hr hrb hw hmean hvar hhigh
  let trim:=fun ω=>observedInitialState p q (s₀ ω)
  have htm : Measurable[F 0] trim:=@observed_initial_state_measurable Ω (F 0) p q s₀ hs₀
  have hti (ω : Ω) : (trim ω).1.2.PosDef:=hI ω
  have hobs (j : ℕ) (ω : Ω):=observed_initial_run_same p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  have hgainEq (j : ℕ) (ω : Ω) :
      Paper002.closedGain p q (Paper002.closedRun p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j)=
      Paper002.closedGain p q (Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j):=by
    dsimp only [Paper002.closedGain]
    rw [(hobs j ω).1]
  obtain ⟨G,hG,hp,hGbound⟩:=hprobApply F trim r w hti htm hr hrb hw hmean hvar hhigh
  refine ⟨G,hG,hp,?_⟩
  intro ω hω L H N hLK hLH hprior hgain hsmall
  let run:=fun j=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  let trun:=fun j=>Paper002.closedRun p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j
  let e:=fun j=>canonicalError p q m k truth (run j).1.1 Ac Bc S W hbij
  let phi:=Paper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)
  let cphi:=fun j=>Γᵀ*ᵥphi j
  let A0:=Γᵀ*(s₀ ω).1.2*Γ
  let V:=fun j=>coordinateVector (e j) ⬝ᵥ((Γᵀ*(run j).1.2*Γ)*ᵥcoordinateVector (e j))
  let hh:=fun j=>Paper002.leverage (Paper002.information A0 cphi j) (cphi j)
  let eps:=Paper002.closedResidual p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)
  have hL0 : 0<L:=hKp.trans_le hLK
  have hH0 : 0<H:=hL0.trans_le hLH
  obtain ⟨hLp,hLpL,hAL⟩:=hscale (s₀ ω).1.2 L (hI ω) hLK hprior
  have hsmallp (j : ℕ) (hj : j<N) : ‖WithLp.toLp 2 ((trun j).1.1-truth)‖≤δp:=by
    rw [congrArg Prod.fst (hobs j ω).1]
    exact source_canonical_ball_physical p q m k truth (run j).1.1 Ac Bc S W hbij δp (hsmall j hj)
  have hraw:=hGbound ω hω (L/Kprior) H N hLp (hLpL.trans hLH) hAL
    (fun j hj=>by rw [hgainEq];exact hgain j hj) hsmallp
  have hphiEq (j : ℕ) :
      Paper002.closedTrajectory p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j=phi j:=
    observed_initial_trajectory p q truth (s₀ ω) _ _ j
  have hepsEq (j : ℕ) : Paper002.closedResidual p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j=eps j:=by
    unfold Paper002.closedResidual
    rw [hphiEq]
    rfl
  have hlevEq (j : ℕ) : Paper002.leverage (trun j).1.2
      (Paper002.closedTrajectory p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j)=hh j:=by
    rw [hphiEq,congrArg Prod.snd (hobs j ω).1]
    have hi:=source_closed_coordinate_information p q m k truth Ac Bc S W (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
    dsimp only at hi
    dsimp only [hh,cphi,A0]
    rw [←hi]
    exact (rectangular_leverage_identity Γ (run j).1.2
      (Paper002.closed_information_positive p q truth (s₀ ω) (hI ω) _ _ j)
      (source_coordinate_bijective p q m k Ac Bc S W hbij) (phi j)).symm
  have hVEq (j : ℕ) : Paper002.energy (trun j).1.2 ((trun j).1.1-truth)=V j:=by
    rw [(hobs j ω).1]
    exact (source_coordinate_energy_identity p q m k truth (run j).1.1 Ac Bc S W hbij (run j).1.2).symm
  change Paper002.energy (trun N).1.2 ((trun N).1.1-truth)+
    (∑j∈Finset.range N,(Paper002.closedResidual p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j)^2/
      (1+Paper002.leverage (trun j).1.2 (Paper002.closedTrajectory p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j)))≤
    Cp*(Paper002.energy (trun 0).1.2 ((trun 0).1.1-truth)+Rls+d*(Real.log (1+Cinfo)+1+
      trueplantStateEnergy p q truth hB M (trim ω)+Rw+Real.log (H/(L/Kprior))+Real.log (1+(N:ℝ)/H))) at hraw
  simp_rw [hVEq,hepsEq,hlevEq] at hraw
  rw [prior_scale_log_clock L H Kprior hL0 hH0 hKp] at hraw
  have hVp : 0≤V 0:=by
    rw [←hVEq]
    simpa only [Paper002.energy,star_trivial] using (hI ω).posSemidef.2 ((s₀ ω).1.1-truth)
  have hMs : 0≤‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2:=sq_nonneg _
  have hlogHL : 0≤Real.log (H/L):=Real.log_nonneg ((le_div_iff₀ hL0).mpr (by simpa using hLH))
  have hell : 0≤Real.log (1+(N:ℝ)/H):=Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hH0.le))
  have hstate:=hinit (s₀ ω)
  have hVscale:=mul_le_mul_of_nonneg_right hA1 hVp
  have hRscale:=mul_le_mul_of_nonneg_right hA1 hR
  have hMscale:=mul_le_mul_of_nonneg_right hAC hMs
  have hHLscale:=mul_le_mul_of_nonneg_right hAd hlogHL
  have hellscale:=mul_le_mul_of_nonneg_right hAd hell
  have hstateScale:=mul_le_mul_of_nonneg_left hstate hd
  have hinner : V 0+Rls+d*(Real.log (1+Cinfo)+1+trueplantStateEnergy p q truth hB M (trim ω)+Rw+
      (Real.log (H/L)+Real.log Kprior)+Real.log (1+(N:ℝ)/H))≤
      A*(1+V 0+‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2+R+Real.log (H/L)+Real.log (1+(N:ℝ)/H)):=by
    dsimp only [R] at hRscale ⊢
    nlinarith only [hVscale,hRscale,hMscale,hHLscale,hellscale,hstateScale,zero_le_one.trans hA1]
  exact hraw.trans ((mul_le_mul_of_nonneg_left hinner hCp).trans_eq (by ring))

end GramCov.LocalEnergy
