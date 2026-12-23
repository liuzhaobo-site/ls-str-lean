import Paper.BurstDataWholeSuccess
import Paper.BurstEventualConditionalCoupling
import Paper.SourceActualCountableFirstStage
import Paper.SourceProductFirstStage
set_option autoImplicit false
set_option maxHeartbeats 16000000
namespace GramCov.GlobalActual
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Asymptotics Paper002 Paper002.Moment
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy GramCov.FrozenDerivative GramCov.FrozenTracking
  GramCov.CanonicalNoise GramCov.GrowthState Paper002.Moment.BurstWindow Paper002.Moment.GuoGlobal
open scoped BigOperators ProbabilityTheory ENNReal Topology
attribute [local instance] sign_path_probability
universe u
-- main.tex340-347,350-366,995-1055. Actual Guo burst data and countable noise restoration discharge every initial budget.
theorem source_original_whole_transition_probability (guo : GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Vec (p+(q+1))) (hp : 1≤p) (a k : ℕ) (Ac Bc D : ℝ[X])
    (hfactorA : 1-impulseOutputPolynomial p q truth=1+D*Ac) (hdk : D.natDegree≤k)
    (hfactor : impulseInputPolynomial p q truth=D*Bc)
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hAdegr : Ac=0 ∨ Ac.natDegree+k≤p) (hBdegr : Bc.natDegree+k<q+1)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q+1)
    (hsize : (a+1)+k+1=p+(q+1))
    (S : (Fin (a+1)→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hRightInv : (GramCov.SourceWeak.numeratorCoefficientMap p (q+1) (a+1) Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat (a+1)) (hW : IsUnit W)
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (cP : Fin (a+1)→ℕ→ℝ)
    (hcPlaw : ∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=
      (sourceWhitenedTransferNumerator p (q+1) (a+1) D S W i:PowerSeries ℝ))
    (Mlyap δlyap Clyap κlyap : ℝ) (hMlyap : 1≤Mlyap) (hδlyap : 0<δlyap)
    (hClyap : 0<Clyap) (hκlyap : 0<κlyap) (hκlyap1 : κlyap<1)
    (hcommon : ∀(state : Paper002.ClosedState p q)(rr ww : ℝ),Paper002.closedGain p q state≠0 →
      ‖WithLp.toLp 2 (state.1.1-truth)‖≤δlyap →
      trueplantStateEnergy p q truth hB Mlyap (Paper002.closedStep p q truth state rr ww)≤
        κlyap*trueplantStateEnergy p q truth hB Mlyap state+Clyap*(rr^2+ww^2))
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s₀ : Paper002.ClosedState p q)
    (r w : ℕ → Ω → ℝ) (hr : ∀ n,Measurable (r n)) (hw : ∀ n,Measurable (w n))
    (hI : s₀.1.2.PosDef) (σ ν γ γ₁ : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hγ : 2/ν<γ) (hγ1 : γ<1) (hγγ₁ : (1+γ)/2<γ₁) (hγ₁ : γ₁<1)
    (hmean : ∀ n,μ[w n|Paper002.fullReferenceFiltration r w hr hw n]=ᵐ[μ] fun _ => 0)
    (hvar : ∀ n,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐ ω ∂μ,∃ Y : ℝ,∀ n,|r n ω|≤Y)
    (hdefined : ∀ᵐ ω ∂μ,∀ n,Paper002.closedGain p q
      (Paper002.closedRun p q truth s₀ (fun j => r j ω) (fun j => w j ω) n)≠0)
    (χ : ℕ→Vec (a+1)) (Cξ : ℝ) (ρ : ℝ) (hρ : 0≤ρ) (hρ1 : ρ<1)
    (hCξ : 0≤Cξ) (hχ : ∀n,‖WithLp.toLp 2 (χ n)‖≤Cξ*ρ^n)
    (Zprior : Matrix (Fin (a+1)) (Fin (k+1)) ℝ)
    (Lstar ζentry : ℝ) (hζ : 0<ζentry)
    :
    let Tfilter:=sourceWhitenedTransferNumerator p (q+1) (a+1) D S W
    let b:=Polynomial.toFn (a+1) Bc
    let Fz:=conjugateState (-W) (companionMatrix b)
    let cz:=(-W)*ᵥinputImpulse b
    let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
    let e : Fin ((a+1)+(k+1))≃Fin (p+(q+1)):=finCongr (by omega)
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let P:=Matrix.reindex e.symm e.symm (rangeProjection (actualImpulseGram p q truth Γs (p+(q+1)))
      (actual_impulse_gram_positive p q truth Γs (p+(q+1))))
    let hbij:=actual_parameter_map_bijective p q (a+1) k Ac Bc hcop hAc hBc hAdegr hBdegr htight hsize S hRightInv W hW
    let F:=Paper002.fullReferenceFiltration r w hr hw
    let Gn:=fun n=>{ω | (∑j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2}
    let Target:=fun n=>{ω | sourceWholeTransitionSuccess p q (a+1) k truth Ac Bc S W hbij Tfilter cP Fz cz
      (Γ*(1-P)) s₀ hI r w χ Zprior δlyap Lstar ζentry γ₁ n ω}
    ∀ᵐω∂μ,∀ᶠn in atTop,ω∈sourceBurstEligible p q truth s₀ r w γ₁ n→ω∈Gn n→
      (3/4:ℝ)≤μ[(Target n).indicator (fun _=>(1:ℝ))|F (n+(p+(q+1)))] ω := by
  classical
  dsimp only
  let F:=Paper002.fullReferenceFiltration r w hr hw
  let Tfilter:=sourceWhitenedTransferNumerator p (q+1) (a+1) D S W
  let b:=Polynomial.toFn (a+1) Bc
  let Fz:=conjugateState (-W) (companionMatrix b)
  let cz:=(-W)*ᵥinputImpulse b
  let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
  let e : Fin ((a+1)+(k+1))≃Fin (p+(q+1)):=finCongr (by omega)
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let P:=Matrix.reindex e.symm e.symm (rangeProjection (actualImpulseGram p q truth Γs (p+(q+1)))
    (actual_impulse_gram_positive p q truth Γs (p+(q+1))))
  let hbij:=actual_parameter_map_bijective p q (a+1) k Ac Bc hcop hAc hBc hAdegr hBdegr htight hsize S hRightInv W hW
  let Gn:=fun n=>{ω | (∑j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2}
  let Target:=fun n=>{ω | sourceWholeTransitionSuccess p q (a+1) k truth Ac Bc S W hbij Tfilter cP Fz cz
    (Γ*(1-P)) s₀ hI r w χ Zprior δlyap Lstar ζentry γ₁ n ω}
  have hrF (j : ℕ):=Paper002.full_reference_measurable r w hr hw j 0
  have hwF (j : ℕ):=Paper002.full_reference_innovation_measurable r w hr hw j
  have hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z (impulseInputPolynomial p q truth)≠0:=by
    intro z hz
    simpa only [input_polynomial_ofFn,GramCov.GrowthState.trueInputCoefficients,Polynomial.eval_map,
      Polynomial.aeval_def] using hB z hz
  obtain ⟨hD,hBcmin⟩:=factored_minimum_phase _ D Bc hfactor hmin
  have hdegree : Bc.natDegree<a+1:=by omega
  have hAdeg : Ac.natDegree≤p:=by
    rcases hAdegr with h|h
    · simpa [h] using (Nat.zero_le p)
    · omega
  have hBdeg : Bc.natDegree<q+1:=by omega
  have hbpoly : Polynomial.ofFn (a+1) b=Bc:=Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hdegree
  have hnegW : IsUnit (-W):=hW.neg
  obtain ⟨s,hs,hsν,hs3⟩:=Paper002.admissible_moment_order ν hν
  have hspos : 0<s:=by linarith
  have hs4 : s≤4:=by linarith
  have h2s : 2/s<1:=(div_lt_one hspos).mpr hs
  obtain ⟨γclock,hclocklow,hclock1⟩:=exists_between h2s
  have hclockpos : 0<γclock:=(div_pos (by norm_num) hspos).trans hclocklow
  have hclockscale : 1<γclock*s/2:=by
    have hh:=(div_lt_iff₀ hspos).mp hclocklow
    nlinarith
  have hγpos : 0<γ:=(div_pos (by norm_num) (by linarith : 0<ν)).trans hγ
  have hγγ : γ<γ₁:=by linarith
  have hγ₁pos : 0<γ₁:=hγpos.trans hγγ
  have factory (ab : ℕ×ℕ) (j : ℕ):=source_burst_data_whole_success_event (μ:=μ.prod (signPathMeasure σ))
    p q a k e truth hB Ac Bc S W hbij hAc D hfactorA hfactor hD hdk hAdeg hBdeg hBcmin Tfilter cP hcPlaw
    b hbpoly (-W) hnegW ρ hρ hρ1 γclock hclockpos.le hclock1
    Mlyap δlyap Clyap κlyap hMlyap hδlyap hClyap hκlyap hκlyap1 hcommon
    (1/((j:ℝ)+1)) ((j:ℝ)+1) (ab.1:ℝ) (σ^2) s (max (ab.2:ℝ) (|σ|^s))
    (by positivity) (by positivity) hσ hs hs4 (le_max_of_le_left (Nat.cast_nonneg ab.2)) (Nat.cast_nonneg ab.1)
    hclockscale γ γ₁ hγpos.le hγγ hγ₁pos hγ₁
  choose cc tol hcc htol fac using factory
  have first:=source_actual_countable_first_stage guo p q truth hp a k Ac Bc D hfactorA hdk hfactor hcop hAc hBc
    hAdegr hBdegr htight hsize S hRightInv W hW hB cP hcPlaw μ s₀ r w hr hw hI σ ν γ γ₁ hσ hν hγ hγ1 hγγ₁ hγ₁
    hmean hvar hhigh href hdefined (fun t _=>χ t) (fun _=>Cξ) ρ hρ hρ1 (fun _=>hCξ) (fun t _=>hχ t)
    Zprior (fun _=>measurable_const) measurable_const s hspos.le hsν.le tol htol
  let Data:=sourceBurstData p q (a+1) k truth P Γ Ac Bc Tfilter cP Fz cz s₀ r w (fun t _=>χ t) (fun _=>Cξ) ρ γ Zprior
  let B : ((ℕ×ℕ)×(ℕ×ℕ))→Set Ω:=fun i=>{ω | ∀n,i.2.2≤n→
    ω∈sourceBurstEligible p q truth s₀ r w γ₁ n→ω∈Gn n→Data (1/((i.2.1:ℝ)+1)) ((i.2.1:ℝ)+1) (tol i.1 i.2.1) n ω}
  let DD:=fun i=>Paper002.jointLocalization μ F r w s i.1∩B i
  let GG:=fun (i : (ℕ×ℕ)×(ℕ×ℕ)) (n : ℕ)=>Gn n∩(sourceBurstEligible p q truth s₀ r w γ₁ n∩
    ({ω | Data (1/((i.2.1:ℝ)+1)) ((i.2.1:ℝ)+1) (tol i.1 i.2.1) n ω}∩
    (sourceMomentPrefixKeep μ F w s i.1.2 (n+(p+(q+1)))∩{ω | ∀j,|r j ω|≤(i.1.1:ℝ)})))
  have hDmeas : ∀i,MeasurableSet[⨆n,F n] (DD i):=first.1
  have hDjoint : ∀i,∀ω∈DD i,ω∈Paper002.jointLocalization μ F r w s i.1:=first.2.1
  have hcover : ∀ᵐω∂μ,∃i,ω∈DD i:=first.2.2.1
  have hGG : ∀i n,MeasurableSet[F (n+(p+(q+1)))] (GG i n):=first.2.2.2.2.1
  have hTarget (n : ℕ) : MeasurableSet[mΩ] (Target n):=source_whole_transition_success_measurable F p q (a+1) k truth
    Ac Bc hAc S W hbij Tfilter cP Fz cz (Γ*(1-P)) s₀ hI r w hrF hwF χ Zprior δlyap Lstar ζentry γ₁ n
  have percell (i : (ℕ×ℕ)×(ℕ×ℕ)) : ∀ᵐω∂μ,ω∈DD i→∀ᶠn in atTop,
      ω∈GG i n→(3/4:ℝ)≤μ[(Target n).indicator (fun _=>(1:ℝ))|F (n+(p+(q+1)))] ω:=by
    apply coupled_known_success_of_eventually μ (signPathMeasure σ) F signFiltration
      (fun n=>n+(p+(q+1))) (tendsto_add_atTop_nat _) (DD i) (hDmeas i) (GG i) Target (hGG i) hTarget
    filter_upwards [fac i.1 i.2.1 Lstar ζentry hζ] with n hn
    let H:=productFiltration F signFiltration
    let rc:=fun j (z : Ω×(ℕ→ℝ))=>boundedReference (i.1.1:ℝ) (r j) z.1
    let wc:=continuedNoise μ F w s 0 (ENNReal.ofReal (i.1.2:ℝ))
    have hd:=source_zero_clock_bounded_continued_data μ F r w hrF hwF σ s hσ hmean hvar i.1.1 i.1.2
    obtain ⟨E,hE,hEP,hEB⟩:=hn H s₀ rc wc hI hd.1 hd.2.1 hd.2.2.1
      (fun j _=>hd.2.2.2.1 j) (fun j _=>hd.2.2.2.2.1 j) (fun j _=>hd.2.2.2.2.2 j) χ Cξ hCξ hχ Zprior
    refine ⟨E,hE,hEP.mono (fun z hz _=>hz),?_⟩
    intro z hzD hzG hzE
    have hdata:=source_product_actual_good_entry_data μ F p q (a+1) k truth P Γ Ac Bc Tfilter cP Fz cz
      s₀ r w s i.1.1 i.1.2 (Gn n) χ Cξ ρ γ γ₁ Zprior (1/((i.2.1:ℝ)+1)) ((i.2.1:ℝ)+1) (tol i.1 i.2.1) n z hzG
    have hsuccess:=hEB z hzE hdata.1 hdata.2
    have hloc:=hDjoint i z.1 hzD
    have hrEq : ∀j,rc j z=r j z.1:=fun j=>bounded_reference_agrees (i.1.1:ℝ) (r j) z.1 (hloc.1 j)
    have hwEq : ∀j,wc j z=w j z.1:=by
      have hh:=continued_noise_equal_on_localization μ F w s 0 i.1.2 z.1 hloc.2 z.2
      exact fun j=>congrFun hh j
    exact (source_whole_transition_success_path_agrees p q (a+1) k truth Ac Bc S W hbij Tfilter cP Fz cz
      (Γ*(1-P)) s₀ hI r w rc wc χ Zprior δlyap Lstar ζentry γ₁ n z.1 z hrEq hwEq).mp hsuccess
  have hall : ∀ᵐω∂μ,∀i,ω∈DD i→∀ᶠn in atTop,ω∈GG i n→(3/4:ℝ)≤
      μ[(Target n).indicator (fun _=>(1:ℝ))|F (n+(p+(q+1)))] ω:=ae_all_iff.mpr percell
  filter_upwards [hcover,hall] with ω hcover hall
  obtain ⟨i,hi⟩:=hcover
  filter_upwards [hall i hi,eventually_ge_atTop i.2.2] with n hn hlate he hg
  have hdata:=hi.2 n hlate he hg
  have hloc:=hDjoint i ω hi
  have hkeep:=source_localization_subset_prefix_keep μ F w s i.1.2 (n+(p+(q+1))) hloc.2
  exact hn ⟨hg,he,hdata,hkeep,hloc.1⟩
end GramCov.GlobalActual
