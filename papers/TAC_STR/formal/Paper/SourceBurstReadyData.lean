import Paper.SourceBurstData
import Paper.BurstOriginalInitialReady
set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace GramCov.GlobalActual
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Asymptotics Paper002 Paper002.Moment
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy GramCov.FrozenDerivative GramCov.FrozenTracking Paper002.Moment.BurstWindow Paper002.Moment.GuoGlobal
open scoped BigOperators ProbabilityTheory ENNReal Topology
universe u
-- main.tex298–317,325–329,350–366,995–1003. The first-stage data predicate is actually supplied by the original process.
theorem source_actual_burst_ready_data (guo : GuoRegularizedLSBounds.{u})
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
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Paper002.ClosedState p q)
    (r w : ℕ → Ω → ℝ) (hr : ∀ n,Measurable[F 0] (r n)) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hI : s₀.1.2.PosDef) (σ ν γ γ₁ : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hγ : 2/ν<γ) (hγ1 : γ<1) (hγγ₁ : (1+γ)/2<γ₁) (hγ₁ : γ₁<1)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ] fun _ => 0)
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐ ω ∂μ,∃ Y : ℝ,∀ n,|r n ω|≤Y)
    (hdefined : ∀ᵐ ω ∂μ,∀ n,Paper002.closedGain p q
      (Paper002.closedRun p q truth s₀ (fun j => r j ω) (fun j => w j ω) n)≠0)
    (ξ : ℕ→Ω→Vec (a+1)) (Cξ : Ω→ℝ) (ρ : ℝ) (hρ : 0≤ρ) (hρ1 : ρ<1)
    (hCξ : ∀ω,0≤Cξ ω) (hξ : ∀n ω,‖WithLp.toLp 2 (ξ n ω)‖≤Cξ ω*ρ^n)
    (Zprior : Matrix (Fin (a+1)) (Fin (k+1)) ℝ) :

    let Tfilter:=sourceWhitenedTransferNumerator p (q+1) (a+1) D S W
    let b:=Polynomial.toFn (a+1) Bc
    let Fz:=GramCov.CanonicalNoise.conjugateState (-W) (GramCov.CanonicalNoise.companionMatrix b)
    let cz:=(-W)*ᵥGramCov.CanonicalNoise.inputImpulse b
    let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
    let e : Fin ((a+1)+(k+1))≃Fin (p+(q+1)):=finCongr (by omega)
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let P:=Matrix.reindex e.symm e.symm (rangeProjection (actualImpulseGram p q truth Γs (p+(q+1)))
      (actual_impulse_gram_positive p q truth Γs (p+(q+1))))
    let G:=fun n : ℕ=>{ω | (∑j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2}
    (∀n,MeasurableSet[F (n+(p+(q+1)))] (G n)) ∧
    ∀ᵐω∂μ,(∀n,(3/4:ℝ)≤μ[(G n).indicator (fun _=>(1:ℝ))|F n] ω) ∧
      ∃clower Cupper : ℝ,0<clower ∧ 0<Cupper ∧ ∀ε : ℝ,0<ε→∀ᶠn in atTop,
      (|truth (Fin.natAdd p 0)|/2≤|Paper002.closedGain p q
        (Paper002.closedRun p q truth s₀ (fun j=>r j ω) (fun j=>w j ω) n)-truth (Fin.natAdd p 0)| ∧
       (n:ℝ)^γ₁≤(Paper002.closedInput p q (Paper002.closedRun p q truth s₀ (fun j=>r j ω) (fun j=>w j ω) n) (r n ω))^2)→
      ω∈G n→sourceBurstData p q (a+1) k truth P Γ Ac Bc Tfilter cP Fz cz s₀ r w ξ Cξ ρ γ Zprior clower Cupper ε n ω := by
  classical
  dsimp only
  let Tfilter:=sourceWhitenedTransferNumerator p (q+1) (a+1) D S W
  let b:=Polynomial.toFn (a+1) Bc
  let Fz:=GramCov.CanonicalNoise.conjugateState (-W) (GramCov.CanonicalNoise.companionMatrix b)
  let cz:=(-W)*ᵥGramCov.CanonicalNoise.inputImpulse b
  let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
  let e : Fin ((a+1)+(k+1))≃Fin (p+(q+1)):=finCongr (by omega)
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let P:=Matrix.reindex e.symm e.symm (rangeProjection (actualImpulseGram p q truth Γs (p+(q+1)))
    (actual_impulse_gram_positive p q truth Γs (p+(q+1))))
  let hbij:=actual_parameter_map_bijective p q (a+1) k Ac Bc hcop hAc hBc hAdegr hBdegr htight hsize S hRightInv W hW
  have hrdy:=source_original_burst_transition_ready guo p q truth hp a k Ac Bc D hfactorA hdk hfactor hcop hAc hBc
    hAdegr hBdegr htight hsize S hRightInv W hW hB cP hcPlaw μ F s₀ r w hr hw hI σ ν γ γ₁ hσ hν hγ hγ1 hγγ₁ hγ₁
    hmean hvar hhigh href hdefined ξ Cξ ρ hρ hρ1 hCξ hξ Zprior
  refine ⟨hrdy.1,?_⟩
  filter_upwards [hrdy.2] with ω hh
  obtain ⟨clower,Cupper,hcl,hCu,hb⟩:=hh.2
  refine ⟨hh.1,clower,Cupper,hcl,hCu,?_⟩
  intro ε hε
  filter_upwards [hb ε hε] with n hn he hg
  have hd:=hn he.1 he.2 hg
  change sourceBurstData p q (a+1) k truth P Γ Ac Bc Tfilter cP Fz cz s₀ r w ξ Cξ ρ γ Zprior clower Cupper ε n ω
  unfold sourceBurstData
  dsimp only
  refine ⟨hd.1,?_,hd.2.2.2.1,hd.2.2.2.2.1,hd.2.2.2.2.2.1,hd.2.2.2.2.2.2.1,hd.2.2.2.2.2.2.2⟩
  let state:=Paper002.closedRun p q truth s₀ (fun j=>r j ω) (fun j=>w j ω) (n+(p+(q+1)))
  have hEq:=source_coordinate_energy_identity p q (a+1) k truth state.1.1 Ac Bc S W hbij state.1.2
  change (state.1.1-truth)⬝ᵥ(state.1.2*ᵥ(state.1.1-truth))≤_
  rw [←hEq]
  exact hd.2.1

end GramCov.GlobalActual
