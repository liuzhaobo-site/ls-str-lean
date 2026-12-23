import Paper.BurstAfterBurstCross
import Paper.SourceOriginalScalePreburstSmall
import LegacyPaper002.BurstSource
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Asymptotics Paper002 Paper002.Moment
open scoped BigOperators Topology ProbabilityTheory ENNReal
namespace GramCov.RecordMeasure
open GramCov.SourceWeak Paper002.Moment.BurstWindow Paper002.Moment.GrowthNoise
universe u
-- latex/main.tex:995-1003. Actual original G_n and actual d-step rows extend the accepted-Guo original preburst rate to N=n+d.
theorem source_original_good_burst_cross_small
    (guo : Paper002.Moment.GuoGlobal.GuoRegularizedLSBounds.{u})
    (p q k m : ℕ) (truth : Paper002.Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hD : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z D≠0) (hdk : D.natDegree≤k) (hAc : Ac.coeff 0=0)
    (hAdegr : Ac=0 ∨ Ac.natDegree+k≤p) (hBdegr : Bc.natDegree+k<q+1)
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (F : GramCov.RLS.Mat m) (cn : Paper002.Vec m)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (hc : ∀i,Summable (fun j=>|((F^j)*ᵥcn) i|))
    (Z : Matrix (Fin m) (Fin (k+1)) ℝ) (s₀ : Paper002.ClosedState p q) (hI : s₀.1.2.PosDef)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (fil : Filtration ℕ mΩ) (r w : ℕ→Ω→ℝ) (σ ν γ γ₁ : ℝ)
    (hσ : 0<σ^2) (hν : 2<ν) (hγ : 2/ν<γ) (hγ1 : γ<1)
    (hγ₁ : (1+γ)/2<γ₁) (hγ₁1 : γ₁<1)
    (hr : ∀j,Measurable[fil 0] (r j)) (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (hw : ∀j,Measurable[fil (j+1)] (w j)) (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,positiveConditionalMoment (fil j) μ (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,positiveConditionalMoment (fil j) μ
      (fun x=>ENNReal.ofReal (|w j x|^ν)) ω≤ENNReal.ofReal K)
    (hdefined : ∀ᵐω∂μ,∀n,Paper002.closedGain p q
      (Paper002.closedRun p q truth s₀ (fun j=>r j ω) (fun j=>w j ω) n)≠0)
    (ξ : ℕ→Ω→Fin m→ℝ) (Cξ : Ω→ℝ) (ρ : ℝ) (hρ : 0≤ρ) (hρ1 : ρ<1)
    (hCξ : ∀ω,0≤Cξ ω) (hξ : ∀n ω,‖WithLp.toLp 2 (ξ n ω)‖≤Cξ ω*ρ^n) :
    ∀ᵐω∂μ,
      (∀n : ℕ,(3/4:ℝ)≤μ[({x | (∑j∈Finset.range (p+(q+1)),w (n+j) x^2)≤
        4*((p+(q+1):ℕ):ℝ)*σ^2}.indicator (fun _=>(1:ℝ)))|fil n] ω) ∧
      let qsig:=polynomialFilter Bc (actualInputSignal p q truth s₀ (fun j=>r j ω) (fun j=>w j ω))-
        polynomialFilter Ac (actualOutputSignal p q truth s₀ (fun j=>r j ω) (fun j=>w j ω))
      let Zglobal:=fun N=>Z+crossPrefix
        (fun t=>GramCov.linearNoiseRun F cn (fun j (_ : Unit)=>w j ω) t ()+ξ t ω)
        (fun t=>fun i : Fin (k+1)=>qsig ((t:ℤ)-(i:ℤ))) N
      ∀ε : ℝ,0<ε → ∀ᶠ(n : ℕ) in atTop,
      |truth (Fin.natAdd p 0)|/2≤|Paper002.closedGain p q
        (Paper002.closedRun p q truth s₀ (fun j=>r j ω) (fun j=>w j ω) n)-truth (Fin.natAdd p 0)| →
      (n:ℝ)^γ₁≤(Paper002.closedInput p q
        (Paper002.closedRun p q truth s₀ (fun j=>r j ω) (fun j=>w j ω) n) (r n ω))^2 →
      (∑j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2 →
      ‖GramCov.euclideanOperator (Zglobal (n+(p+(q+1))))‖^2≤ε*
        ((Paper002.closedInput p q (Paper002.closedRun p q truth s₀ (fun j=>r j ω) (fun j=>w j ω) n) (r n ω))^2/
          (Real.log (Real.exp 1+(n:ℝ)))^((p+(q+1))-1))^2 := by
  have hb : truth (Fin.natAdd p 0)≠0:=by
    have hh:=hB 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero,GramCov.GrowthState.trueInputCoefficients] using hh
  let η:=|truth (Fin.natAdd p 0)|/2
  have hη : 0<η:=by dsimp [η];positivity
  have hγ0 : 0≤γ:=(div_nonneg (by norm_num) (by linarith : 0≤ν)).trans hγ.le
  have hγγ₁ : γ<γ₁:=by linarith only [hγ1,hγ₁]
  have hpre:=source_original_scale_preburst_cross_small guo p q k m ((p+(q+1))-1) truth D Ac Bc
    hmodelA hmodelB hD hdk hAc hB F cn hF hc Z s₀ hI μ fil r w σ ν γ γ₁ η hσ hν hγ hγ1 hγ₁ hη
    hr href hw hmean hvar hhigh hdefined ξ Cξ ρ hρ hρ1 hCξ hξ
  have hrows:=original_burst_rows guo p q truth hB μ fil (fun _=>s₀) measurable_const r w hr hw (fun _=>hI)
    σ ν γ γ₁ hσ hν hγ hγγ₁ hγ₁1 hmean hvar hhigh href hdefined
  have hzero : ∀ᵐω∂μ,∃Y : ℝ,∀j : ℕ,|(0:ℝ)|≤Y:=ae_of_all μ (fun _=>⟨0,by simp⟩)
  have hpower:=reference_noise_global_power_bound μ fil (fun (_ : ℕ) (_ : Ω)=>(0:ℝ)) w hw ν γ hν hγ hhigh hzero
  filter_upwards [hpre,hrows,hpower] with ω hp hrw hpower
  obtain ⟨K,hK,hnoise⟩:=hpower
  obtain ⟨Crow,hCrow,hrow⟩:=hrw.2
  let d:=p+(q+1)
  let scaleOrder:=d-1
  let run:=fun n=>Paper002.closedRun p q truth s₀ (fun j=>r j ω) (fun j=>w j ω) n
  let amp:=fun n=>(Paper002.closedInput p q (run n) (r n ω))^2
  let bad:=fun n=>η≤|Paper002.closedGain p q (run n)-truth (Fin.natAdd p 0)|
  let l : Filter ℕ:=atTop ⊓ Filter.principal {n | bad n}
  let Good:=fun n U=>U=amp n ∧ (∑j∈Finset.range d,w (n+j) ω^2)≤4*(d:ℝ)*σ^2
  let B:=(d:ℝ)*Crow
  have hB0 : 0≤B:=by dsimp [B];positivity
  have hburst : ∀ᶠ(n : ℕ) in l,∀U : ℝ,(n:ℝ)^γ₁≤U → Good n U →
      let κ:=Real.log (Real.exp 1+(n:ℝ))
      (∑t∈Finset.range d,‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth s₀
        (fun j=>r j ω) (fun j=>w j ω) (n+t))‖^2)≤B*(U/κ^scaleOrder)*κ^(2*scaleOrder):=by
    have hbads : ∀ᶠn in l,bad n:=(eventually_mem_principal {n|bad n}).filter_mono inf_le_right
    filter_upwards [hrow.filter_mono (show l≤atTop from inf_le_left),hbads] with n hn hbad U hU hGood
    let κ:=Real.log (Real.exp 1+(n:ℝ))
    have hκ : 1≤κ:=by
      dsimp [κ]
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
        (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) n))
    have hUeq : U=amp n:=hGood.1
    have hUactual : (n:ℝ)^γ₁≤amp n:=hU.trans_eq hUeq
    have hlocal:=(hn hbad hUactual hGood.2).1
    have hsum : (∑t∈Finset.range d,‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth s₀
        (fun j=>r j ω) (fun j=>w j ω) (n+t))‖^2)≤(d:ℝ)*Crow*U*κ^scaleOrder:=by
      calc
        _≤∑t∈Finset.range d,Crow*U*κ^scaleOrder:=by
          apply Finset.sum_le_sum
          intro t ht
          have htlt:=Finset.mem_range.mp ht
          have hh:=hlocal t htlt
          rw [coordinate_square_euclidean] at hh
          have hp : κ^t≤κ^scaleOrder:=pow_le_pow_right₀ hκ (by dsimp [scaleOrder];omega)
          have hm:=mul_le_mul_of_nonneg_left hp (mul_nonneg hCrow.le ((Real.rpow_nonneg (Nat.cast_nonneg n) γ₁).trans hU))
          change _≤Crow*U*κ^scaleOrder
          change ‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth s₀
            (fun j=>r j ω) (fun j=>w j ω) (n+t))‖^2≤Crow*amp n*κ^t at hh
          rw [←hUeq] at hh
          exact hh.trans hm
        _=_:=by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul];ring
    have he : (d:ℝ)*Crow*U*κ^scaleOrder=B*(U/κ^scaleOrder)*κ^(2*scaleOrder):=by
      dsimp only [B]
      rw [mul_comm 2 scaleOrder,pow_mul]
      field_simp
    exact hsum.trans_eq he
  have hfull:=source_actual_after_burst_cross_small p q m k d scaleOrder Ac Bc hAc hAdegr hBdegr truth s₀
    (fun j=>r j ω) (fun j=>w j ω) F cn hc γ γ₁ K ρ hγ0 hγγ₁ hK.le hρ hρ1.le
    (fun j=>by simpa only [zero_pow (by norm_num : (2:ℕ)≠0),zero_add] using hnoise j)
    (fun t=>ξ t ω) (Cξ ω) (hCξ ω) (fun t=>hξ t ω) Z B hB0 l inf_le_left Good
  refine ⟨hrw.1,?_⟩
  dsimp only
  intro ε hε
  have he:=hfull hp hburst ε hε
  have he':=eventually_inf_principal.mp he
  filter_upwards [he'] with n hn hbad hlarge hgood
  exact hn hbad (amp n) hlarge ⟨rfl,hgood⟩

end GramCov.RecordMeasure
