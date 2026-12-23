import Paper.FrozenPhysicalSeries
import Paper.ActualReferenceDerivative
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false
namespace GramCov.FrozenDerivative
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
open scoped BigOperators Topology

theorem source_frozen_derivative_complete (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) :
    let N:=fun β : EuclideanSpace ℝ (Fin m)=>parameterPolynomial (actualNumeratorOperator m W β)
    Function.Injective N ∧
    (∀e : Coordinates m (k+1),
      physicalNumerator Ac Bc (1+D*Ac+outputIncrement p (actualParameterMap p (q+1) m k Ac Bc S W e).1)
        (D*Bc+Polynomial.ofFn (q+1) (actualParameterMap p (q+1) m k Ac Bc S W e).2)=N e.1) ∧
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧
      ∀e : Coordinates m (k+1),‖e‖≤δ→
      let x:=actualParameterMap p (q+1) m k Ac Bc S W e
      let A:=1+D*Ac
      let B:=D*Bc
      let Ah:=A+outputIncrement p x.1
      let Bh:=B+Polynomial.ofFn (q+1) x.2
      let H:=A*Bh-B*(Ah-1)
      PowerSeries.constantCoeff (H : PowerSeries ℝ)≠0 ∧
      (∀R Z Y U : PowerSeries ℝ,
        (A : PowerSeries ℝ)*Y=(B : PowerSeries ℝ)*U+Z→
        (Bh : PowerSeries ℝ)*U=((Ah-1 : ℝ[X]) : PowerSeries ℝ)*Y+R→
        ∀i : Fin (p+q),historySeries p q Y U i=
          physicalNoiseSeries p q A B Ah Bh i*Z+
          ((physicalReferencePolynomials p q A B i : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹)*R) ∧
      (∀Z Y U : PowerSeries ℝ,
        (A : PowerSeries ℝ)*Y=(B : PowerSeries ℝ)*U+Z→
        (Bh : PowerSeries ℝ)*U=((Ah-1 : ℝ[X]) : PowerSeries ℝ)*Y→
        (Bc : PowerSeries ℝ)*U-(Ac : PowerSeries ℝ)*Y=
          (N e.1 : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹*Z) ∧
      ∀v : Coordinates m (k+1),∀j : ℕ,
        DifferentiableAt ℝ (actualPhysicalNoiseCoefficient p q m k D Ac Bc S W j) e ∧
        ‖fderiv ℝ (actualPhysicalNoiseCoefficient p q m k D Ac Bc S W j) e v‖≤
          C*ρ^j*(‖v.1‖+‖e.1‖*‖v.2‖) ∧
        DifferentiableAt ℝ (actualPhysicalReferenceCoefficient p q m k D Ac Bc S W j) e ∧
        ‖fderiv ℝ (actualPhysicalReferenceCoefficient p q m k D Ac Bc S W j) e v‖≤
          C*ρ^j*(‖v.1‖+‖v.2‖) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro β γ he
    change parameterPolynomial (actualNumeratorOperator m W β)=parameterPolynomial (actualNumeratorOperator m W γ) at he
    rw [actual_numerator_operator_polynomial,actual_numerator_operator_polynomial] at he
    have hh:=whitened_numerator_injective m W hW he
    exact congrArg (WithLp.toLp 2) hh
  · intro e
    exact actual_numerator_independent p (q+1) m k D Ac Bc hAc hA hB hsize S hS W e
  obtain ⟨δn,Cn,ρn,hδn,hCn,hρn,hρn1,hn⟩:=
    actual_uniform_physical_noise_derivative p q m k D Ac Bc hAc hA hB hsize hTrueA hTrueB hmin S hS W
  obtain ⟨δr,Cr,ρr,hδr,hCr,hρr,hρr1,hr⟩:=
    actual_uniform_physical_reference_derivative p q m k D Ac Bc hTrueA hTrueB hmin S W
  let base:=actualBaseCoefficients p (q+1) (D*Bc)
  let Den:=actualDenominatorOperator p (q+1) m k (1+D*Ac) (D*Bc) Ac Bc S W
  have hbase : parameterPolynomial base=D*Bc:=
    Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (show (D*Bc).natDegree<p+(q+1)-1+1 by omega)
  obtain ⟨δi,Ui,Vi,ρi,hδi,hUi,hVi,hρi,hρi1,hi⟩:=affine_inverse_uniform base Den (by simpa only [hbase] using hmin)
  refine ⟨min δn (min δr δi),max Cn Cr,max ρn ρr,lt_min hδn (lt_min hδr hδi),
    hCn.trans (le_max_left _ _),hρn.trans_le (le_max_left _ _),max_lt hρn1 hρr1,?_⟩
  intro e he
  let x:=actualParameterMap p (q+1) m k Ac Bc S W e
  let A:=1+D*Ac
  let B:=D*Bc
  let Ah:=A+outputIncrement p x.1
  let Bh:=B+Polynomial.ofFn (q+1) x.2
  let H:=A*Bh-B*(Ah-1)
  have hen : ‖e‖≤δn:=he.trans (min_le_left _ _)
  have her : ‖e‖≤δr:=(he.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hei : ‖e‖≤δi:=(he.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hH : PowerSeries.constantCoeff (H : PowerSeries ℝ)≠0:=by
    have hh:=(hi e hei).1
    have hd:=actual_annihilator_polynomial_affine p (q+1) A B hTrueA hTrueB
      (actualParameterMap p (q+1) m k Ac Bc S W) e
    change (affineDenominator base Den e).coeff 0≠0 at hh
    have hd' : affineDenominator base Den e=H:=hd
    rw [hd'] at hh
    simpa only [Polynomial.constantCoeff_coe] using hh
  refine ⟨hH,?_,?_,?_⟩
  · intro R Z Y U hp hc i
    exact frozen_physical_series p q A B Ah Bh R Z Y U hH hp hc i
  · intro Z Y U hp hc
    obtain ⟨hY,hU⟩:=frozen_zero_reference_solution A B Ah Bh Z Y U hH hp hc
    have hN : physicalNumerator Ac Bc Ah Bh=parameterPolynomial (actualNumeratorOperator m W e.1):=
      actual_numerator_independent p (q+1) m k D Ac Bc hAc hA hB hsize S hS W e
    change (Bc : PowerSeries ℝ)*U-(Ac : PowerSeries ℝ)*Y=
      (parameterPolynomial (actualNumeratorOperator m W e.1) : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹*Z
    have hY' : Y=(Bh : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹*Z:=hY
    have hU' : U=((Ah-1 : ℝ[X]) : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹*Z:=hU
    rw [←hN,hY',hU']
    simp only [physicalNumerator,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_one]
    ring
  · intro v j
    have hnj:=hn e hen v j
    have hrj:=hr e her v j
    refine ⟨hnj.1,?_,hrj.1,?_⟩
    · exact enlarge_geometric_bound _ Cn (max Cn Cr) ρn (max ρn ρr) _ j hCn
        (le_max_left _ _) hρn.le (le_max_left _ _) (by positivity) hnj.2
    · have hnorm : ‖v‖≤‖v.1‖+‖v.2‖:=by
        rw [Prod.norm_def]
        exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
      exact (hrj.2.trans (mul_le_mul_of_nonneg_left hnorm
        (mul_nonneg hCr (pow_nonneg hρr.le j)))).trans
        (enlarge_geometric_bound _ Cr (max Cn Cr) ρr (max ρn ρr) _ j hCr
          (le_max_right _ _) hρr.le (le_max_right _ _) (by positivity) le_rfl)
end GramCov.FrozenDerivative
