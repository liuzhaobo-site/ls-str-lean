import Paper.SourceActualPlantData
import Paper.RecordApplication
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace GramCov.GlobalActual
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.RecordMeasure GramCov.GrowthState
open Paper002.Moment.BurstWindow
open scoped BigOperators

-- main.tex:150-154,211-241,350-365. Every canonical input to the ARX main proof is constructed from the original plant.
theorem source_original_arx_main_data (p q : ℕ) (truth : Paper002.Vec (p+(q+1))) (hp : 1≤p)
    (hmin : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (htight : (impulseOutputPolynomial p q truth≠0 ∧ (impulseOutputPolynomial p q truth).natDegree=p) ∨
      (impulseInputPolynomial p q truth).natDegree=q) (v : ℝ) (hv : 0<v) :
    ∃a k : ℕ,∃D Ac Bc : ℝ[X],
    ∃S : (Fin (a+1)→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)),∃W : GramCov.RLS.Mat (a+1),
    ∃cP : Fin (a+1)→ℕ→ℝ,
      D≠0 ∧ D.natDegree≤k ∧
      1-impulseOutputPolynomial p q truth=1+D*Ac ∧ impulseInputPolynomial p q truth=D*Bc ∧
      IsCoprime Ac Bc ∧ Ac.coeff 0=0 ∧ Bc≠0 ∧
      (Ac=0 ∨ Ac.natDegree+k≤p) ∧ Bc.natDegree+k<q+1 ∧
      ((Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q+1) ∧
      (a+1)+k+1=p+(q+1) ∧
      (1+D*Ac-1).natDegree≤p ∧ (D*Bc).natDegree<q+1 ∧
      (∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0) ∧
      (numeratorCoefficientMap p (q+1) (a+1) Ac Bc).comp S=LinearMap.id ∧ IsUnit W ∧
      ∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=
        (sourceWhitenedTransferNumerator p (q+1) (a+1) D S W i:PowerSeries ℝ) := by
  obtain ⟨a,k,D,Ac,Bc,S,W,hpa,hD0,hDdegree,hAssoc,hmodelA,hmodelB,hcop,hAc,hBc,hA,hB,hTight,hsize,hS,hW,hbij,hΓ,hDmin,hBcmin,hextra⟩:=
    GramCov.PlantData.source_actual_plant_coordinate_data p q truth hp hmin htight v hv
  have hD : D≠0 := by
    intro he
    simpa only [he,Polynomial.coeff_zero,zero_ne_one] using hD0
  have hTrueA : (1+D*Ac-1).natDegree≤p := by
    rw [←hmodelA]
    have he : 1-impulseOutputPolynomial p q truth-1= -impulseOutputPolynomial p q truth := by ring
    rw [he,Polynomial.natDegree_neg,output_polynomial_ofFn]
    exact output_increment_degree p (fun i=>truth (Fin.castAdd (q+1) i))
  have hTrueB : (D*Bc).natDegree<q+1 := by
    rw [←hmodelB,input_polynomial_ofFn]
    exact Polynomial.ofFn_natDegree_lt (Nat.zero_lt_succ q) _
  have hminProduct : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0 := by
    intro z hz
    simpa only [←hmodelB,input_polynomial_ofFn,trueInputCoefficients] using hmin z hz
  obtain ⟨cP,habs,hgeom,hcP,hrecord⟩:=source_rational_record_representation
    (d:=k+1) (sourceWhitenedTransferNumerator p (q+1) (a+1) D S W) Bc hBcmin
  exact ⟨a,k,D,Ac,Bc,S,W,cP,hD,hDdegree.le,hmodelA,hmodelB,hcop,hAc,hBc,hA,hB,hTight,hsize,
    hTrueA,hTrueB,hminProduct,hS,hW,hcP⟩

end GramCov.GlobalActual
