import Paper.SourcePlantCoordinateData
import Paper.BurstPlantSignals
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter Set Paper002
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking GramCov.LocalEnergy GramCov.GrowthState
open Paper002.Moment.BurstWindow
open scoped BigOperators Topology
namespace GramCov.PlantData

-- main.tex:94-101,150-154,211-241. Original truth coefficients supply every factor/coordinate hypothesis used by ARX recovery.
theorem source_actual_plant_coordinate_data (p q : ℕ) (truth : Paper002.Vec (p+(q+1))) (hp : 1≤p)
    (hmin : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (htight : (impulseOutputPolynomial p q truth≠0 ∧ (impulseOutputPolynomial p q truth).natDegree=p) ∨
      (impulseInputPolynomial p q truth).natDegree=q) (v : ℝ) (hv : 0<v) :
    let A:=1-impulseOutputPolynomial p q truth
    let B:=impulseInputPolynomial p q truth
    ∃a k : ℕ,∃D Ac Bc : ℝ[X],
    ∃S : (Fin (a+1)→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)),∃W : GramCov.RLS.Mat (a+1),
      p≤a+1 ∧ D.coeff 0=1 ∧ D.natDegree=k ∧ Associated D (gcd (A-1) B) ∧
      A=1+D*Ac ∧ B=D*Bc ∧ IsCoprime Ac Bc ∧ Ac.coeff 0=0 ∧ Bc≠0 ∧
      (Ac=0 ∨ Ac.natDegree+k≤p) ∧ Bc.natDegree+k<q+1 ∧
      ((Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q+1) ∧
      (a+1)+k+1=p+(q+1) ∧
      (numeratorCoefficientMap p (q+1) (a+1) Ac Bc).comp S=LinearMap.id ∧ IsUnit W ∧
      Function.Bijective (actualParameterMap p (q+1) (a+1) k Ac Bc S W) ∧
      Function.Bijective (fun x : Vec ((a+1)+(k+1))=>sourceCoordinateMatrix p q (a+1) k Ac Bc S W*ᵥx) ∧
      (∀z : ℂ,‖z‖≤1→Polynomial.aeval z D≠0) ∧
      (∀z : ℂ,‖z‖≤1→Polynomial.aeval z Bc≠0) ∧
      let F:=CanonicalNoise.conjugateState (-W) (CanonicalNoise.companionMatrix (Polynomial.toFn (a+1) Bc))
      let c:=(-W)*ᵥCanonicalNoise.inputImpulse (Polynomial.toFn (a+1) Bc)
      (∀x : Vec (a+1),(∀j<a+1,x ⬝ᵥ(F^j*ᵥc)=0)→x=0) ∧
      (∀i,Summable (fun n=>|(F^n*ᵥc) i|)) ∧
      v • CanonicalNoise.impulseCovariance (fun n=>F^n*ᵥc)=1 ∧
      Tendsto (fun n=>v • (∑j∈Finset.range n,vecMulVec (F^j*ᵥc) (F^j*ᵥc))) atTop (𝓝 (1:GramCov.RLS.Mat (a+1))) ∧
      spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1 := by
  dsimp only
  let A:=1-impulseOutputPolynomial p q truth
  let B:=impulseInputPolynomial p q truth
  have hA0 : A.coeff 0=1:=by
    simp only [A,output_polynomial_ofFn,Polynomial.coeff_sub,Polynomial.coeff_one_zero,Polynomial.mul_coeff_zero,Polynomial.coeff_X_zero,zero_mul,sub_zero]
  have hBmap : ∀z : ℂ,‖z‖≤1→(B.map Complex.ofRealHom).eval z≠0:=by
    simpa only [B,input_polynomial_ofFn,trueInputCoefficients] using hmin
  have hB0 : B.coeff 0≠0:=by
    have hz:=hBmap 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero] using hz
  have hdegA : (A-1).natDegree≤p:=by
    have he : A-1= -impulseOutputPolynomial p q truth:=by dsimp only [A];ring
    rw [he,Polynomial.natDegree_neg,output_polynomial_ofFn]
    exact output_increment_degree p (fun i=>truth (Fin.castAdd (q+1) i))
  have hdegB : B.natDegree<q+1:=by
    dsimp only [B]
    rw [input_polynomial_ofFn]
    exact Polynomial.ofFn_natDegree_lt (Nat.zero_lt_succ q) _
  have ht : (A-1≠0 ∧ (A-1).natDegree=p) ∨ B.natDegree=q:=by
    have he : A-1= -impulseOutputPolynomial p q truth:=by dsimp only [A];ring
    simpa only [he,neg_ne_zero,Polynomial.natDegree_neg,B] using htight
  exact source_plant_coordinate_data p q A B hp hA0 hB0 hdegA hdegB ht
    (by simpa only [Polynomial.aeval_def,Polynomial.eval_map] using hBmap) v hv
end GramCov.PlantData
