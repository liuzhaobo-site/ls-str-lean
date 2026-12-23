import Paper.NormalizedPlantFactors
import Paper.SourceNoiseSpectralRadius
import Paper.SourceCoordinateMatrix
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter Set Paper002
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking GramCov.LocalEnergy
open scoped BigOperators Topology
namespace GramCov.PlantData

-- main.tex:150-154,211-241. All ARX coordinate data are constructed from the original plant orders and minimum phase.
theorem source_plant_coordinate_data (p q : ℕ) (A B : ℝ[X]) (hp : 1≤p)
    (hA0 : A.coeff 0=1) (hB0 : B.coeff 0≠0)
    (hdegA : (A-1).natDegree≤p) (hdegB : B.natDegree<q+1)
    (htight : (A-1≠0 ∧ (A-1).natDegree=p) ∨ B.natDegree=q)
    (hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z B≠0) (v : ℝ) (hv : 0<v) :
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
  classical
  obtain ⟨D,Ac,Bc,hD0,hFA,hFB,hAssoc,hcop⟩:=normalized_gcd_factors A B hB0
  have hD : D≠0:=by intro he;simp [he] at hD0
  have hB : B≠0:=by intro he;simp [he] at hB0
  let k:=D.natDegree
  have hkq : k<q+1:=(Polynomial.natDegree_le_of_dvd ⟨Bc,hFB⟩ hB).trans_lt hdegB
  let a:=p+q-k-1
  have hdim : (a+1)+k+1=p+(q+1):=by dsimp only [a];omega
  have hpa : p≤a+1:=by dsimp only [a];omega
  obtain ⟨hAc,hBc,hAdegr,hBdegr,hT⟩:=source_factor_conditions p (q+1) k A B D Ac Bc
    hA0 hB0 hD0 hFA hFB rfl hdegA hdegB (by simpa only [Nat.add_right_cancel_iff] using htight)
  obtain ⟨S,hS,hsplit,hnum⟩:=exists_canonical_strong_weak_coordinates p (q+1) (a+1) k Ac Bc
    hcop hAc hBc hAdegr hBdegr hT hdim
  have hstable:=factored_minimum_phase B D Bc hFB hmin
  have hBcmap : ∀z : ℂ,‖z‖≤1→(Bc.map Complex.ofRealHom).eval z≠0:=by
    simpa only [Polynomial.aeval_def,Polynomial.eval_map] using hstable.2
  have hBcdegree : Bc.natDegree<a+1:=by omega
  obtain ⟨W,hW,hReach,hL1,hCov,hLimit,hRun⟩:=CanonicalNoise.polynomial_companion_realization.{0} Bc hBcdegree hBcmap v hv
  have hbij:=actual_parameter_map_bijective p q (a+1) k Ac Bc hcop hAc hBc hAdegr hBdegr hT hdim S hS W hW
  refine ⟨a,k,D,Ac,Bc,S,W,hpa,hD0,rfl,hAssoc,?_,hFB,hcop,hAc,hBc,hAdegr,hBdegr,hT,hdim,hS,hW,hbij,
    source_coordinate_bijective p q (a+1) k Ac Bc S W hbij,hstable.1,hstable.2,hReach,hL1,hCov,hLimit,source_canonical_noise_spectralRadius a Bc hBcdegree hBcmap W hW⟩
  have hh:=sub_eq_iff_eq_add.mp hFA
  simpa only [add_comm] using hh
end GramCov.PlantData
