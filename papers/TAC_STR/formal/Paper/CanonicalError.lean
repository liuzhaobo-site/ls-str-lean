import Paper.FrozenParameter

set_option autoImplicit false
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.FrozenTracking

theorem actual_parameter_map_bijective (p q m k : ℕ) (Ac Bc : ℝ[X])
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q+1)
    (hsize : m+k+1=p+(q+1))
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) :
    Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W) := by
  have hsplit:=canonical_split_bijective p (q+1) m k Ac Bc hcop hAc hBc hA hB htight hsize S hS
  have hw : IsUnit Wᵀ.det:=by rw [Matrix.det_transpose];exact (Matrix.isUnit_iff_isUnit_det W).mp hW
  let U : Coordinates m (k+1)→(Vec m×Vec (k+1)):=fun e=>(Wᵀ*ᵥWithLp.ofLp e.1,WithLp.ofLp e.2)
  have hU : Function.Bijective U := by
    constructor
    · intro e f hef
      have hb:=congrArg Prod.fst hef
      have ha:=congrArg Prod.snd hef
      have hi:=congrArg (fun x : Vec m=>(Wᵀ)⁻¹*ᵥx) hb
      change (Wᵀ)⁻¹*ᵥ(Wᵀ*ᵥWithLp.ofLp e.1)=(Wᵀ)⁻¹*ᵥ(Wᵀ*ᵥWithLp.ofLp f.1) at hi
      simp only [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hw,Matrix.one_mulVec] at hi
      apply Prod.ext
      · ext i
        exact congrFun hi i
      · ext i
        exact congrFun ha i
    · intro x
      refine ⟨(WithLp.toLp 2 ((Wᵀ)⁻¹*ᵥx.1),WithLp.toLp 2 x.2),?_⟩
      apply Prod.ext
      · change Wᵀ*ᵥ((Wᵀ)⁻¹*ᵥx.1)=x.1
        rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hw,Matrix.one_mulVec]
      · rfl
  exact hsplit.comp hU

noncomputable def errorCoefficientMap (p q : ℕ) : Vec (p+(q+1)) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)) where
  toFun v:=((fun i : Fin p=>-v (Fin.castAdd (q+1) i)),(fun j : Fin (q+1)=>v (Fin.natAdd p j)))
  map_add' v u:=by ext <;> simp [add_comm]
  map_smul' a v:=by ext <;> simp

noncomputable def canonicalErrorOperator (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W)) :
    Vec (p+(q+1)) →L[ℝ] Coordinates m (k+1) :=
  LinearMap.toContinuousLinearMap ((LinearEquiv.ofBijective
    (actualParameterMap p (q+1) m k Ac Bc S W) hbij).symm.toLinearMap.comp (errorCoefficientMap p q))

noncomputable def canonicalError (p q m k : ℕ) (truth estimate : Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W)) : Coordinates m (k+1):=
  canonicalErrorOperator p q m k Ac Bc S W hbij (estimate-truth)

theorem canonical_error_reconstruction (p q m k : ℕ) (truth estimate : Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W)) :
    perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W
      (canonicalError p q m k truth estimate Ac Bc S W hbij))=estimate := by
  have hi:= (LinearEquiv.ofBijective (actualParameterMap p (q+1) m k Ac Bc S W) hbij).apply_symm_apply
    ((fun i : Fin p=>-(estimate-truth) (Fin.castAdd (q+1) i)),(fun j : Fin (q+1)=>(estimate-truth) (Fin.natAdd p j)))
  change actualParameterMap p (q+1) m k Ac Bc S W (canonicalError p q m k truth estimate Ac Bc S W hbij)=_ at hi
  rw [hi]
  ext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;> simp [perturbedEstimate]

theorem canonical_error_measurable {Ω : Type*} [MeasurableSpace Ω] (p q m k : ℕ)
    (truth : Vec (p+(q+1))) (estimate : Ω → Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (hm : Measurable estimate) :
    Measurable (fun ω=>canonicalError p q m k truth (estimate ω) Ac Bc S W hbij) :=
  (canonicalErrorOperator p q m k Ac Bc S W hbij).continuous.measurable.comp (hm.sub measurable_const)

end GramCov.FrozenTracking
