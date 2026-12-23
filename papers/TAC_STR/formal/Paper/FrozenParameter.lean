import Paper.FrozenHistorySeries
import Paper.FullHistoryDerivative

set_option autoImplicit false
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.FrozenTracking
open Paper002.Moment.BurstWindow

noncomputable def perturbedEstimate (p q : ℕ) (truth : Vec (p+(q+1)))
    (x : (Fin p→ℝ)×(Fin (q+1)→ℝ)) : Vec (p+(q+1)):=truth+Fin.append (-x.1) x.2

theorem perturbed_output_polynomial (p q : ℕ) (truth : Vec (p+(q+1)))
    (x : (Fin p→ℝ)×(Fin (q+1)→ℝ)) :
    1-impulseOutputPolynomial p q (perturbedEstimate p q truth x)=
      1-impulseOutputPolynomial p q truth+outputIncrement p x.1 := by
  rw [output_polynomial_ofFn,output_polynomial_ofFn]
  have he : (fun i : Fin p=>perturbedEstimate p q truth x (Fin.castAdd (q+1) i))=
      (fun i : Fin p=>truth (Fin.castAdd (q+1) i))-x.1 := by
    ext i
    simp [perturbedEstimate,sub_eq_add_neg]
  rw [he,map_sub]
  simp only [outputIncrement]
  ring

theorem perturbed_input_polynomial (p q : ℕ) (truth : Vec (p+(q+1)))
    (x : (Fin p→ℝ)×(Fin (q+1)→ℝ)) :
    impulseInputPolynomial p q (perturbedEstimate p q truth x)=
      impulseInputPolynomial p q truth+Polynomial.ofFn (q+1) x.2 := by
  rw [input_polynomial_ofFn,input_polynomial_ofFn]
  have he : (fun j : Fin (q+1)=>perturbedEstimate p q truth x (Fin.natAdd p j))=
      (fun j : Fin (q+1)=>truth (Fin.natAdd p j))+x.2 := by
    ext j
    simp [perturbedEstimate,sub_eq_add_neg]
  rw [he,map_add]

theorem actual_parameter_history_convolution (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (D Ac Bc : ℝ[X])
    (hA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hB : impulseInputPolynomial p q truth=D*Bc)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (e : Coordinates m (k+1)) (r w : ℕ → ℝ)
    (hgain : perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e) (Fin.natAdd p 0)≠0)
    (n : ℕ) :
    WithLp.toLp 2 (historyVector p q (frozenHistory p q truth
      (perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)) r w (n+1)))=
      ∑ j ∈ Finset.range (n+1),(r j • actualHistoryReferenceCoefficient p q m k D Ac Bc S W (n-j) e+
        w j • actualHistoryNoiseCoefficient p q m k D Ac Bc S W (n-j) e) := by
  have hh:=actual_fixed_history_convolution p q truth
    (perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)) r w hgain n
  dsimp only at hh
  have ha : 1-impulseOutputPolynomial p q (perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e))-1=
      D*Ac+outputIncrement p (actualParameterMap p (q+1) m k Ac Bc S W e).1 := by
    rw [perturbed_output_polynomial,hA]
    ring
  rw [hA,hB,perturbed_output_polynomial,perturbed_input_polynomial,hA,hB] at hh
  have ha2 : 1+D*Ac+outputIncrement p (actualParameterMap p (q+1) m k Ac Bc S W e).1-1=
      D*Ac+outputIncrement p (actualParameterMap p (q+1) m k Ac Bc S W e).1 := by ring
  simp only [ha2] at hh
  ext i
  have he:=congrFun hh i
  change historyVector p q (frozenHistory p q truth
    (perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)) r w (n+1)) i=
    (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin (p+(q+1))=>ℝ) i)
      (∑ j ∈ Finset.range (n+1),(r j • actualHistoryReferenceCoefficient p q m k D Ac Bc S W (n-j) e+
        w j • actualHistoryNoiseCoefficient p q m k D Ac Bc S W (n-j) e))
  simp only [map_sum,map_add,map_smul]
  simpa only [actualHistoryReferenceCoefficient,actualHistoryNoiseCoefficient,PiLp.toLp_apply,
    Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,PiLp.add_apply,PiLp.smul_apply,PiLp.proj] using he

end GramCov.FrozenTracking
