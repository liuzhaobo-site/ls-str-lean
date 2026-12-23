import Paper.SourceFirRestart
import Paper.SourceCoolingEnergy
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.FirCooling

theorem fir_physical_error_norm (q : ℕ) (b : Vec (q+1)) (st : Paper002.ClosedState 0 q) :
    ‖WithLp.toLp 2 (st.1.1-Fin.append (fun i : Fin 0=>Fin.elim0 i) b)‖=‖WithLp.toLp 2 (firActualParameter q st-b)‖:=by
  have hh : coordinateSquare (st.1.1-Fin.append (fun i : Fin 0=>Fin.elim0 i) b)=coordinateSquare (firActualParameter q st-b):=by
    simp only [coordinateSquare,Fin.sum_univ_add,Fin.sum_univ_zero,zero_add,Pi.sub_apply,Fin.append_right,firActualParameter]
  rw [coordinate_square_euclidean,coordinate_square_euclidean] at hh
  nlinarith only [hh,norm_nonneg (WithLp.toLp 2 (st.1.1-Fin.append (fun i : Fin 0=>Fin.elim0 i) b)),norm_nonneg (WithLp.toLp 2 (firActualParameter q st-b))]

theorem fir_physical_error_energy (q : ℕ) (b : Vec (q+1)) (st : Paper002.ClosedState 0 q) :
    Paper002.energy st.1.2 (st.1.1-Fin.append (fun i : Fin 0=>Fin.elim0 i) b)=
      (firActualParameter q st-b) ⬝ᵥ(firActualInformation q st*ᵥ(firActualParameter q st-b)):=by
  simp only [Paper002.energy,dotProduct,Matrix.mulVec,Fin.sum_univ_add,Fin.sum_univ_zero,zero_add,Pi.sub_apply,Fin.append_right,firActualParameter,firActualInformation]

theorem fir_information_lower_of_physical (q : ℕ) (st : Paper002.ClosedState 0 q) (L : ℝ)
    (hprior : ∀x : Vec (0+(q+1)),L*coordinateSquare x≤x ⬝ᵥ(st.1.2*ᵥx)) :
    ∀x : Vec (q+1),L*coordinateSquare x≤x ⬝ᵥ(firActualInformation q st*ᵥx):=by
  intro x
  have hh:=hprior (Fin.append (fun i : Fin 0=>Fin.elim0 i) x)
  simpa only [coordinateSquare,dotProduct,Matrix.mulVec,Fin.sum_univ_add,Fin.sum_univ_zero,zero_add,Fin.append_right,firActualInformation] using hh

theorem source_physical_information_lower (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (L : ℝ)
    (hprior : ∀x : Vec (p+(q+1)),L*coordinateSquare x≤x ⬝ᵥ(s₀.1.2*ᵥx)) (n : ℕ) :
    ∀x : Vec (p+(q+1)),L*coordinateSquare x≤x ⬝ᵥ((Paper002.closedRun p q truth s₀ r w n).1.2*ᵥx):=by
  intro x
  rw [Paper002.closed_information,Paper002.information_quadratic]
  exact (hprior x).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun j hj=>sq_nonneg _)))
end GramCov.FirCooling
