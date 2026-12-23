import Paper.SourceFirCoordinates
set_option autoImplicit false
open Real Set Paper002 Paper002.Moment
open Paper002.Moment.FirStoppedScore
open scoped ENNReal Classical
namespace GramCov.FirCooling

theorem fir_future_exit_event_eq {Ω : Type*} (q : ℕ) (b : Vec (q+1))
    (run : ℕ→Ω→Paper002.ClosedState 0 q) (k : ℕ) (δ : ℝ) :
    {ω | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal (‖WithLp.toLp 2
      ((run (k+n) ω).1.1-Fin.append (fun i : Fin 0=>Fin.elim0 i) b)‖)}=
    {ω | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal
      (‖WithLp.toLp 2 (firActualParameter q (run (k+n) ω)-b)‖)} := by
  ext ω
  simp only [Set.mem_setOf_eq,fir_physical_error_norm]
end GramCov.FirCooling
