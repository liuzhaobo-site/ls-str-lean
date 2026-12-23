import Paper.RecordTransientHistory
set_option autoImplicit false
open Polynomial PowerSeries
namespace GramCov.InitialTransient

-- main.tex:227-234. Different valid rational-kernel choices are the same actual causal coefficients.
theorem source_transfer_kernels_unique {ι : Type*} (B : ℝ[X]) (P : ι→ℝ[X]) (c c' : ι→ℕ→ℝ)
    (hB0 : B.coeff 0≠0)
    (hc : ∀i,(B:PowerSeries ℝ)*PowerSeries.mk (c i)=(P i:PowerSeries ℝ))
    (hc' : ∀i,(B:PowerSeries ℝ)*PowerSeries.mk (c' i)=(P i:PowerSeries ℝ)) : c=c' := by
  have hBs : (B:PowerSeries ℝ)≠0:=by
    intro he
    apply hB0
    have hh:=congrArg (PowerSeries.coeff 0) he
    simpa only [Polynomial.coeff_coe,map_zero] using hh
  funext i n
  have hs : PowerSeries.mk (c i)=PowerSeries.mk (c' i):=mul_left_cancel₀ hBs ((hc i).trans (hc' i).symm)
  have hh:=congrArg (PowerSeries.coeff n) hs
  simpa only [PowerSeries.coeff_mk] using hh
end GramCov.InitialTransient
