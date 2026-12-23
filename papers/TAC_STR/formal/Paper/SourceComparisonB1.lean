import Paper.SourceIdealApplication

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators

/-- The actual B.1 energy yields all two deterministic perturbation estimates in B.3, without an assumed d or Gram-energy target. -/
theorem source_actual_comparison_from_loss (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (hb : truth (Fin.natAdd p 0)≠0)
    (Ac Bc : ℝ[X]) (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W)) :
    ∃Creg : ℝ,0≤Creg ∧ ∀
    (s₀ : Paper002.ClosedState p q) (hS : s₀.1.2.PosDef) (r w : ℕ → ℝ) (z : ℕ → Vec m)
    (L H D K Cxi Cphi Cstop δ J X : ℝ) (hL : 1≤L) (hH : L≤H) (hD : 0≤D)
    (hK : 0≤K) (hCphi : 0≤Cphi) (hCstop : 0≤Cstop) (hδ : 0≤δ),
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let E:=strongEmbedding m (k+1)
    let M₀:=Γᵀ*s₀.1.2*Γ
    let φ:=fun n=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w n
    let φr:=fun n=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 n) (r n)
    let o:=fun n=>E*ᵥz n+φr n
    let d:=fun n=>φ n-o n
    let e:=fun n=>coordinateVector (canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w n).1.1 Ac Bc S W hbij)
    let R:=fun t=>Eᵀ*(GramCov.initialReferenceEnvelope M₀ (E*Eᵀ) φr t)⁻¹
    let Xi:=fun t=>∑j∈Finset.range t,(Matrix.vecMulVec (z j) (z j)-(1:Mat m))
    let C:=fun t=>∑j∈Finset.range t,Matrix.vecMulVec (z j) (φr j)
    let bar:=fun t=>R t*ᵥ(∑j∈Finset.range t,w j • o j)
    (∀x : Vec (m+(k+1)),L*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M₀*ᵥx))→
    (∀t : ℕ,‖euclideanOperator (R t)‖≤K/(L+t))→
    (∀t : ℕ,(∑j∈Finset.range t,‖WithLp.toLp 2 (o j)‖^2)≤Cphi*(L+t))→
    ‖WithLp.toLp 2 (physicalHistory p q s₀)‖^2≤D→
    (∀n,Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth 0 w n) 0=E*ᵥz n)→
    ∀ (N : ℕ),
    (∀t<N,∀x : Vec m,‖WithLp.toLp 2 (Xi t*ᵥx)‖^2≤Cxi^2*(L+t)^2*‖WithLp.toLp 2 x‖^2)→
    (∀t<N,‖WithLp.toLp 2 (e t)‖≤δ)→
    (∀t≤N,Paper002.energy (Paper002.closedRun p q truth s₀ r w t).1.2
      ((Paper002.closedRun p q truth s₀ r w t).1.1-truth)+
      (∑j∈Finset.range t,(Paper002.closedResidual p q truth s₀ r w j)^2)≤Cstop*(D+Real.log (1+(t:ℝ)/H)))→
    (∑t∈Finset.range N,‖WithLp.toLp 2 (R t*ᵥ(∑j∈Finset.range t,w j • d j))‖^2)≤J→
    (∑t∈Finset.range N,(‖WithLp.toLp 2 ((R t*E)*ᵥ(C t*ᵥe t))‖^2+
      ‖WithLp.toLp 2 (R t*ᵥ((C t)ᵀ*ᵥ(Eᵀ*ᵥe t)))‖^2))≤X→
    (∑t∈Finset.range N,‖WithLp.toLp 2 (bar t)‖^2)≤
      8*(1+K^2*Cxi^2)*(∑t∈Finset.range N,‖WithLp.toLp 2 (Eᵀ*ᵥe t)‖^2)+
      48*Cphi*K^2*δ^2*(Creg*(1+Cstop))*Real.log (1+(N:ℝ)/H)+
      (16*Paper002.energy s₀.1.2 (s₀.1.1-truth)+8*(J+X)+
        96*(K^2*(Creg*(1+Cstop))*Cstop)*(D+1)^2/L+
        48*Cphi*K^2*δ^2*(Creg*(1+Cstop))*D) := by
  obtain ⟨Creg,hCreg,hinputs⟩:=source_actual_comparison_energy_inputs p q m k truth hB hb Ac Bc S W hbij
  refine ⟨Creg,hCreg,?_⟩
  intro s₀ hS r w z L H D K Cxi Cphi Cstop δ J X hL hH hD hK hCphi hCstop hδ
  dsimp only
  intro hprior hR hphi hhist hnoise N hXi he henergy hmart hcross
  have hHd : 0<H:=lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hL) hH
  have hi:=hinputs s₀ r w z H D Cstop N hS hHd hCstop hhist hnoise henergy
  exact source_actual_comparison_upper p q m k truth Ac Bc S W hbij s₀ hS r w z
    L H D K Cxi Cphi (Creg*(1+Cstop)) Cstop δ J X hL hH hD hK hCphi
    (by positivity) hCstop hδ hprior hR hphi N hXi he hi.1 hi.2 hmart hcross

end GramCov.RecordMeasure
