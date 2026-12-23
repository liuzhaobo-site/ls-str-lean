import Paper.BurstRecordStateBound
import LegacyPaper002.BurstSignals
import Paper.SourceNoiseState
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace GramCov.RecordMeasure
open Paper002 Paper002.Moment Paper002.Moment.BurstWindow GramCov.SourceWeak

-- latex/main.tex:325-329,977-979. Bounds concern the actual retained record, initialized at -k.
theorem polynomial_filter_prefix_bound (P : ℝ[X]) (x : ℤ → ℝ) (a b : ℤ) (L : ℝ)
    (hx : ∀ t : ℤ,a-(P.natDegree:ℤ)≤t → t<b → |x t|≤L)
    (t : ℤ) (hta : a≤t) (htb : t<b) :
    |polynomialFilter P x t|≤(∑ j∈Finset.range (P.natDegree+1),|P.coeff j|)*L := by
  rw [polynomial_filter_coefficients,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [abs_mul]
  have hjd := Finset.mem_range.mp hj
  exact mul_le_mul_of_nonneg_left (hx (t-(j:ℤ)) (by omega) (by omega)) (abs_nonneg _)

theorem source_record_prefix_bound (p q m k : ℕ) (Ac Bc : ℝ[X])
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k≤q)
    (P : Fin m → ℝ[X]) (c : Fin m → ℕ → ℝ)
    (hc : ∀ i,Summable (fun n : ℕ=>|c i n|)) :
    ∃ C : ℝ,0<C ∧ ∀ (Y U : ℤ → ℝ) (N : ℕ) (L : ℝ),0≤L →
      (∀ t : ℤ,-(p:ℤ)≤t → t<(N:ℤ) → |Y t|≤L) →
      (∀ t : ℤ,-(q:ℤ)≤t → t<(N:ℤ) → |U t|≤L) →
      ‖WithLp.toLp 2 (actualRecordState P Bc k (-(k:ℤ)) (N:ℤ)
        (polynomialFilter Bc U-polynomialFilter Ac Y) c)‖^2≤C*L^2 := by
  obtain ⟨C,hC,hCb⟩:=actual_record_state_prefix_bound P Bc k c hc
  let K := (∑ j∈Finset.range (Bc.natDegree+1),|Bc.coeff j|)+
    (∑ j∈Finset.range (Ac.natDegree+1),|Ac.coeff j|)
  have hK : 0≤K := by dsimp [K];positivity
  refine ⟨1+C*K^2,by positivity,?_⟩
  intro Y U N L hL hY hU
  have hb (t : ℤ) (hta : -(k:ℤ)≤t) (htb : t<(N:ℤ)) :
      |polynomialFilter Bc U t|≤(∑ j∈Finset.range (Bc.natDegree+1),|Bc.coeff j|)*L :=
    polynomial_filter_prefix_bound Bc U (-(k:ℤ)) (N:ℤ) L
      (fun s hs ht=>hU s (by omega) ht) t hta htb
  have ha (t : ℤ) (hta : -(k:ℤ)≤t) (htb : t<(N:ℤ)) :
      |polynomialFilter Ac Y t|≤(∑ j∈Finset.range (Ac.natDegree+1),|Ac.coeff j|)*L := by
    rcases hA with rfl|hA
    · simp
    · exact polynomial_filter_prefix_bound Ac Y (-(k:ℤ)) (N:ℤ) L
        (fun s hs ht=>hY s (by omega) ht) t hta htb
  have hh:=hCb (-(k:ℤ)) (N:ℤ) (polynomialFilter Bc U-polynomialFilter Ac Y) (K*L)
    (mul_nonneg hK hL) (fun t hta htb=>(abs_sub _ _).trans (by
      have hb':=hb t hta htb
      have ha':=ha t hta htb
      change _≤K*L
      dsimp only [K]
      nlinarith only [hb',ha']))
  nlinarith only [hh,sq_nonneg L]

-- The finite initial history is already included in the true regressor at time zero.
theorem actual_signal_prefix_bound (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → ℝ) (N : ℕ) (hN : 0<N) (A : ℝ) (hA : 0≤A)
    (hφ : ∀ j<N,coordinateSquare (Paper002.closedTrajectory p q truth s₀ r w j)≤A)
    (hw : ∀ j<N,w j^2≤A) :
    (∀ t : ℤ,-(p:ℤ)≤t → t<(N:ℤ) →
      |actualOutputSignal p q truth s₀ r w t|≤Real.sqrt ((2*coordinateSquare truth+2)*A)) ∧
    (∀ t : ℤ,-(q:ℤ)≤t → t<(N:ℤ) →
      |actualInputSignal p q truth s₀ r w t|≤Real.sqrt ((2*coordinateSquare truth+2)*A)) := by
  have ht : 0≤coordinateSquare truth := Finset.sum_nonneg (fun i hi=>sq_nonneg _)
  have hscale : A≤(2*coordinateSquare truth+2)*A := by nlinarith only [mul_nonneg ht hA,hA]
  have hsqrt : 0≤(2*coordinateSquare truth+2)*A := by positivity
  have hcoord (j : ℕ) (hj : j<N) (i : Fin (p+(q+1))) :
      (Paper002.closedTrajectory p q truth s₀ r w j i)^2≤A :=
    (Finset.single_le_sum (fun l _=>sq_nonneg (Paper002.closedTrajectory p q truth s₀ r w j l))
      (Finset.mem_univ i)).trans (hφ j hj)
  have hout (n : ℕ) (hn : n<N) :
      (Paper002.closedTrajectory p q truth s₀ r w n ⬝ᵥtruth+w n)^2≤(2*coordinateSquare truth+2)*A := by
    have hc : (Paper002.closedTrajectory p q truth s₀ r w n ⬝ᵥtruth)^2≤
        coordinateSquare (Paper002.closedTrajectory p q truth s₀ r w n)*coordinateSquare truth := by
      simpa only [dotProduct,coordinateSquare] using
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (Paper002.closedTrajectory p q truth s₀ r w n) truth)
    have hc' := mul_le_mul_of_nonneg_right (hφ n hn) ht
    nlinarith only [hc,hc',hw n hn,sq_nonneg (Paper002.closedTrajectory p q truth s₀ r w n ⬝ᵥtruth-w n)]
  constructor
  · intro t hta htb
    apply (Real.le_sqrt (abs_nonneg _) hsqrt).2
    rw [sq_abs]
    cases t with
    | ofNat n=>simpa only [actualOutputSignal] using hout n (by change (n:ℤ)<(N:ℤ) at htb;exact_mod_cast htb)
    | negSucc j=>
      have hj : j<p := by omega
      have hh:=hcoord 0 hN (Fin.castAdd (q+1) ⟨j,hj⟩)
      simp only [Paper002.closedTrajectory,Paper002.closedPhi,Paper002.closedRegressor,Paper002.closedRun,Fin.append_left] at hh
      exact hh.trans hscale
  · intro t hta htb
    apply (Real.le_sqrt (abs_nonneg _) hsqrt).2
    rw [sq_abs]
    cases t with
    | ofNat n=>
      have hh:=hcoord n (by change (n:ℤ)<(N:ℤ) at htb;exact_mod_cast htb) (Fin.natAdd p 0)
      simpa only [actualInputSignal,Paper002.closedTrajectory,Paper002.closedPhi,Paper002.closedRegressor,Fin.append_right,Fin.cons_zero] using hh.trans hscale
    | negSucc j=>
      have hj : j<q := by omega
      have hh:=hcoord 0 hN (Fin.natAdd p (Fin.succ ⟨j,hj⟩))
      simp only [Paper002.closedTrajectory,Paper002.closedPhi,Paper002.closedRegressor,Paper002.closedRun,Fin.append_right,Fin.cons_succ] at hh
      exact hh.trans hscale


theorem actual_source_record_state_prefix_bound (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k≤q)
    (P : Fin m → ℝ[X]) (c : Fin m → ℕ → ℝ)
    (hc : ∀ i,Summable (fun n : ℕ=>|c i n|)) :
    ∃ C : ℝ,0<C ∧ ∀ (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ),0<N →
      ∀ A : ℝ,0≤A →
      (∀ j<N,coordinateSquare (Paper002.closedTrajectory p q truth s₀ r w j)≤A) →
      (∀ j<N,w j^2≤A) →
      ‖WithLp.toLp 2 (actualRecordState P Bc k (-(k:ℤ)) (N:ℤ)
        (polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
          polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) c)‖^2≤C*A := by
  obtain ⟨C,hC,hCb⟩:=source_record_prefix_bound p q m k Ac Bc hA hB P c hc
  have htruth : 0≤coordinateSquare truth:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  refine ⟨C*(2*coordinateSquare truth+2),by positivity,?_⟩
  intro s₀ r w N hN A hA hφ hw
  have hs:=actual_signal_prefix_bound p q truth s₀ r w N hN A hA hφ hw
  have hh:=hCb (actualOutputSignal p q truth s₀ r w) (actualInputSignal p q truth s₀ r w) N
    (Real.sqrt ((2*coordinateSquare truth+2)*A)) (Real.sqrt_nonneg _) hs.1 hs.2
  rw [Real.sq_sqrt (show 0≤(2*coordinateSquare truth+2)*A by positivity)] at hh
  simpa only [mul_assoc] using hh

end GramCov.RecordMeasure
