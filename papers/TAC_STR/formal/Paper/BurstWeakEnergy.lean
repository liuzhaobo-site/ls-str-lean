import Paper.BurstWeakKnown
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Real Matrix Polynomial PowerSeries MeasureTheory Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.SourceWeak Paper002.Moment.BurstWindow

-- latex/main.tex:1041-1048. The finite correction uses the actual negative q history.
theorem initial_history_prefix_energy (D : ℝ[X]) :
    ∃C : ℝ,0≤C ∧ ∀(q : ℤ → ℝ) (N : ℕ),
      (∑n∈Finset.range N,((initialHistoryPolynomial D q).coeff n)^2)≤
        C*‖WithLp.toLp 2 (weakEndState q 0 D.natDegree)‖^2 := by
  let S:=∑j∈Finset.range (D.natDegree+1),|D.coeff j|
  refine ⟨(D.natDegree:ℝ)*S^2,by positivity,?_⟩
  intro q N
  let I:=‖WithLp.toLp 2 (weakEndState q 0 D.natDegree)‖
  have hI : 0≤I:=norm_nonneg _
  have hc (n : ℕ) : |(initialHistoryPolynomial D q).coeff n|≤S*I:=by
    exact finite_initial_history_coefficient_bound D q I hI (fun i=>by
      have hh:=PiLp.norm_apply_le (WithLp.toLp 2 (weakEndState q 0 D.natDegree)) i
      simpa only [weakEndState,PiLp.toLp_apply,Real.norm_eq_abs,zero_sub] using hh) n
  have hzero (n : ℕ) (hn : D.natDegree≤n) : (initialHistoryPolynomial D q).coeff n=0:=by
    simp only [initialHistoryPolynomial,PowerSeries.coeff_trunc,if_neg (by omega : ¬n<D.natDegree)]
  have he : (∑n∈Finset.range N,((initialHistoryPolynomial D q).coeff n)^2)=
      ∑n∈Finset.range (min N D.natDegree),((initialHistoryPolynomial D q).coeff n)^2:=by
    symm
    apply Finset.sum_subset (Finset.range_mono (min_le_left _ _))
    intro n hn hnnot
    have hd : D.natDegree≤n:=by simp only [Finset.mem_range] at hn hnnot;omega
    rw [hzero n hd,zero_pow (by norm_num : (2:ℕ)≠0)]
  rw [he]
  calc
    _≤∑n∈Finset.range (min N D.natDegree),(S*I)^2:=by
      apply Finset.sum_le_sum
      intro n hn
      have hh:=hc n
      nlinarith only [hh,abs_nonneg ((initialHistoryPolynomial D q).coeff n),sq_abs ((initialHistoryPolynomial D q).coeff n),show 0≤S*I by positivity]
    _=(min N D.natDegree:ℕ)*(S*I)^2:=by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    _≤(D.natDegree:ℝ)*(S*I)^2:=mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right N D.natDegree) (sq_nonneg _)
    _=(D.natDegree:ℝ)*S^2*I^2:=by ring

theorem residual_weak_prefix_energy (c : ℕ → ℝ) (hc : Summable (fun n=>|c n|))
    (ε : ℤ → ℝ) (N : ℕ) :
    (∑n∈Finset.range N,(residualWeakSignal c ε (n:ℤ))^2)≤
      (∑'n,|c n|)^2*(∑n∈Finset.range N,(ε (n:ℤ))^2) := by
  simpa only [residualWeakSignal,futureFilterResponse,Int.natCast_nonneg,if_true,Int.toNat_natCast]
    using summable_convolution_prefix_energy c (fun n=>ε (n:ℤ)) hc N

theorem initially_known_weak_prefix_energy (D : ℝ[X]) (c : ℕ → ℝ)
    (hc : Summable (fun n=>|c n|)) :
    ∃C : ℝ,0≤C ∧ ∀(q r : ℤ → ℝ) (N : ℕ),
      (∑n∈Finset.range N,(initialKnownWeakSignal D c q r (n:ℤ))^2)≤
        C*(‖WithLp.toLp 2 (weakEndState q 0 D.natDegree)‖^2+
          ∑n∈Finset.range N,(r (n:ℤ))^2) := by
  obtain ⟨Ci,hCi,hinit⟩:=initial_history_prefix_energy D
  let K:=(∑'n,|c n|)^2
  let C:=2*K*(1+Ci)
  have hK : 0≤K:=sq_nonneg _
  refine ⟨C,by positivity,?_⟩
  intro q r N
  let e:=fun n : ℕ=>(initialHistoryPolynomial D q).coeff n
  have hseries : PowerSeries.mk (fun n : ℕ=>r (n:ℤ)-e n)=
      PowerSeries.mk (fun n : ℕ=>r (n:ℤ))-(initialHistoryPolynomial D q:PowerSeries ℝ):=by
    ext n;simp only [e,PowerSeries.coeff_mk,map_sub,Polynomial.coeff_coe]
  have hyoung:=summable_convolution_prefix_energy c (fun n : ℕ=>r (n:ℤ)-e n) hc N
  rw [hseries] at hyoung
  have heval (n : ℕ) : initialKnownWeakSignal D c q r (n:ℤ)=PowerSeries.coeff n
      (PowerSeries.mk c*(PowerSeries.mk (fun n : ℕ=>r (n:ℤ))-(initialHistoryPolynomial D q:PowerSeries ℝ))):=by
    simp only [initialKnownWeakSignal,Int.natCast_nonneg,if_true,Int.toNat_natCast]
  simp_rw [heval]
  have hsum : (∑n∈Finset.range N,(r (n:ℤ)-e n)^2)≤
      2*((∑n∈Finset.range N,(r (n:ℤ))^2)+(∑n∈Finset.range N,(e n)^2)):=by
    calc
      _≤∑n∈Finset.range N,2*((r (n:ℤ))^2+(e n)^2):=by
        apply Finset.sum_le_sum
        intro n hn
        nlinarith only [sq_nonneg (r (n:ℤ)+e n)]
      _=_:=by rw [←Finset.mul_sum,Finset.sum_add_distrib]
  have hh:=mul_le_mul_of_nonneg_left hsum hK
  have hi:=hinit q N
  change (∑n∈Finset.range N,(e n)^2)≤_ at hi
  have hm:=mul_le_mul_of_nonneg_left hi (by positivity : 0≤2*K)
  have hInon : 0≤‖WithLp.toLp 2 (weakEndState q 0 D.natDegree)‖^2:=sq_nonneg _
  have hrnon : 0≤∑n∈Finset.range N,(r (n:ℤ))^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  change _≤K*_ at hyoung
  dsimp only [C]
  nlinarith only [hyoung,hh,hm,mul_nonneg hK hInon,mul_nonneg (mul_nonneg hK hCi) hrnon]

end GramCov.RecordMeasure
