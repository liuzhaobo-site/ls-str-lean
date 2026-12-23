import Paper.SourceCovarianceInformation
import Paper.FrozenSignal
import Paper.StableKernel

set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators

noncomputable def prefixConvolutionKernel (c : ℕ→ℝ) {N : ℕ} (i j : Fin N) : ℝ:=
  if i.val≤j.val then c (j.val-i.val) else 0

/-- Absolute summability controls each finite convolution column, including its current tap. -/
theorem prefix_convolution_column (c : ℕ→ℝ) (hc : Summable (fun n=>|c n|)) (N : ℕ) (j : Fin N) :
    (∑i,|prefixConvolutionKernel c i j|)≤∑'n,|c n| := by
  classical
  let s:=Finset.univ.filter (fun i : Fin N=>i.val≤j.val)
  have hi : Set.InjOn (fun i : Fin N=>j.val-i.val) s:=by
    intro a ha b hb he
    have ha':=(Finset.mem_filter.mp ha).2
    have hb':=(Finset.mem_filter.mp hb).2
    dsimp at he
    apply Fin.ext
    omega
  have he : (∑i,|prefixConvolutionKernel c i j|)=∑i∈s,|c (j.val-i.val)|:=by
    simp only [prefixConvolutionKernel,apply_ite abs,abs_zero,s,Finset.sum_filter]
  rw [he,←Finset.sum_image (f:=fun n : ℕ=>|c n|) (g:=fun i : Fin N=>j.val-i.val) hi]
  exact hc.sum_le_tsum _ (fun _ _=>abs_nonneg _)

/-- Absolute summability also controls every finite convolution row. -/
theorem prefix_convolution_row (c : ℕ→ℝ) (hc : Summable (fun n=>|c n|)) (N : ℕ) (i : Fin N) :
    (∑j,|prefixConvolutionKernel c i j|)≤∑'n,|c n| := by
  classical
  let s:=Finset.univ.filter (fun j : Fin N=>i.val≤j.val)
  have hi : Set.InjOn (fun j : Fin N=>j.val-i.val) s:=by
    intro a ha b hb he
    have ha':=(Finset.mem_filter.mp ha).2
    have hb':=(Finset.mem_filter.mp hb).2
    dsimp at he
    apply Fin.ext
    omega
  have he : (∑j,|prefixConvolutionKernel c i j|)=∑j∈s,|c (j.val-i.val)|:=by
    simp only [prefixConvolutionKernel,apply_ite abs,abs_zero,s,Finset.sum_filter]
  rw [he,←Finset.sum_image (f:=fun n : ℕ=>|c n|) (g:=fun j : Fin N=>j.val-i.val) hi]
  exact hc.sum_le_tsum _ (fun _ _=>abs_nonneg _)

/-- Finite-prefix convolution Young inequality for an arbitrary summable stable kernel. -/
theorem summable_convolution_prefix_energy (c a : ℕ→ℝ) (hc : Summable (fun n=>|c n|)) (N : ℕ) :
    (∑t∈Finset.range N,(PowerSeries.coeff t (PowerSeries.mk c*PowerSeries.mk a))^2)≤
      (∑'n,|c n|)^2*(∑t∈Finset.range N,(a t)^2) := by
  classical
  have he (t : Fin N) : PowerSeries.coeff t.val (PowerSeries.mk c*PowerSeries.mk a)=
      ∑i : Fin N,prefixConvolutionKernel c i t*a i.val:=by
    rw [mul_comm (PowerSeries.mk c),PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [PowerSeries.coeff_mk]
    simp only [prefixConvolutionKernel]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>(if i≤t.val then c (t.val-i) else 0)*a i) N]
    symm
    calc
      _=∑i∈Finset.range (t.val+1),(if i≤t.val then c (t.val-i) else 0)*a i:=by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega : t.val+1≤N))
        intro i hi hnot
        have hh : ¬i≤t.val:=by simp only [Finset.mem_range] at hnot;omega
        rw [if_neg hh,zero_mul]
      _=_:=by
        apply Finset.sum_congr rfl
        intro i hi
        rw [if_pos (by have hh:=Finset.mem_range.mp hi;omega)]
        ring
  have hh:=finite_filter_energy (fun t i : Fin N=>prefixConvolutionKernel c i t)
    (fun i : Fin N=>a i.val) (∑'n,|c n|) (∑'n,|c n|)
    (fun t=>prefix_convolution_column c hc N t) (fun i=>prefix_convolution_row c hc N i)
    (tsum_nonneg (fun n=>abs_nonneg _))
  rw [←Fin.sum_univ_eq_sum_range (fun t : ℕ=>(PowerSeries.coeff t (PowerSeries.mk c*PowerSeries.mk a))^2) N,
    ←Fin.sum_univ_eq_sum_range (fun t : ℕ=>(a t)^2) N]
  simpa only [he,pow_two] using hh

/-- The original minimum-phase polynomial has a genuine finite-prefix two-sided Gram comparison. -/
theorem source_polynomial_filter_gram (B : ℝ[X])
    (hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z B≠0) :
    ∃C : ℝ,1≤C ∧ ∀(f : Signal), (∀j<0,f j=0)→∀N : ℕ,
      (∑t∈Finset.range N,(f (t:ℤ))^2)≤C*(∑t∈Finset.range N,(polynomialFilter B f (t:ℤ))^2) ∧
      (∑t∈Finset.range N,(polynomialFilter B f (t:ℤ))^2)≤C*(∑t∈Finset.range N,(f (t:ℤ))^2) := by
  obtain ⟨c,hc0,hc,hgeom,hinv⟩:=minimum_phase_causal_inverse B hmin
  have hBc : Summable (fun n=>|B.coeff n|):=by
    apply summable_of_ne_finset_zero (s:=Finset.range (B.natDegree+1))
    intro n hn
    have hd : B.natDegree<n:=by simpa only [Finset.mem_range,not_lt] using hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd,abs_zero]
  let C:=max 1 (max ((∑'n,|c n|)^2) ((∑'n,|B.coeff n|)^2))
  refine ⟨C,le_max_left _ _,?_⟩
  intro f hf N
  let g:=fun n : ℕ=>polynomialFilter B f (n:ℤ)
  have hgf : PowerSeries.mk g=(B:PowerSeries ℝ)*PowerSeries.mk (fun n : ℕ=>f (n:ℤ)):=by
    ext n
    simp only [PowerSeries.coeff_mk,g]
    exact zero_prehistory_filter_series B f hf n
  have hfg : PowerSeries.mk (fun n : ℕ=>f (n:ℤ))=PowerSeries.mk c*PowerSeries.mk g:=by
    rw [hgf,←mul_assoc,mul_comm (PowerSeries.mk c) (B:PowerSeries ℝ),hinv,one_mul]
  have hlo:=summable_convolution_prefix_energy c g hc N
  have hup:=summable_convolution_prefix_energy (fun n=>B.coeff n) (fun n : ℕ=>f (n:ℤ)) hBc N
  have hpoly : PowerSeries.mk (fun n=>B.coeff n)=(B:PowerSeries ℝ):=by ext n;simp
  rw [hpoly,←hgf] at hup
  rw [←hfg] at hlo
  simp only [PowerSeries.coeff_mk] at hlo hup
  have hnonf : 0≤∑t∈Finset.range N,(f (t:ℤ))^2:=Finset.sum_nonneg (fun t ht=>sq_nonneg _)
  have hnong : 0≤∑t∈Finset.range N,(g t)^2:=Finset.sum_nonneg (fun t ht=>sq_nonneg _)
  have hC1 : (∑'n,|c n|)^2≤C:=(le_max_left _ _).trans (le_max_right _ _)
  have hC2 : (∑'n,|B.coeff n|)^2≤C:=(le_max_right _ _).trans (le_max_right _ _)
  exact ⟨hlo.trans (mul_le_mul_of_nonneg_right hC1 hnong),hup.trans (mul_le_mul_of_nonneg_right hC2 hnonf)⟩

/-- The two-sided finite Gram comparison is valid in every test direction, with one constant before the sequence, horizon and direction. -/
theorem source_polynomial_vector_filter_gram (B : ℝ[X])
    (hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z B≠0) :
    ∃C : ℝ,1≤C ∧ ∀(d : ℕ)(v : ℤ→Vec d),(∀j<0,v j=0)→∀(N : ℕ)(x : Vec d),
      (∑t∈Finset.range N,(x ⬝ᵥv (t:ℤ))^2)≤
        C*(∑t∈Finset.range N,(x ⬝ᵥ(fun i=>polynomialFilter B (fun j=>v j i) (t:ℤ)))^2) ∧
      (∑t∈Finset.range N,(x ⬝ᵥ(fun i=>polynomialFilter B (fun j=>v j i) (t:ℤ)))^2)≤
        C*(∑t∈Finset.range N,(x ⬝ᵥv (t:ℤ))^2) := by
  obtain ⟨C,hC,hh⟩:=source_polynomial_filter_gram B hmin
  refine ⟨C,hC,?_⟩
  intro d v hv N x
  have hp:=hh (fun j=>x ⬝ᵥv j) (fun j hj=>by change x ⬝ᵥv j=0;rw [hv j hj,dotProduct_zero]) N
  have he:=finite_linear_filter B x (fun i j=>v j i)
  simpa only [congrFun he] using hp

end GramCov.RecordMeasure
