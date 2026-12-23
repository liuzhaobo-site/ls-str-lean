import Paper.BurstWeakWindowEnergy
import Paper.BurstActualTerminalCross
set_option autoImplicit false
set_option maxHeartbeats 2300000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.SourceWeak GramCov.LocalEnergy Paper002.Moment.BurstWindow

theorem actual_noise_transient_point_power (m : ℕ) (A : GramCov.RLS.Mat m) (c : Vec m)
    (hc : ∀i,Summable (fun j=>|((A^j)*ᵥc) i|))
    (w : ℕ → ℝ) (γ K τ : ℝ) (hγ : 0≤γ) (hK : 0≤K) (hτ : 0≤τ) (hτ1 : τ≤1)
    (hw : ∀j,(w j)^2≤K*(1+(j:ℝ))^γ)
    (ξ : ℕ → Vec m) (Cξ : ℝ) (hCξ : 0≤Cξ) (hξ : ∀j,‖WithLp.toLp 2 (ξ j)‖≤Cξ*τ^j) :
    ∃C : ℝ,0<C ∧ ∀j : ℕ,
      ‖WithLp.toLp 2 (GramCov.linearNoiseRun A c (fun j (_ : Unit)=>w j) j ()+ξ j)‖^2≤C*(1+(j:ℝ))^γ := by
  obtain ⟨Cz,hCz,hnoise⟩:=actual_noise_global_power_bound m A c hc
  let C:=2*(Cz*K+Cξ^2+1)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro j
  have hn:=hnoise w γ K hγ hK hw j
  have hτj : τ^j≤1:=pow_le_one₀ hτ hτ1
  have hξnorm : ‖WithLp.toLp 2 (ξ j)‖≤Cξ:=(hξ j).trans (by nlinarith only [mul_le_mul_of_nonneg_left hτj hCξ])
  have hξsq:=pow_le_pow_left₀ (norm_nonneg _) hξnorm 2
  have hbase : 1≤(1+(j:ℝ))^γ:=Real.one_le_rpow (by have hj:=Nat.cast_nonneg (α:=ℝ) j;linarith) hγ
  have hξbase:=mul_le_mul_of_nonneg_left hbase (sq_nonneg Cξ)
  have hh : ‖WithLp.toLp 2 (GramCov.linearNoiseRun A c (fun j (_ : Unit)=>w j) j ()+ξ j)‖^2≤
      2*(‖WithLp.toLp 2 (GramCov.linearNoiseRun A c (fun j (_ : Unit)=>w j) j ())‖^2+‖WithLp.toLp 2 (ξ j)‖^2):=by
    rw [WithLp.toLp_add]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (add_sq_le)
  dsimp only [C]
  nlinarith only [hn,hξsq,hξbase,hbase,hh]

-- latex/main.tex:1001-1003. The actual next d rows add O(sqrt(n^γ JΛ)) to the same original Z.
theorem source_actual_burst_cross_increment (p q m k d : ℕ) (Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (truth : Vec (p+(q+1))) (s₀ : ClosedState p q) (r w : ℕ → ℝ)
    (A : GramCov.RLS.Mat m) (c : Vec m) (hc : ∀i,Summable (fun j=>|((A^j)*ᵥc) i|))
    (γ K τ : ℝ) (hγ : 0≤γ) (hK : 0≤K) (hτ : 0≤τ) (hτ1 : τ≤1)
    (hw : ∀j,(w j)^2≤K*(1+(j:ℝ))^γ)
    (ξ : ℕ → Vec m) (Cξ : ℝ) (hCξ : 0≤Cξ) (hξ : ∀j,‖WithLp.toLp 2 (ξ j)‖≤Cξ*τ^j)
    (Zprior : Matrix (Fin m) (Fin (k+1)) ℝ) (B : ℝ) (hB0 : 0≤B) :
    let qsig:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
      polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
    let g:=fun j=>GramCov.linearNoiseRun A c (fun j (_ : Unit)=>w j) j ()+ξ j
    let Z:=fun N=>Zprior+crossPrefix g (fun j=>fun i : Fin (k+1)=>qsig ((j:ℤ)-(i:ℤ))) N
    ∃C : ℝ,0<C ∧ ∀(n : ℕ) (J Λ : ℝ),1≤n → 0≤J → 0≤Λ →
      (∑t∈Finset.range d,‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth s₀ r w (n+t))‖^2)≤B*J*Λ →
      ‖GramCov.euclideanOperator (Z (n+d)-Z n)‖^2≤C*((n:ℕ):ℝ)^γ*J*Λ := by
  dsimp only
  obtain ⟨Cw,hCw,hweak⟩:=source_actual_weak_window_energy p q k Ac Bc hAc hA hB
  obtain ⟨Cg,hCg,hg⟩:=actual_noise_transient_point_power m A c hc w γ K τ hγ hK hτ hτ1 hw ξ Cξ hCξ hξ
  let D:=((d:ℕ):ℝ)+2
  have hD : 0<D:=by dsimp [D];positivity
  let Cg':=Cg*D^γ
  have hCg' : 0<Cg':=mul_pos hCg (Real.rpow_pos_of_pos hD _)
  let C:=1+((m*(k+1):ℕ):ℝ)*(d:ℝ)*Cg'*Cw*B
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro n J Λ hn hJ hΛ hφ
  let g:=fun j=>GramCov.linearNoiseRun A c (fun j (_ : Unit)=>w j) j ()+ξ j
  let ψ:=fun j : ℕ=>fun i : Fin (k+1)=>(polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
    polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) ((j:ℤ)-(i:ℤ))
  have hnreal : (1:ℝ)≤((n:ℕ):ℝ):=by exact_mod_cast hn
  have hlocal (t : ℕ) (ht : t<d) : ‖WithLp.toLp 2 (g (n+t))‖^2≤Cg'*((n:ℕ):ℝ)^γ:=by
    have htR : (t:ℝ)≤(d:ℝ):=by exact_mod_cast ht.le
    have hbase : 1+((n+t:ℕ):ℝ)≤D*((n:ℕ):ℝ):=by
      rw [Nat.cast_add]
      dsimp [D]
      nlinarith only [htR,hnreal,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sub_nonneg.mpr hnreal)]
    have hp:=Real.rpow_le_rpow (by positivity : 0≤1+((n+t:ℕ):ℝ)) hbase hγ
    rw [Real.mul_rpow hD.le (Nat.cast_nonneg n)] at hp
    have hm:=mul_le_mul_of_nonneg_left hp hCg.le
    exact (hg (n+t)).trans (by dsimp only [Cg'];nlinarith only [hm])
  have henergy : (∑t∈Finset.range d,‖WithLp.toLp 2 (g (n+t))‖^2)≤(d:ℝ)*Cg'*((n:ℕ):ℝ)^γ:=by
    calc
      _≤∑t∈Finset.range d,Cg'*((n:ℕ):ℝ)^γ:=Finset.sum_le_sum (fun t ht=>hlocal t (Finset.mem_range.mp ht))
      _=_:=by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul];ring
  have hwenergy:=(hweak truth s₀ r w n d).trans (mul_le_mul_of_nonneg_left hφ hCw)
  change (∑t∈Finset.range d,‖WithLp.toLp 2 (ψ (n+t))‖^2)≤Cw*(B*J*Λ) at hwenergy
  have he : Zprior+crossPrefix g ψ (n+d)-(Zprior+crossPrefix g ψ n)=crossPrefix (fun t=>g (n+t)) (fun t=>ψ (n+t)) d:=by
    rw [cross_prefix_restart]
    abel
  change ‖GramCov.euclideanOperator (Zprior+crossPrefix g ψ (n+d)-(Zprior+crossPrefix g ψ n))‖^2≤_
  rw [he]
  have hb:=(rectangular_operator_frobenius_square (crossPrefix (fun t=>g (n+t)) (fun t=>ψ (n+t)) d)).trans
    (mul_le_mul_of_nonneg_left (cross_prefix_frobenius_energy (fun t=>g (n+t)) (fun t=>ψ (n+t)) d) (Nat.cast_nonneg (α:=ℝ) (m*(k+1))))
  have hm:=mul_le_mul_of_nonneg_left (mul_le_mul henergy hwenergy
    (by positivity : 0≤∑t∈Finset.range d,‖WithLp.toLp 2 (ψ (n+t))‖^2) (by positivity : 0≤(d:ℝ)*Cg'*((n:ℕ):ℝ)^γ))
    (Nat.cast_nonneg (α:=ℝ) (m*(k+1)))
  have hbase : 0≤((n:ℕ):ℝ)^γ*J*Λ:=by positivity
  dsimp only [C]
  nlinarith only [hb,hm,hbase]

end GramCov.RecordMeasure
