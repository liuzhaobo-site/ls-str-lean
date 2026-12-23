import Paper.NoiseUpdate
import Paper.LogWeightedLoss

set_option autoImplicit false
open Real Matrix Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.LocalEnergy

theorem logarithmic_negative_power_bound (L H D t α : ℝ)
    (hL : 0<L) (hH : L≤H) (hD : 0≤D) (ht : 0≤t) (hα : 0<α) :
    (D+Real.log (1+t/H))*(L+t)^(-α)≤(D+1)*(1+1/α)*L^(-α) := by
  have hHp : 0<H:=hL.trans_le hH
  have hx : 0<L+t:=add_pos_of_pos_of_nonneg hL ht
  have hy : 0<(L+t)/L:=div_pos hx hL
  have hratio : 1+t/H≤(L+t)/L:=by
    have hh:=div_le_div_of_nonneg_left ht hL hH
    have he : (L+t)/L=1+t/L:=by field_simp
    rw [he]
    linarith
  have hlog : Real.log (1+t/H)≤((L+t)/L)^α/α:=
    (Real.log_le_log (by positivity) hratio).trans (Real.log_le_rpow_div hy.le hα)
  have hp : (L+t)^(-α)≤L^(-α):=Real.rpow_le_rpow_of_nonpos hL (le_add_of_nonneg_right ht) (by linarith)
  have hd:=mul_le_mul_of_nonneg_left hp hD
  have hh:=mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hx.le (-α))
  have he : (((L+t)/L)^α/α)*(L+t)^(-α)=L^(-α)/α:=by
    rw [Real.div_rpow hx.le hL.le,Real.rpow_neg hx.le,Real.rpow_neg hL.le]
    field_simp [(Real.rpow_pos_of_pos hx α).ne',(Real.rpow_pos_of_pos hL α).ne',hα.ne']
  rw [he] at hh
  have hcoeff : D+1/α≤(D+1)*(1+1/α):=by nlinarith [mul_nonneg hD (div_nonneg zero_le_one hα.le)]
  have hc:=mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hL.le (-α))
  calc
    _=D*(L+t)^(-α)+Real.log (1+t/H)*(L+t)^(-α):=by ring
    _≤D*L^(-α)+L^(-α)/α:=add_le_add hd hh
    _=(D+1/α)*L^(-α):=by ring
    _≤_:=hc

theorem parameter_noise_uniform (L H D t γ C A β v : ℝ)
    (hL : 0<L) (hH : L≤H) (hD : 0≤D) (ht : 0≤t) (hγ : γ<1)
    (hC : 0≤C) (hA : 0≤A)
    (hβ : β^2≤C*(D+Real.log (1+t/H))/(L+t)) (hv : v^2≤A*(L+t)^γ) :
    β^2*v^2≤C*A*(D+1)*(1+1/(1-γ))*L^(γ-1) := by
  have hx : 0<L+t:=add_pos_of_pos_of_nonneg hL ht
  have hHp : 0<H:=hL.trans_le hH
  have hell : 0≤Real.log (1+t/H):=Real.log_nonneg (le_add_of_nonneg_right (div_nonneg ht hHp.le))
  have hh:=mul_le_mul hβ hv (sq_nonneg _) (div_nonneg (mul_nonneg hC (add_nonneg hD hell)) hx.le)
  have he : (C*(D+Real.log (1+t/H))/(L+t))*(A*(L+t)^γ)=
      C*A*((D+Real.log (1+t/H))*(L+t)^(γ-1)):=by
    rw [Real.rpow_sub hx,Real.rpow_one]
    ring
  rw [he] at hh
  have hc:=logarithmic_negative_power_bound L H D t (1-γ) hL hH hD ht (by linarith)
  rw [show -(1-γ)=γ-1 by ring] at hc
  exact hh.trans ((mul_le_mul_of_nonneg_left hc (mul_nonneg hC hA)).trans_eq (by ring))

theorem gain_loss_prefix_budget (g ε b ψ : ℕ→ℝ) (N : ℕ) (C δ B G S : ℝ)
    (hC : 0≤C) (hB : 0≤B) (hg : ∀j,0≤g j) (hψ : ∀j,0≤ψ j)
    (hbudget : (∑j∈Finset.range N,g j)≤G) (henergy : (∑j∈Finset.range N,ψ j)≤S)
    (hbound : ∀j<N,(ε j)^2≤C*(δ^2+b j+δ^2*ψ j)) (hb : ∀j<N,b j≤B) :
    (∑j∈Finset.range N,g j*(ε j)^2)≤C*(δ^2+B)*G+C*δ^2*G*S := by
  have hG : 0≤G:=(Finset.sum_nonneg (fun j hj=>hg j)).trans hbudget
  have hpoint (j : ℕ) (hj : j∈Finset.range N) :
      g j*(ε j)^2≤(C*(δ^2+B))*g j+(C*δ^2*G)*ψ j:=by
    have hjN : j<N:=Finset.mem_range.mp hj
    have hgj : g j≤G:=(Finset.single_le_sum (fun i hi=>hg i) hj).trans hbudget
    have he:=mul_le_mul_of_nonneg_left (hbound j hjN) (hg j)
    have hbb:=mul_le_mul_of_nonneg_left (hb j hjN) (mul_nonneg hC (hg j))
    have heη:=mul_le_mul_of_nonneg_right hgj (mul_nonneg (mul_nonneg hC (sq_nonneg δ)) (hψ j))
    nlinarith only [he,hbb,heη]
  have hh:=Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hbudget (mul_nonneg hC (add_nonneg (sq_nonneg _) hB)))
    (mul_le_mul_of_nonneg_left henergy (mul_nonneg (mul_nonneg hC (sq_nonneg _)) hG)))

end GramCov.LocalEnergy
