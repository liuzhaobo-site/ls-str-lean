import Paper.LocalNoiseEnvelope

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators Topology
namespace GramCov.LocalEnergy

theorem prefix_summation_by_parts (a f : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N,a j*f j)=
      f N*(∑ j ∈ Finset.range N,a j)+
        ∑ j ∈ Finset.range N,(f j-f (j+1))*(∑ i ∈ Finset.range (j+1),a i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    simp only [Finset.sum_range_succ]
    ring

theorem negative_power_drop (x α : ℝ) (hx : 0<x) (hα : 0<α) :
    0≤x^(-α)-(x+1)^(-α) ∧
      x^(-α)-(x+1)^(-α)≤α*x^(-α-1) := by
  have hxy : x≤x+1 := by linarith
  have hnon : 0≤x^(-α)-(x+1)^(-α) := sub_nonneg.mpr
    (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith))
  refine ⟨hnon,?_⟩
  have hz : (0 : ℝ)∉Set.uIcc x (x+1) := by
    rw [Set.uIcc_of_le hxy]
    intro h
    linarith [h.1]
  have hi := intervalIntegral.intervalIntegrable_rpow (μ:=volume) (r := -α-1) (Or.inr hz)
  have hm := intervalIntegral.integral_mono_on (μ:=volume) hxy hi intervalIntegrable_const
    (fun t ht => Real.rpow_le_rpow_of_nonpos hx ht.1 (by linarith : -α-1≤0))
  rw [intervalIntegral.integral_const] at hm
  have he := integral_rpow (a:=x) (b:=x+1) (r := -α-1) (Or.inr ⟨by linarith,hz⟩)
  rw [he] at hm
  have hid : ((x+1)^(-α-1+1)-x^(-α-1+1))/(-α-1+1)=
      (x^(-α)-(x+1)^(-α))/α := by
    rw [show -α-1+1 = -α by ring,div_neg]
    ring
  rw [hid] at hm
  have hh := (div_le_iff₀ hα).mp hm
  simpa only [add_sub_cancel_left,smul_eq_mul,one_mul,mul_comm] using hh

theorem power_growth_weighted_prefix (L α r A : ℝ) (hL : 1≤L)
    (hα : 0<α) (hr : 0≤r) (hrα : r<α) (hA : 0≤A)
    (a : ℕ → ℝ) (N : ℕ)
    (hprefix : ∀ j≤N,(∑ i ∈ Finset.range j,a i)≤A*(L+(j:ℝ))^r) :
    (∑ j ∈ Finset.range N,a j*(L+(j:ℝ))^(-α))≤
      A*(1+(2:ℝ)^r*α*(1+1/(α-r)))*L^(r-α) := by
  have hLp : 0<L := by linarith
  have hx (j : ℕ) : 0<L+(j:ℝ) := by positivity
  have hlast : (L+(N:ℝ))^(-α)*(∑ i ∈ Finset.range N,a i)≤A*L^(r-α) := by
    calc
      _ ≤ (L+(N:ℝ))^(-α)*(A*(L+(N:ℝ))^r) :=
        mul_le_mul_of_nonneg_left (hprefix N le_rfl) (Real.rpow_nonneg (hx N).le _)
      _ = A*(L+(N:ℝ))^(r-α) := by
        calc
          _ = A*((L+(N:ℝ))^(-α)*(L+(N:ℝ))^r) := by ring
          _ = _ := by rw [←Real.rpow_add (hx N)];congr 1;ring
      _ ≤ A*L^(r-α) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hLp (le_add_of_nonneg_right (Nat.cast_nonneg N)) (by linarith)) hA
  have hterm (j : ℕ) (hj : j<N) :
      ((L+(j:ℝ))^(-α)-(L+((j+1:ℕ):ℝ))^(-α))*(∑ i ∈ Finset.range (j+1),a i)≤
        A*(2:ℝ)^r*α*(L+(j:ℝ))^(-(α-r+1)) := by
    have hd := negative_power_drop (L+(j:ℝ)) α (hx j) hα
    have hb := hprefix (j+1) (Nat.succ_le_of_lt hj)
    have hg : L+((j+1:ℕ):ℝ)≤2*(L+(j:ℝ)) := by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) j]
    have hpow := Real.rpow_le_rpow (hx (j+1)).le hg hr
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (hx j).le] at hpow
    have hp := hb.trans (mul_le_mul_of_nonneg_left hpow hA)
    have hdiff : 0≤(L+(j:ℝ))^(-α)-(L+((j+1:ℕ):ℝ))^(-α) := by simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using hd.1
    calc
      _ ≤ ((L+(j:ℝ))^(-α)-(L+((j+1:ℕ):ℝ))^(-α))*(A*((2:ℝ)^r*(L+(j:ℝ))^r)) :=
        mul_le_mul_of_nonneg_left hp hdiff
      _ ≤ (α*(L+(j:ℝ))^(-α-1))*(A*((2:ℝ)^r*(L+(j:ℝ))^r)) :=
        mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using hd.2) (by positivity)
      _ = _ := by
        calc
          _ = A*(2:ℝ)^r*α*((L+(j:ℝ))^(-α-1)*(L+(j:ℝ))^r) := by ring
          _ = _ := by rw [←Real.rpow_add (hx j)];congr 2;ring
  have hs := Finset.sum_le_sum (fun j hj => hterm j (Finset.mem_range.mp hj))
  have hb := shifted_power_prefix_budget L (α-r+1) hL (by linarith) N
  have hm := mul_le_mul_of_nonneg_left hb (show 0≤A*(2:ℝ)^r*α by positivity)
  rw [Finset.mul_sum] at hm
  have hh := hs.trans hm
  rw [prefix_summation_by_parts a (fun j => (L+(j:ℝ))^(-α)) N]
  have he : 1-(α-r+1)=r-α := by ring
  rw [he,show α-r+1-1=α-r by ring] at hh
  nlinarith only [hlast,hh]


theorem logarithmic_prefix_power_growth (L H r C D : ℝ) (hL : 0<L)
    (hH : L≤H) (hr : 0<r) (hC : 0≤C) (hD : 0≤D)
    (a : ℕ → ℝ) (N : ℕ)
    (hprefix : ∀ j≤N,(∑ i ∈ Finset.range j,a i)≤C*(D+Real.log (1+(j:ℝ)/H))) :
    ∀ j≤N,(∑ i ∈ Finset.range j,a i)≤
      (C*(D+1)*(1+1/r)*L^(-r))*(L+(j:ℝ))^r := by
  intro j hj
  have hHp : 0<H := hL.trans_le hH
  have hx : 1≤1+(j:ℝ)/L := le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hL.le)
  have hxp : 0<1+(j:ℝ)/L := zero_lt_one.trans_le hx
  have hpow : 1≤(1+(j:ℝ)/L)^r := Real.one_le_rpow hx hr.le
  have hlog : Real.log (1+(j:ℝ)/H)≤(1+(j:ℝ)/L)^r/r := by
    apply (Real.log_le_log (by positivity : 0<1+(j:ℝ)/H)
      (add_le_add_left (div_le_div_of_nonneg_left (Nat.cast_nonneg j) hL hH) 1)).trans
    exact Real.log_le_rpow_div hxp.le hr
  have hDpow : D≤D*(1+(j:ℝ)/L)^r := by nlinarith
  have hcoef : D+1/r≤(D+1)*(1+1/r) := by
    have hh : 0≤D*(1/r) := mul_nonneg hD (by positivity)
    nlinarith
  calc
    _ ≤ C*(D+Real.log (1+(j:ℝ)/H)) := hprefix j hj
    _ ≤ C*((D+1/r)*(1+(j:ℝ)/L)^r) := by
      apply mul_le_mul_of_nonneg_left _ hC
      calc
        _ ≤ D*(1+(j:ℝ)/L)^r+(1+(j:ℝ)/L)^r/r := add_le_add hDpow hlog
        _ = _ := by ring
    _ ≤ C*((D+1)*(1+1/r)*(1+(j:ℝ)/L)^r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hxp.le _)) hC
    _ = _ := by
      rw [show 1+(j:ℝ)/L=(L+(j:ℝ))/L by field_simp <;> ring,
        Real.div_rpow (by positivity : 0≤L+(j:ℝ)) hL.le,
        Real.rpow_neg hL.le]
      ring

theorem logarithmic_weighted_loss (L H α r C D : ℝ) (hL : 1≤L)
    (hH : L≤H) (hα : 0<α) (hr : 0<r) (hrα : r<α)
    (hC : 0≤C) (hD : 0≤D) (a : ℕ → ℝ) (N : ℕ)
    (hprefix : ∀ j≤N,(∑ i ∈ Finset.range j,a i)≤C*(D+Real.log (1+(j:ℝ)/H))) :
    (∑ j ∈ Finset.range N,a j*(L+(j:ℝ))^(-α))≤
      C*(D+1)*(1+1/r)*(1+(2:ℝ)^r*α*(1+1/(α-r)))*L^(-α) := by
  have hLp : 0<L := by linarith
  have hp := logarithmic_prefix_power_growth L H r C D hLp hH hr hC hD a N hprefix
  have hh := power_growth_weighted_prefix L α r (C*(D+1)*(1+1/r)*L^(-r)) hL hα hr.le hrα
    (by positivity) a N hp
  apply hh.trans_eq
  calc
    _ = C*(D+1)*(1+1/r)*(1+(2:ℝ)^r*α*(1+1/(α-r)))*(L^(-r)*L^(r-α)) := by ring
    _ = _ := by rw [←Real.rpow_add hLp];congr 1;ring


theorem weighted_gain_loss_step (x h K A ε v g γ : ℝ) (hx : 0<x)
    (hh : 0≤h) (hK : 0≤K) (hA : 0≤A) (hg : 0≤g)
    (hgain : g≤K*h/(x*(1+h)^2)) (hv : v^2≤A*x^γ) :
    g*ε^2*v^2≤K*A*(ε^2/(1+h))*x^(γ-1) := by
  have hd : 0<1+h := by linarith
  have hsimple : g≤K/(x*(1+h)) := by
    apply hgain.trans
    apply (div_le_div_iff₀ (mul_pos hx (sq_pos_of_pos hd)) (mul_pos hx hd)).mpr
    nlinarith [mul_nonneg (mul_nonneg hK hx.le) hd.le]
  have hmul := mul_le_mul hsimple hv (sq_nonneg v) (div_nonneg hK (mul_nonneg hx.le hd.le))
  have he := mul_le_mul_of_nonneg_right hmul (sq_nonneg ε)
  have hp : x^(γ-1)=x^γ/x := by rw [Real.rpow_sub hx,Real.rpow_one]
  apply (show g*ε^2*v^2=(g*v^2)*ε^2 by ring).trans_le
  apply he.trans_eq
  rw [hp]
  field_simp [hx.ne',hd.ne']
  <;> ring

theorem source_weighted_gain_loss (L H γ C D K A : ℝ) (hL : 1≤L) (hH : L≤H)
    (hγ : γ<1) (hC : 0≤C) (hD : 0≤D) (hK : 0≤K) (hA : 0≤A)
    (ε h v g : ℕ → ℝ) (N : ℕ) (hh : ∀ j<N,0≤h j) (hg : ∀ j<N,0≤g j)
    (hgain : ∀ j<N,g j≤K*h j/((L+(j:ℝ))*(1+h j)^2))
    (hv : ∀ j<N,(v j)^2≤A*(L+(j:ℝ))^γ)
    (hprefix : ∀ j≤N,(∑ i ∈ Finset.range j,(ε i)^2/(1+h i))≤C*(D+Real.log (1+(j:ℝ)/H))) :
    (∑ j ∈ Finset.range N,g j*(ε j)^2*(v j)^2)≤
      K*A*C*(D+1)*(1+1/((1-γ)/2))*
        (1+(2:ℝ)^((1-γ)/2)*(1-γ)*(1+1/((1-γ)-(1-γ)/2)))*L^(γ-1) := by
  have hα : 0<1-γ := by linarith
  have hbound := logarithmic_weighted_loss L H (1-γ) ((1-γ)/2) C D hL hH hα
    (by linarith) (by linarith) hC hD (fun j => (ε j)^2/(1+h j)) N hprefix
  have hs := Finset.sum_le_sum (fun (j : ℕ) hj => weighted_gain_loss_step (L+(j:ℝ)) (h j) K A (ε j) (v j) (g j) γ
    (by have ht := Nat.cast_nonneg (α:=ℝ) j;linarith) (hh j (Finset.mem_range.mp hj)) hK hA
    (hg j (Finset.mem_range.mp hj)) (hgain j (Finset.mem_range.mp hj)) (hv j (Finset.mem_range.mp hj)))
  have he : (∑ j ∈ Finset.range N,K*A*((ε j)^2/(1+h j))*(L+(j:ℝ))^(γ-1))=
      K*A*(∑ j ∈ Finset.range N,((ε j)^2/(1+h j))*(L+(j:ℝ))^(γ-1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [he] at hs
  have hm := mul_le_mul_of_nonneg_left hbound (mul_nonneg hK hA)
  rw [show -(1-γ)=γ-1 by ring] at hm
  apply hs.trans
  convert hm using 1 <;> ring

end GramCov.LocalEnergy
