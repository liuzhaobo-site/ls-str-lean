import Paper.InformationWindows

set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace GramCov.RecordMeasure
open Real Matrix
open scoped BigOperators

/-- Integer division changes the logarithmic comparison window only by a fixed additive constant. -/
theorem integer_window_log_lower (N d : ℕ) (hd : 1≤d) (H : ℝ) (hH : 1≤H) :
    Real.log (1+(N:ℝ)/H)≤Real.log ((d:ℝ)+1)+Real.log (1+((N/d:ℕ):ℝ)/H) := by
  have hHp : 0<H:=lt_of_lt_of_le zero_lt_one hH
  have hdp : 0<(d:ℝ):=by exact_mod_cast hd
  have hrem : N≤d*(N/d)+d:=by have hh:=Nat.mod_lt N (by omega : 0<d);have he:=Nat.mod_add_div N d;omega
  have hrem' : (N:ℝ)≤(d:ℝ)*((N/d:ℕ):ℝ)+(d:ℝ):=by exact_mod_cast hrem
  have harg : 1+(N:ℝ)/H≤((d:ℝ)+1)*(1+((N/d:ℕ):ℝ)/H):=by
    apply (mul_le_mul_right hHp).mp
    field_simp
    nlinarith only [hrem',hH,mul_le_mul_of_nonneg_left hH hdp.le,(Nat.cast_nonneg (N/d) : (0:ℝ)≤((N/d:ℕ):ℝ))]
  have hpos : 0<1+(N:ℝ)/H:=by positivity
  have hh:=Real.log_le_log hpos harg
  rw [Real.log_mul (by positivity : (d:ℝ)+1≠0) (by positivity : 1+((N/d:ℕ):ℝ)/H≠0)] at hh
  exact hh

/-- Two positive energy coefficients determine a source-only window and positive information coefficients. -/
theorem integer_two_window_information (α β B U l : ℝ) (hα : 0<α) (hβ : 0<β)
    (hB : 0≤B) (hU : 0≤U) (hl : 0<l) :
    ∃d : ℕ,1≤d ∧ ∃cs cw CE : ℝ,0<cs ∧ 0<cw ∧ 0≤CE ∧
      ∀(q a : ℕ→ℝ)(H E X Y : ℝ)(N : ℕ),1≤H→0≤E→0≤X→0≤Y→
      (∀t<N,0≤q t)→(∀t<N,α*X-B*a t*Y≤q t)→(∀t<N,β*a t*Y-B*X≤q t)→
      (∀M : ℕ,M≤N→(∑t∈Finset.range M,a t)≤U*Real.log (1+(M:ℝ)/H)+E)→
      (∀M : ℕ,M≤N→l*Real.log (1+(M:ℝ)/H)-E≤∑t∈Finset.range M,a t)→
      cs*(N:ℝ)*X+cw*Real.log (1+(N:ℝ)/H)*Y-CE*(E+1)*Y≤∑t∈Finset.range N,q t := by
  obtain ⟨θ,ρ,hθ,hθ1,hρ,hlinear,hlog⟩:=information_weights_exist α β B U l hα hβ hB hU hl
  obtain ⟨d,hd⟩:=exists_nat_gt (max 1 (1/ρ))
  have hd1 : 1≤d:=by have hh:=(le_max_left (1:ℝ) (1/ρ)).trans_lt hd;exact_mod_cast hh.le
  have hdp : 0<(d:ℝ):=by exact_mod_cast hd1
  have hdρ : 1/(d:ℝ)≤ρ:=by
    have hh:=(le_max_right (1:ℝ) (1/ρ)).trans_lt hd
    apply (div_le_iff₀ hdp).mpr
    have hmul:1≤(d:ℝ)*ρ:=by exact ((div_le_iff₀ hρ).mp hh.le)
    nlinarith only [hmul]
  let cs:=θ*α/2
  let cw:=β*l/2
  let CE:=(1-θ)*β*(l*Real.log ((d:ℝ)+1)+1)+θ*B
  have hθn : 0≤1-θ:=sub_nonneg.mpr hθ1
  have hlogd : 0≤Real.log ((d:ℝ)+1):=Real.log_nonneg (by linarith)
  have hCE : 0≤CE:=by dsimp only [CE];positivity
  refine ⟨d,hd1,cs,cw,CE,by dsimp only [cs];positivity,by dsimp only [cw];positivity,hCE,?_⟩
  intro q a H E X Y N hH hE hX hY hq hfirst hsecond hupper hlower
  let M:=N/d
  have hMN : M≤N:=Nat.div_le_self N d
  have hMρ : (M:ℝ)≤ρ*(N:ℝ):=by
    have hfloor : (M:ℝ)≤(N:ℝ)/(d:ℝ):=by
      apply (le_div_iff₀ hdp).mpr
      exact_mod_cast Nat.div_mul_le_self N d
    exact hfloor.trans (by have hh:=mul_le_mul_of_nonneg_right hdρ (Nat.cast_nonneg N);simpa only [one_div,div_eq_mul_inv,inv_one,mul_one,mul_comm] using hh)
  have hw : (θ*α*(N:ℝ)-(1-θ)*B*(M:ℝ))*X+
      ((1-θ)*β*(∑t∈Finset.range M,a t)-θ*B*(∑t∈Finset.range N,a t))*Y≤∑t∈Finset.range N,q t:=by
    have h1:=Finset.sum_le_sum (s:=Finset.range N) (fun t ht=>hfirst t (Finset.mem_range.mp ht))
    have h2:=Finset.sum_le_sum (s:=Finset.range M) (fun t ht=>hsecond t ((Finset.mem_range.mp ht).trans_le hMN))
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h1 h2
    simp only [←Finset.sum_mul,←Finset.mul_sum] at h1 h2
    have hp : (∑t∈Finset.range M,q t)≤∑t∈Finset.range N,q t:=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) (fun t ht hn=>hq t (Finset.mem_range.mp ht))
    have hh1:=mul_le_mul_of_nonneg_left h1 hθ.le
    have hh2:=mul_le_mul_of_nonneg_left h2 hθn
    have hh3:=mul_le_mul_of_nonneg_left hp hθn
    nlinarith only [hh1,hh2,hh3]
  have hu:=hupper N le_rfl
  have hl':=hlower M hMN
  have hlogs:=integer_window_log_lower N d hd1 H hH
  have hlin : cs*(N:ℝ)≤θ*α*(N:ℝ)-(1-θ)*B*(M:ℝ):=by
    have hh:=mul_le_mul_of_nonneg_right hlinear (Nat.cast_nonneg N)
    have hm:=mul_le_mul_of_nonneg_left hMρ (mul_nonneg hθn hB)
    dsimp only [cs]
    nlinarith only [hh,hm]
  have hweak : cw*Real.log (1+(N:ℝ)/H)-CE*(E+1)≤
      (1-θ)*β*(∑t∈Finset.range M,a t)-θ*B*(∑t∈Finset.range N,a t):=by
    have hu':=mul_le_mul_of_nonneg_left hu (mul_nonneg hθ.le hB)
    have hl'':=mul_le_mul_of_nonneg_left hl' (mul_nonneg hθn hβ.le)
    have hlogs':=mul_le_mul_of_nonneg_left hlogs (mul_nonneg (mul_nonneg hθn hβ.le) hl.le)
    dsimp only [cw,CE]
    have hnon:=mul_nonneg hE (mul_nonneg (mul_nonneg (mul_nonneg hθn hβ.le) hl.le) hlogd)
    have heq:=congrArg (fun z : ℝ=>z*Real.log (1+(N:ℝ)/H)) hlog
    change (1-θ)*β*l*Real.log (1+(N:ℝ)/H)≤(1-θ)*β*l*(Real.log ((d:ℝ)+1)+Real.log (1+(M:ℝ)/H)) at hlogs'
    have hcst : 0≤(1-θ)*β+θ*B:=add_nonneg (mul_nonneg hθn hβ.le) (mul_nonneg hθ.le hB)
    have hcst2 : 0≤(1-θ)*β*l*Real.log ((d:ℝ)+1):=mul_nonneg (mul_nonneg (mul_nonneg hθn hβ.le) hl.le) hlogd
    nlinarith only [hu',hl'',hlogs',heq,hnon,hcst,hcst2]
  have hx:=mul_le_mul_of_nonneg_right hlin hX
  have hy:=mul_le_mul_of_nonneg_right hweak hY
  nlinarith only [hw,hx,hy]

end GramCov.RecordMeasure
