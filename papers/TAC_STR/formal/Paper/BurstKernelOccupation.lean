import Paper.BurstLagJoint
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak GramCov.RecordMeasure FirStoppedScore GuoGlobal

-- latex/main.tex:1006-1011. The lag order is an exact finite permutation, preserving Euclidean norm.
theorem reversed_noise_gram_lower (q t : ℕ) (w : ℕ → ℝ) (L : ℝ)
    (hforward : ∀ z : Vec (q+1),L*‖WithLp.toLp 2 z‖^2≤
      ∑ n∈Finset.range t,(∑ j : Fin (q+1),z j*w (n+j.val))^2) :
    ∀ z : Vec (q+1),L*‖WithLp.toLp 2 z‖^2≤
      ∑ n∈Finset.range t,(∑ j : Fin (q+1),z j*w (n+q-j.val))^2 := by
  intro z
  have hh:=hforward (fun j=>z j.rev)
  have hn : ‖WithLp.toLp 2 (fun j : Fin (q+1)=>z j.rev)‖^2=‖WithLp.toLp 2 z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    change (∑ j : Fin (q+1),‖z j.rev‖^2)=∑ j : Fin (q+1),‖z j‖^2
    apply Finset.sum_equiv (Fin.revPerm : Equiv.Perm (Fin (q+1)))
    · simp
    intro j hj
    rfl
  have hs (n : ℕ) : (∑ j : Fin (q+1),z j.rev*w (n+j.val))=
      ∑ j : Fin (q+1),z j*w (n+q-j.val):=by
    apply Finset.sum_equiv (Fin.revPerm : Equiv.Perm (Fin (q+1)))
    · simp
    intro j hj
    change z j.rev*w (n+j.val)=z j.rev*w (n+q-j.rev.val)
    have hjq:=j.isLt
    rw [Fin.val_rev]
    congr 2
    omega
  simpa only [hn,hs] using hh

theorem actual_kernel_occupation_from_lag_bounds (p q m : ℕ) (e : Fin m ≃ Fin (p+(q+1)))
    (truth : Vec (p+(q+1))) (hB : impulseInputPolynomial p q truth≠0)
    (Γ : Matrix (Fin (p+(q+1))) (Fin m) ℝ) (hΓ : Function.Injective (fun x : Vec m=>Γ*ᵥx))
    (v R : ℝ) (hv : 0<v) (hR : 0≤R) :
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let G:=actualImpulseGram p q truth Γs (p+(q+1))
    let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
    let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ),
      (∀ t : ℕ,∀ i j : Fin (q+1),|((∑ n∈Finset.range t,w (N+(n+i.val))*w (N+(n+j.val)))-
        (if i=j then v*(t:ℝ) else 0))|≤(v/(2*((q+1:ℕ):ℝ)))*(t:ℝ)+R) →
      ∀ t : ℕ,∀ x : Vec m,P*ᵥx=0 →
        (c*(t:ℝ)-C)*‖WithLp.toLp 2 x‖^2≤
          ∑ n∈Finset.range t,((Γᵀ*ᵥclosedTrajectory p q truth s₀ r w (N+n)) ⬝ᵥx)^2 := by
  dsimp only
  obtain ⟨c,hc,hb⟩:=actual_kernel_window_projection_lower p q m e truth hB Γ hΓ
  let D:=((q+1:ℕ):ℝ)
  have hD : 0<D:=by dsimp only [D];positivity
  let C:=1+c*(v*(q:ℝ)/2+D*R)
  have hC : 0<C:=by dsimp only [C];positivity
  refine ⟨c*v/2,C,by positivity,hC,?_⟩
  intro s₀ r w N he t x hx
  by_cases hqt : q≤t
  · let L:=v/2*((t-q:ℕ):ℝ)-D*R
    have hδ : 0≤v/(2*D):=by positivity
    have hquad:=forward_noise_gram_quadratic_lower (q+1) (t-q) (fun j=>w (N+j)) v (v/(2*D)) R hδ hR (he (t-q))
    have hcoef : v-D*(v/(2*D))=v/2:=by field_simp [hD.ne'];ring
    have hforward (z : Vec (q+1)) : max 0 L*‖WithLp.toLp 2 z‖^2≤
        ∑ n∈Finset.range (t-q),(∑ j : Fin (q+1),z j*w (N+(n+j.val)))^2:=by
      by_cases hL : 0≤L
      · rw [max_eq_right hL]
        have hh:=hquad z
        change ((v-D*(v/(2*D)))*((t-q:ℕ):ℝ)-D*R)*‖WithLp.toLp 2 z‖^2≤_ at hh
        simpa only [hcoef,L] using hh
      · rw [max_eq_left (le_of_not_ge hL),zero_mul]
        exact Finset.sum_nonneg (fun n hn=>sq_nonneg _)
    have hreverse:=reversed_noise_gram_lower q (t-q) (fun j=>w (N+j)) (max 0 L) hforward
    have hh:=hb s₀ r w N (t-q) (max 0 L) (le_max_left _ _) hreverse x hx
    rw [Nat.sub_add_cancel hqt] at hh
    have htc : ((t-q:ℕ):ℝ)=(t:ℝ)-(q:ℝ):=Nat.cast_sub hqt
    have hcoeff : c*v/2*(t:ℝ)-C≤c*max 0 L:=by
      have hcl:=mul_le_mul_of_nonneg_left (le_max_right 0 L) hc.le
      dsimp only [C,L] at *
      rw [htc] at hcl
      rw [htc]
      nlinarith only [hcl]
    exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)).trans hh
  · have htq : (t:ℝ)≤(q:ℝ):=by exact_mod_cast (by omega : t≤q)
    have hmul:=mul_le_mul_of_nonneg_left htq (show 0≤c*v/2 by positivity)
    have hcoef : c*v/2*(t:ℝ)-C≤0:=by
      dsimp only [C]
      nlinarith only [hmul,mul_nonneg hc.le (mul_nonneg hD.le hR)]
    exact (mul_nonpos_of_nonpos_of_nonneg hcoef (sq_nonneg _)).trans
      (Finset.sum_nonneg (fun n hn=>sq_nonneg _))
end Paper002.Moment.BurstWindow
