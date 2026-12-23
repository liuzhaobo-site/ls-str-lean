import Paper.LocalGain
import Paper.InitialEnergy
import Paper.IdealScoreMoment

set_option autoImplicit false
open Real Matrix Paper002
open scoped BigOperators
namespace GramCov.LocalEnergy

theorem selfadjoint_inverse_bound {d : ℕ} (M J : Mat d) (hM : M.PosDef)
    (hJ : Jᵀ=J) (k : ℝ) (hk : 0≤k)
    (henergy : ∀ u : Vec d,coordinateSquare (J *ᵥ u)≤k*(u ⬝ᵥ (M *ᵥ u))) (x : Vec d) :
    (J *ᵥ x) ⬝ᵥ (M⁻¹ *ᵥ (J *ᵥ x))≤k*coordinateSquare x := by
  let u := M⁻¹ *ᵥ (J *ᵥ x)
  let q := (J *ᵥ x) ⬝ᵥ u
  have hq : 0≤q := by simpa only [q,u,star_trivial] using hM.inv.posSemidef.2 (J *ᵥ x)
  have hJu := henergy u
  have hMu : M *ᵥ u=J *ᵥ x := Paper002.inverse_action M _ hM
  rw [hMu,dotProduct_comm] at hJu
  change coordinateSquare (J *ᵥ u)≤k*q at hJu
  have hpair : q=x ⬝ᵥ (J *ᵥ u) := by
    dsimp only [q]
    rw [dotProduct_comm,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,hJ,dotProduct_comm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (J *ᵥ u)
  change (x ⬝ᵥ (J *ᵥ u))^2≤coordinateSquare x*coordinateSquare (J *ᵥ u) at hcs
  rw [←hpair] at hcs
  have hx : 0≤coordinateSquare x := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_left hJu hx
  change q≤k*coordinateSquare x
  by_cases hz : q=0
  · rw [hz];exact mul_nonneg hk hx
  · have hp : 0<q := lt_of_le_of_ne hq (Ne.symm hz)
    exact (mul_le_mul_iff_right₀ hp).mp (show q*q≤q*(k*coordinateSquare x) by nlinarith only [hcs,hm])

theorem matrix_scaled_actual_gain {d : ℕ} (M J : Mat d) (hM : M.PosDef)
    (k : ℝ) (hk : 0≤k)
    (henergy : ∀ u : Vec d,coordinateSquare (J *ᵥ u)≤k*(u ⬝ᵥ (M *ᵥ u))) (φ : Vec d) :
    coordinateSquare (J *ᵥ ((1+Paper002.leverage M φ)⁻¹ • (M⁻¹ *ᵥ φ)))≤
      k*Paper002.leverage M φ/(1+Paper002.leverage M φ)^2 := by
  have hh := henergy (M⁻¹ *ᵥ φ)
  rw [Paper002.inverse_action M φ hM,dotProduct_comm] at hh
  have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg (1+Paper002.leverage M φ)⁻¹)
  convert hm using 1
  · simp only [Matrix.mulVec_smul,coordinateSquare,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
  · change k*(φ ⬝ᵥ (M⁻¹ *ᵥ φ))/(1+Paper002.leverage M φ)^2=_
    rw [div_eq_mul_inv,inv_pow];ring

noncomputable def projectionScale {d : ℕ} (P : Mat d) (β : ℝ) : Mat d := P+β • (1-P)

theorem projection_pair_energy {d : ℕ} (P : Mat d) (hPs : Pᵀ=P) (hPi : P*P=P) (x : Vec d) :
    0≤x ⬝ᵥ (P *ᵥ x) ∧ 0≤x ⬝ᵥ ((1-P) *ᵥ x) ∧
      coordinateSquare x=x ⬝ᵥ (P *ᵥ x)+x ⬝ᵥ ((1-P) *ᵥ x) := by
  have hs : (1-P)ᵀ=1-P := by rw [Matrix.transpose_sub,Matrix.transpose_one,hPs]
  have hi : (1-P)*(1-P)=1-P := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hPi]
    abel
  refine ⟨?_,?_,?_⟩
  · simpa only [star_trivial] using (GramCov.orthogonal_projection_positive P hPs hPi).2 x
  · simpa only [star_trivial] using (GramCov.orthogonal_projection_positive (1-P) hs hi).2 x
  · rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub]
    have he : x ⬝ᵥ x=coordinateSquare x := by simp only [coordinateSquare,dotProduct,pow_two]
    rw [he]
    ring

theorem projection_scale_energy {d : ℕ} (P : Mat d) (hPs : Pᵀ=P) (hPi : P*P=P)
    (β : ℝ) (x : Vec d) :
    (projectionScale P β)ᵀ=projectionScale P β ∧
      coordinateSquare (projectionScale P β *ᵥ x)=x ⬝ᵥ (P *ᵥ x)+β^2*(x ⬝ᵥ ((1-P) *ᵥ x)) := by
  have hs : (1-P)ᵀ=1-P := by rw [Matrix.transpose_sub,Matrix.transpose_one,hPs]
  have hJ : (projectionScale P β)ᵀ=projectionScale P β := by
    simp only [projectionScale,Matrix.transpose_add,Matrix.transpose_smul,hPs,hs]
  have hleft : P*(1-P)=0 := by rw [Matrix.mul_sub,Matrix.mul_one,hPi,sub_self]
  have hright : (1-P)*P=0 := by rw [Matrix.sub_mul,Matrix.one_mul,hPi,sub_self]
  have hweak : (1-P)*(1-P)=1-P := by
    rw [Matrix.sub_mul,Matrix.one_mul,hleft,sub_zero]
  have hJJ : (projectionScale P β)ᵀ*projectionScale P β=P+β^2 • (1-P) := by
    rw [hJ]
    simp only [projectionScale,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
      hPi,hleft,hright,hweak,smul_zero,add_zero,zero_add,smul_smul,pow_two]
  refine ⟨hJ,?_⟩
  have he := GramCov.congruence_pairing (projectionScale P β) (1 : Mat d) x x
  simp only [Matrix.mul_one,Matrix.one_mulVec] at he
  change (∑ i,((projectionScale P β *ᵥ x) i)^2)=_
  rw [show (∑ i,((projectionScale P β *ᵥ x) i)^2)=
      (projectionScale P β *ᵥ x) ⬝ᵥ (projectionScale P β *ᵥ x) by simp only [dotProduct,pow_two]]
  rw [←he,hJJ,Matrix.add_mulVec,dotProduct_add,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]


theorem actual_comparison_envelope_coercivity {d : ℕ} (P A : Mat d)
    (hPs : Pᵀ=P) (hPi : P*P=P) (r : ℕ → Vec d) (N : ℕ) (L ell : ℝ)
    (hprior : ∀ x : Vec d,L*coordinateSquare x≤x ⬝ᵥ (A *ᵥ x)) :
    ∀ x : Vec d,(L+(N:ℝ))*(x ⬝ᵥ (P *ᵥ x))+(L+ell)*(x ⬝ᵥ ((1-P) *ᵥ x))≤
      x ⬝ᵥ ((GramCov.initialReferenceEnvelope A P r N+ell • (1-P)) *ᵥ x) := by
  intro x
  have hparts := projection_pair_energy P hPs hPi x
  have hp := hprior x
  rw [hparts.2.2] at hp
  have href := (GramCov.reference_sum_positive r N).2 x
  simp only [star_trivial] at href
  simp only [GramCov.initialReferenceEnvelope,Matrix.add_mulVec,dotProduct_add,
    Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  nlinarith only [hp,href]

theorem actual_stopped_projection_gain {d : ℕ} (P A M : Mat d)
    (hPs : Pᵀ=P) (hPi : P*P=P) (hM : M.PosDef)
    (r : ℕ → Vec d) (N : ℕ) (e φ : Vec d) (c C L ell D β : ℝ)
    (hc : 0<c) (hC : 0≤C) (hL : 0<L) (hell : 0≤ell) (hD : D≤L)
    (hprior : ∀ x : Vec d,L*coordinateSquare x≤x ⬝ᵥ (A *ᵥ x))
    (hstop : ∀ x : Vec d,c*(x ⬝ᵥ ((GramCov.initialReferenceEnvelope A P r N+ell • (1-P)) *ᵥ x))≤x ⬝ᵥ (M *ᵥ x))
    (henergy : e ⬝ᵥ (M *ᵥ e)≤C*(D+ell)) (hβ : β^2=e ⬝ᵥ (P *ᵥ e)) :
    β^2≤C*(D+ell)/(c*(L+(N:ℝ))) ∧
    (∀ x : Vec d,(projectionScale P β *ᵥ x) ⬝ᵥ (M⁻¹ *ᵥ (projectionScale P β *ᵥ x))≤
      ((c+C)/(c^2*(L+(N:ℝ))))*coordinateSquare x) ∧
    coordinateSquare (projectionScale P β *ᵥ ((1+Paper002.leverage M φ)⁻¹ • (M⁻¹ *ᵥ φ)))≤
      ((c+C)/(c^2*(L+(N:ℝ))))*Paper002.leverage M φ/(1+Paper002.leverage M φ)^2 := by
  have hNt : 0≤(N:ℝ) := Nat.cast_nonneg N
  have hlower (x : Vec d) : c*((L+(N:ℝ))*(x ⬝ᵥ (P *ᵥ x))+
      (L+ell)*(x ⬝ᵥ ((1-P) *ᵥ x)))≤x ⬝ᵥ (M *ᵥ x) :=
    (mul_le_mul_of_nonneg_left (actual_comparison_envelope_coercivity P A hPs hPi r N L ell hprior x) hc.le).trans (hstop x)
  have hb0 : β^2≤C*(D+ell)/(c*(L+(N:ℝ))) := by
    have hh := hlower e
    rw [←hβ] at hh
    have hw := (projection_pair_energy P hPs hPi e).2.1
    apply (le_div_iff₀ (mul_pos hc (add_pos_of_pos_of_nonneg hL hNt))).mpr
    nlinarith [mul_nonneg (mul_nonneg hc.le (add_nonneg hL.le hell)) hw]
  have hb : β^2≤C*(L+ell)/(c*(L+(N:ℝ))) := hb0.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right hD ell) hC)
      (mul_nonneg hc.le (add_nonneg hL.le hNt)))
  obtain ⟨hk,hs⟩ := local_anisotropic_scales (fun i : Fin 2 => i==0) c C L (N:ℝ) ell β hc hC hL hNt hell hb
  have hp : (1:ℝ)≤((c+C)/(c^2*(L+(N:ℝ))))*(c*(L+(N:ℝ))) := by
    simpa [localScale,clockDiagonal] using hs 0
  have hw : β^2≤((c+C)/(c^2*(L+(N:ℝ))))*(c*(L+ell)) := by
    simpa [localScale,clockDiagonal] using hs 1
  have hJu (x : Vec d) : coordinateSquare (projectionScale P β *ᵥ x)≤
      ((c+C)/(c^2*(L+(N:ℝ))))*(x ⬝ᵥ (M *ᵥ x)) := by
    rw [(projection_scale_energy P hPs hPi β x).2]
    have hnon := projection_pair_energy P hPs hPi x
    have hs := add_le_add (mul_le_mul_of_nonneg_right hp hnon.1)
      (mul_le_mul_of_nonneg_right hw hnon.2.1)
    have he : (x ⬝ᵥ (P *ᵥ x))+β^2*(x ⬝ᵥ ((1-P) *ᵥ x))≤
        ((c+C)/(c^2*(L+(N:ℝ))))*(c*((L+(N:ℝ))*(x ⬝ᵥ (P *ᵥ x))+
          (L+ell)*(x ⬝ᵥ ((1-P) *ᵥ x)))) := by nlinarith only [hs]
    exact he.trans (mul_le_mul_of_nonneg_left (hlower x) hk)
  exact ⟨hb0,selfadjoint_inverse_bound M _ hM (projection_scale_energy P hPs hPi β 0).1 _ hk hJu,
    matrix_scaled_actual_gain M _ hM _ hk hJu φ⟩


theorem actual_stopped_embedding_gain {m d : ℕ} (E : Matrix (Fin d) (Fin m) ℝ)
    (hE : Eᵀ*E=1) (A M : Mat d) (hM : M.PosDef)
    (r : ℕ → Vec d) (N : ℕ) (e φ : Vec d) (c C L H D : ℝ)
    (hc : 0<c) (hC : 0≤C) (hL : 0<L) (hH : L≤H) (hD : D≤L)
    (hprior : ∀ x : Vec d,L*coordinateSquare x≤x ⬝ᵥ (A *ᵥ x))
    (hstop : ∀ x : Vec d,c*(x ⬝ᵥ ((GramCov.initialReferenceEnvelope A (E*Eᵀ) r N+
      Real.log (1+(N:ℝ)/H) • (1-E*Eᵀ)) *ᵥ x))≤x ⬝ᵥ (M *ᵥ x))
    (henergy : e ⬝ᵥ (M *ᵥ e)≤C*(D+Real.log (1+(N:ℝ)/H))) :
    let β:=‖WithLp.toLp 2 (Eᵀ *ᵥ e)‖;
    let J:=projectionScale (E*Eᵀ) β;
    β^2≤C*(D+Real.log (1+(N:ℝ)/H))/(c*(L+(N:ℝ))) ∧
    (∀ x : Vec d,(J *ᵥ x) ⬝ᵥ (M⁻¹ *ᵥ (J *ᵥ x))≤
      ((c+C)/(c^2*(L+(N:ℝ))))*coordinateSquare x) ∧
    coordinateSquare (J *ᵥ ((1+Paper002.leverage M φ)⁻¹ • (M⁻¹ *ᵥ φ)))≤
      ((c+C)/(c^2*(L+(N:ℝ))))*Paper002.leverage M φ/(1+Paper002.leverage M φ)^2 := by
  dsimp only
  have hPs : (E*Eᵀ)ᵀ=E*Eᵀ := by rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  have hPi : (E*Eᵀ)*(E*Eᵀ)=E*Eᵀ := by
    calc
      _ = E*(Eᵀ*E)*Eᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hE,Matrix.mul_one]
  have hell : 0≤Real.log (1+(N:ℝ)/H) := Real.log_nonneg
    (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (hL.trans_le hH).le))
  exact actual_stopped_projection_gain (E*Eᵀ) A M hPs hPi hM r N e φ c C L _ D _ hc hC hL hell hD hprior hstop henergy
    (GramCov.AuxiliaryCovariance.embedding_gram_quadratic E e).symm

end GramCov.LocalEnergy
