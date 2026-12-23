import Paper.FrozenHistorySeries

set_option autoImplicit false
open Real Matrix Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.FrozenTracking

noncomputable def splitHistory (p q : ℕ) : Vec (p+(q+1)) →ₗ[ℝ] FiniteHistory p q where
  toFun x:=((fun i=>x (Fin.castAdd (q+1) i)),(fun j=>x (Fin.natAdd p j)))
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

theorem split_history_vector (p q : ℕ) (h : FiniteHistory p q) :
    splitHistory p q (historyVector p q h)=h := by
  apply Prod.ext <;> ext i <;> simp only [splitHistory,LinearMap.coe_mk,AddHom.coe_mk,
    historyVector,Fin.append_left,Fin.append_right]

theorem history_vector_sub (p q : ℕ) (h f : FiniteHistory p q) :
    historyVector p q (h-f)=historyVector p q h-historyVector p q f := by
  ext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;> simp [historyVector]

theorem finite_history_seminorm_bound (p q : ℕ) (S : Seminorm ℝ (FiniteHistory p q)) :
    ∃ C : ℝ,0≤C ∧ ∀h : FiniteHistory p q,S h≤C*‖WithLp.toLp 2 (historyVector p q h)‖ := by
  let N:=S.comp (splitHistory p q)
  let B:=∑ i : Fin (p+(q+1)),N (Pi.single i 1)
  let C:=B*(p+(q+1):ℝ)
  have hB : 0≤B:=Finset.sum_nonneg (fun i _=>apply_nonneg N _)
  refine ⟨C,mul_nonneg hB (by positivity),?_⟩
  intro h
  have hs:=seminorm_coordinate_bound N (historyVector p q h)
  have he : N (historyVector p q h)=S h := by
    dsimp only [N]
    rw [Seminorm.comp_apply,split_history_vector]
  rw [he] at hs
  have hb : coordinateAbs (historyVector p q h)≤(p+(q+1):ℝ)*‖WithLp.toLp 2 (historyVector p q h)‖ := by
    calc
      _ ≤ ∑ i : Fin (p+(q+1)),‖WithLp.toLp 2 (historyVector p q h)‖ :=
        Finset.sum_le_sum (fun i hi=>by
          simpa only [Real.norm_eq_abs,PiLp.toLp_apply] using PiLp.norm_apply_le (WithLp.toLp 2 (historyVector p q h)) i)
      _ = _ := by simp
  exact hs.trans ((mul_le_mul_of_nonneg_left hb hB).trans_eq (by dsimp only [C];ring))

theorem history_change_seminorm_square (p q : ℕ) (S : Seminorm ℝ (FiniteHistory p q))
    (C D a b : ℝ) (hC : 0≤C) (hD : 0≤D)
    (hS : ∀h : FiniteHistory p q,S h≤C*‖WithLp.toLp 2 (historyVector p q h)‖)
    (h f : FiniteHistory p q)
    (hvar : ‖WithLp.toLp 2 (historyVector p q h)-WithLp.toLp 2 (historyVector p q f)‖≤D*(a+b)) :
    (S (h-f))^2≤2*(C*D)^2*(a^2+b^2) := by
  have hs:=hS (h-f)
  have he : WithLp.toLp 2 (historyVector p q (h-f))=
      WithLp.toLp 2 (historyVector p q h)-WithLp.toLp 2 (historyVector p q f) := by
    rw [history_vector_sub]
    rfl
  rw [he] at hs
  have hb : S (h-f)≤C*D*(a+b) := by
    exact hs.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hvar hC)
  have hn : 0≤C*D*(a+b):=(apply_nonneg S _).trans hb
  have hp:=pow_le_pow_left₀ (apply_nonneg S _) hb 2
  have ht : (C*D)^2*(a+b)^2≤2*(C*D)^2*(a^2+b^2) := by
    nlinarith [mul_nonneg (sq_nonneg (C*D)) (sq_nonneg (a-b))]
  exact hp.trans (by simpa only [mul_pow] using ht)

end GramCov.FrozenTracking
