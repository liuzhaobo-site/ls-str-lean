import Paper.AnisotropicGain

set_option autoImplicit false
open Real Matrix Paper002
open scoped BigOperators
namespace GramCov.LocalEnergy

def strongEnergy {d : ℕ} (strong : Fin d → Bool) (x : Vec d) : ℝ :=
  ∑ i,if strong i then (x i)^2 else 0

def weakEnergy {d : ℕ} (strong : Fin d → Bool) (x : Vec d) : ℝ :=
  ∑ i,if strong i then 0 else (x i)^2

def clockDiagonal {d : ℕ} (strong : Fin d → Bool) (c L t ell : ℝ) : Vec d :=
  fun i => c*(if strong i then L+t else L+ell)

def localScale {d : ℕ} (strong : Fin d → Bool) (β : ℝ) : Vec d :=
  fun i => if strong i then 1 else β

theorem split_diagonal_energy {d : ℕ} (strong : Fin d → Bool)
    (c L t ell : ℝ) (x : Vec d) :
    (∑ i,clockDiagonal strong c L t ell i*(x i)^2)=
      c*(L+t)*strongEnergy strong x+c*(L+ell)*weakEnergy strong x := by
  classical
  simp only [strongEnergy,weakEnergy,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases h : strong i <;> simp [clockDiagonal,h]

theorem actual_strong_parameter_bound {d : ℕ} (strong : Fin d → Bool)
    (M : Mat d) (e : Vec d) (c C L t ell D β : ℝ)
    (hc : 0<c) (hL : 0<L) (ht : 0≤t) (hell : 0≤ell)
    (hC : 0≤C) (hD : D≤L)
    (hlower : ∀ x : Vec d,(∑ i,clockDiagonal strong c L t ell i*(x i)^2)≤x ⬝ᵥ (M *ᵥ x))
    (henergy : e ⬝ᵥ (M *ᵥ e)≤C*(D+ell))
    (hβ : β^2=strongEnergy strong e) :
    β^2≤C*(L+ell)/(c*(L+t)) := by
  have hw : 0≤weakEnergy strong e := by
    apply Finset.sum_nonneg
    intro i hi
    split <;> positivity
  have hh := hlower e
  rw [split_diagonal_energy,←hβ] at hh
  have hpos : 0<c*(L+t) := mul_pos hc (by linarith)
  apply (le_div_iff₀ hpos).mpr
  nlinarith [mul_nonneg (le_of_lt hc) (add_nonneg (le_of_lt hL) hell),
    mul_le_mul_of_nonneg_left hD hC]

theorem local_anisotropic_scales {d : ℕ} (strong : Fin d → Bool)
    (c C L t ell β : ℝ) (hc : 0<c) (hC : 0≤C) (hL : 0<L)
    (ht : 0≤t) (hell : 0≤ell)
    (hβ : β^2≤C*(L+ell)/(c*(L+t))) :
    0≤(c+C)/(c^2*(L+t)) ∧
      ∀ i,(localScale strong β i)^2≤
        ((c+C)/(c^2*(L+t)))*clockDiagonal strong c L t ell i := by
  have hLt : 0<L+t := by linarith
  have hcne : c≠0 := ne_of_gt hc
  have hLtne : L+t≠0 := ne_of_gt hLt
  constructor
  · positivity
  intro i
  cases hs : strong i
  · simp only [localScale,clockDiagonal,hs,Bool.false_eq_true,↓reduceIte]
    have heq : (c+C)/(c^2*(L+t))*(c*(L+ell))=
        C*(L+ell)/(c*(L+t))+(L+ell)/(L+t) := by field_simp <;> ring
    rw [heq]
    exact hβ.trans (le_add_of_nonneg_right (div_nonneg (by linarith) (le_of_lt hLt)))
  · simp only [localScale,clockDiagonal,hs,↓reduceIte,one_pow]
    have heq : (c+C)/(c^2*(L+t))*(c*(L+t))=1+C/c := by field_simp <;> ring
    rw [heq]
    exact le_add_of_nonneg_right (div_nonneg hC (le_of_lt hc))

theorem actual_stopped_anisotropic_gain {d : ℕ} (strong : Fin d → Bool)
    (M : Mat d) (hM : M.PosDef) (e φ : Vec d) (c C L t ell D β : ℝ)
    (hc : 0<c) (hL : 0<L) (ht : 0≤t) (hell : 0≤ell)
    (hC : 0≤C) (hD : D≤L)
    (hlower : ∀ x : Vec d,(∑ i,clockDiagonal strong c L t ell i*(x i)^2)≤x ⬝ᵥ (M *ᵥ x))
    (henergy : e ⬝ᵥ (M *ᵥ e)≤C*(D+ell))
    (hβ : β^2=strongEnergy strong e) :
    (∀ x : Vec d,(fun i => localScale strong β i*x i) ⬝ᵥ
      (M⁻¹ *ᵥ (fun i => localScale strong β i*x i))≤
      ((c+C)/(c^2*(L+t)))*(∑ i,(x i)^2)) ∧
    (∑ i,(localScale strong β i*((1+Paper002.leverage M φ)⁻¹ • (M⁻¹ *ᵥ φ)) i)^2)≤
      ((c+C)/(c^2*(L+t)))*Paper002.leverage M φ/(1+Paper002.leverage M φ)^2 := by
  have hb := actual_strong_parameter_bound strong M e c C L t ell D β hc hL ht hell hC hD hlower henergy hβ
  obtain ⟨hk,hs⟩ := local_anisotropic_scales strong c C L t ell β hc hC hL ht hell hb
  constructor
  · exact diagonal_inverse_quadratic M hM _ _ _ hk hlower hs
  · exact anisotropic_actual_rls_gain M hM _ _ _ hk hlower hs φ

end GramCov.LocalEnergy
