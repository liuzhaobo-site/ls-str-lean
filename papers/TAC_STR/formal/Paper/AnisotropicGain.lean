import Paper.FIRGain
import LegacyPaper002.ClassicalLS

set_option autoImplicit false
open Real Matrix Paper002
open scoped BigOperators
namespace GramCov.LocalEnergy

theorem diagonal_energy_from_coercivity {d : ℕ} (M : Mat d) (a s : Vec d) (k : ℝ)
    (hk : 0≤k) (hlower : ∀ x : Vec d,(∑ i,a i*(x i)^2)≤x ⬝ᵥ (M *ᵥ x))
    (hscale : ∀ i,(s i)^2≤k*a i) (x : Vec d) :
    (∑ i,(s i*x i)^2)≤k*(x ⬝ᵥ (M *ᵥ x)) := by
  have hp : (∑ i,(s i*x i)^2)≤k*(∑ i,a i*(x i)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simpa only [mul_pow,mul_assoc] using
      mul_le_mul_of_nonneg_right (hscale i) (sq_nonneg (x i))
  exact hp.trans (mul_le_mul_of_nonneg_left (hlower x) hk)

theorem anisotropic_inverse_gain {d : ℕ} (M : Mat d) (hM : M.PosDef)
    (a s : Vec d) (k : ℝ) (hk : 0≤k)
    (hlower : ∀ x : Vec d,(∑ i,a i*(x i)^2)≤x ⬝ᵥ (M *ᵥ x))
    (hscale : ∀ i,(s i)^2≤k*a i) (φ : Vec d) :
    (∑ i,(s i*(M⁻¹ *ᵥ φ) i)^2)≤k*(φ ⬝ᵥ (M⁻¹ *ᵥ φ)) := by
  have h := diagonal_energy_from_coercivity M a s k hk hlower hscale (M⁻¹ *ᵥ φ)
  rw [Paper002.inverse_action M φ hM,dotProduct_comm] at h
  exact h

theorem anisotropic_actual_rls_gain {d : ℕ} (M : Mat d) (hM : M.PosDef)
    (a s : Vec d) (k : ℝ) (hk : 0≤k)
    (hlower : ∀ x : Vec d,(∑ i,a i*(x i)^2)≤x ⬝ᵥ (M *ᵥ x))
    (hscale : ∀ i,(s i)^2≤k*a i) (φ : Vec d) :
    (∑ i,(s i*((1+Paper002.leverage M φ)⁻¹ • (M⁻¹ *ᵥ φ)) i)^2)≤
      k*Paper002.leverage M φ/(1+Paper002.leverage M φ)^2 := by
  have h := anisotropic_inverse_gain M hM a s k hk hlower hscale φ
  have hm := mul_le_mul_of_nonneg_left h (sq_nonneg (1+Paper002.leverage M φ)⁻¹)
  convert hm using 1
  · simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  · change k*(φ ⬝ᵥ (M⁻¹ *ᵥ φ))/(1+Paper002.leverage M φ)^2=_
    rw [div_eq_mul_inv,inv_pow]
    ring

theorem diagonal_inverse_quadratic {d : ℕ} (M : Mat d) (hM : M.PosDef)
    (a s : Vec d) (k : ℝ) (hk : 0≤k)
    (hlower : ∀ x : Vec d,(∑ i,a i*(x i)^2)≤x ⬝ᵥ (M *ᵥ x))
    (hscale : ∀ i,(s i)^2≤k*a i) (x : Vec d) :
    (fun i => s i*x i) ⬝ᵥ (M⁻¹ *ᵥ (fun i => s i*x i))≤k*(∑ i,(x i)^2) := by
  let u := M⁻¹ *ᵥ (fun i => s i*x i)
  let q := (fun i => s i*x i) ⬝ᵥ u
  have hq : 0≤q := by simpa only [q,u,star_trivial] using hM.inv.posSemidef.2 (fun i => s i*x i)
  have hdiag := diagonal_energy_from_coercivity M a s k hk hlower hscale u
  have hMu : M *ᵥ u=(fun i => s i*x i) := Paper002.inverse_action M _ hM
  rw [hMu,dotProduct_comm] at hdiag
  change (∑ i,(s i*u i)^2)≤k*q at hdiag
  have hpair : q=x ⬝ᵥ (fun i => s i*u i) := by
    dsimp only [q,dotProduct]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun i => s i*u i)
  change (x ⬝ᵥ (fun i => s i*u i))^2≤(∑ i,(x i)^2)*(∑ i,(s i*u i)^2) at hcs
  rw [←hpair] at hcs
  have hx : 0≤(∑ i : Fin d,(x i)^2) := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have hmul := mul_le_mul_of_nonneg_left hdiag hx
  change q≤k*(∑ i,(x i)^2)
  by_cases hz : q=0
  · rw [hz]
    exact mul_nonneg hk (Finset.sum_nonneg (fun i _ => sq_nonneg (x i)))
  · have hqp : 0<q := lt_of_le_of_ne hq (Ne.symm hz)
    have hprod : q*q≤q*(k*(∑ i,(x i)^2)) := by nlinarith only [hcs,hmul]
    exact (mul_le_mul_iff_right₀ hqp).mp hprod

end GramCov.LocalEnergy
