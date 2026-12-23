import Paper.GramInverse
import LegacyPaper002.ClosedLoop

set_option autoImplicit false
open Real Matrix Paper002
open scoped BigOperators
namespace GramCov.LocalEnergy

theorem rectangular_congruence_pairing {n d : ℕ} (Γ : Matrix (Fin n) (Fin d) ℝ)
    (S : Mat n) (x y : Vec d) :
    x ⬝ᵥ((Γᵀ*S*Γ)*ᵥy)=(Γ*ᵥx) ⬝ᵥ(S*ᵥ(Γ*ᵥy)) := by
  simp only [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]

theorem transpose_action_injective {n d : ℕ} (Γ : Matrix (Fin n) (Fin d) ℝ)
    (hΓ : Function.Surjective (fun x : Vec d=>Γ*ᵥx)) :
    Function.Injective (fun x : Vec n=>Γᵀ*ᵥx) := by
  intro x y hxy
  obtain ⟨u,hu⟩:=hΓ (x-y)
  change Γᵀ*ᵥx=Γᵀ*ᵥy at hxy
  change Γ*ᵥu=x-y at hu
  have hz : Γᵀ*ᵥ(x-y)=0:=by rw [Matrix.mulVec_sub,hxy,sub_self]
  have hh:=congrArg (fun z : Vec d=>u ⬝ᵥz) hz
  change u ⬝ᵥ(Γᵀ*ᵥ(x-y))=u ⬝ᵥ0 at hh
  rw [dotProduct_zero,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,hu] at hh
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hh)

theorem rectangular_congruence_positive {n d : ℕ} (Γ : Matrix (Fin n) (Fin d) ℝ)
    (S : Mat n) (hS : S.PosDef) (hΓ : Function.Injective (fun x : Vec d=>Γ*ᵥx)) :
    (Γᵀ*S*Γ).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same hΓ

theorem rectangular_inverse_action {n d : ℕ} (Γ : Matrix (Fin n) (Fin d) ℝ)
    (S : Mat n) (hS : S.PosDef) (hΓ : Function.Bijective (fun x : Vec d=>Γ*ᵥx)) (φ : Vec n) :
    Γ*ᵥ((Γᵀ*S*Γ)⁻¹*ᵥ(Γᵀ*ᵥφ))=S⁻¹*ᵥφ := by
  have hM:=rectangular_congruence_positive Γ S hS hΓ.1
  have hh:=Paper002.inverse_action (Γᵀ*S*Γ) (Γᵀ*ᵥφ) hM
  have hs : S*ᵥ(Γ*ᵥ((Γᵀ*S*Γ)⁻¹*ᵥ(Γᵀ*ᵥφ)))=φ:=by
    apply transpose_action_injective Γ hΓ.2
    simpa only [Matrix.mulVec_mulVec,Matrix.mul_assoc] using hh
  apply Matrix.mulVec_injective_of_isUnit hS.isUnit
  rw [hs,Paper002.inverse_action S φ hS]

theorem rectangular_leverage_identity {n d : ℕ} (Γ : Matrix (Fin n) (Fin d) ℝ)
    (S : Mat n) (hS : S.PosDef) (hΓ : Function.Bijective (fun x : Vec d=>Γ*ᵥx)) (φ : Vec n) :
    Paper002.leverage (Γᵀ*S*Γ) (Γᵀ*ᵥφ)=Paper002.leverage S φ := by
  unfold Paper002.leverage
  rw [dotProduct_comm,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,
    dotProduct_comm,rectangular_inverse_action Γ S hS hΓ φ]

theorem rectangular_rls_update {n d : ℕ} (Γ : Matrix (Fin n) (Fin d) ℝ)
    (S : Mat n) (hS : S.PosDef) (hΓ : Function.Bijective (fun x : Vec d=>Γ*ᵥx))
    (truth estimate φ : Vec n) (e e' : Vec d) (y : ℝ)
    (he : Γ*ᵥe=estimate-truth) (he' : Γ*ᵥe'=Paper002.update S estimate φ y-truth) :
    e'=e+((y-φ ⬝ᵥestimate)/(1+Paper002.leverage (Γᵀ*S*Γ) (Γᵀ*ᵥφ))) •
      ((Γᵀ*S*Γ)⁻¹*ᵥ(Γᵀ*ᵥφ)) := by
  apply hΓ.1
  dsimp only
  rw [he',Matrix.mulVec_add,Matrix.mulVec_smul,he,rectangular_inverse_action Γ S hS hΓ φ,
    rectangular_leverage_identity Γ S hS hΓ φ]
  simp only [Paper002.update]
  module

theorem rectangular_outer_congruence {n d : ℕ} (Γ : Matrix (Fin n) (Fin d) ℝ) (φ : Vec n) :
    Γᵀ*vecMulVec φ φ*Γ=vecMulVec (Γᵀ*ᵥφ) (Γᵀ*ᵥφ) := by
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,←Matrix.mulVec_transpose]

theorem rectangular_information_identity {n d : ℕ} (Γ : Matrix (Fin n) (Fin d) ℝ)
    (A : Mat n) (φ : ℕ→Vec n) (N : ℕ) :
    Γᵀ*Paper002.information A φ N*Γ=
      Paper002.information (Γᵀ*A*Γ) (fun j=>Γᵀ*ᵥφ j) N := by
  simp only [Paper002.information,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sum,Matrix.sum_mul,
    rectangular_outer_congruence]

end GramCov.LocalEnergy
