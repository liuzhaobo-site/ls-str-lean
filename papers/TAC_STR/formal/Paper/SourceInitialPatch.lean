import Paper.CovarianceLower
import Paper.SourcePriorScale
import Paper.SourcePredictability
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Matrix Polynomial Paper002 Paper002.Moment MeasureTheory
open GramCov.SourceWeak GramCov.FrozenTracking GramCov.FrozenDerivative GramCov.LocalEnergy
open scoped BigOperators Classical
namespace GramCov.Nonexit

theorem coordinate_dummy_prior {n d : ℕ} (hd : 0<d)
    (Γ : Matrix (Fin n) (Fin d) ℝ) (hΓ : Function.Injective (fun x : Vec d=>Γ*ᵥx))
    (K : ℝ) (hK : 0<K) :
    ∃A : Mat n,A.PosDef ∧ ∀x : Vec d,K*coordinateSquare x≤x ⬝ᵥ((Γᵀ*A*Γ)*ᵥx) := by
  have hQ : (Γᵀ*(1:Mat n)*Γ).PosDef:=rectangular_congruence_positive Γ 1 Matrix.PosDef.one hΓ
  obtain ⟨c,hc,hb⟩:=GramCov.AuxiliaryCovariance.positive_gram_uniform_lower hd _ hQ
  let A:Mat n:=(K/c) • (1:Mat n)
  have hA : A.PosDef:=Matrix.PosDef.one.smul (div_pos hK hc)
  refine ⟨A,hA,?_⟩
  intro x
  have hh:=mul_le_mul_of_nonneg_left (hb x) (div_nonneg hK.le hc.le)
  rw [←coordinate_square_euclidean] at hh
  have he : (K/c)*(c*coordinateSquare x)=K*coordinateSquare x:=by field_simp
  rw [he] at hh
  dsimp only [A]
  simpa only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul] using hh

theorem initial_patch_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q : ℕ) (E : Set Ω) (hE : MeasurableSet[F 0] E)
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (dummy : Paper002.ClosedState p q) :
    Measurable[F 0] (E.piecewise s₀ (fun _=>dummy)) :=
  hs.piecewise hE measurable_const

theorem initial_patch_information {Ω : Type*} (p q d : ℕ)
    (Γ : Matrix (Fin (p+(q+1))) (Fin d) ℝ) (E : Set Ω)
    (s₀ : Ω→Paper002.ClosedState p q) (dummy : Paper002.ClosedState p q) (L : Ω→ℝ) (K : ℝ)
    (hI : ∀ω∈E,(s₀ ω).1.2.PosDef) (hdummy : dummy.1.2.PosDef)
    (hprior : ∀ω∈E,∀x : Vec d,L ω*coordinateSquare x≤x ⬝ᵥ((Γᵀ*(s₀ ω).1.2*Γ)*ᵥx))
    (hKprior : ∀x : Vec d,K*coordinateSquare x≤x ⬝ᵥ((Γᵀ*dummy.1.2*Γ)*ᵥx)) :
    (∀ω,((E.piecewise s₀ (fun _=>dummy)) ω).1.2.PosDef) ∧
    ∀ω x,(E.piecewise L (fun _=>K)) ω*coordinateSquare x≤
      x ⬝ᵥ((Γᵀ*((E.piecewise s₀ (fun _=>dummy)) ω).1.2*Γ)*ᵥx) := by
  constructor
  · intro ω
    by_cases he : ω∈E
    · simpa only [Set.piecewise_eq_of_mem E s₀ (fun _=>dummy) he] using hI ω he
    · simpa only [Set.piecewise_eq_of_notMem E s₀ (fun _=>dummy) he] using hdummy
  · intro ω x
    by_cases he : ω∈E
    · simpa only [Set.piecewise_eq_of_mem E s₀ (fun _=>dummy) he,
        Set.piecewise_eq_of_mem E L (fun _=>K) he] using hprior ω he x
    · simpa only [Set.piecewise_eq_of_notMem E s₀ (fun _=>dummy) he,
        Set.piecewise_eq_of_notMem E L (fun _=>K) he] using hKprior x

theorem initial_patch_closed_run_agrees {Ω : Type*} (p q : ℕ) (truth : Vec (p+(q+1)))
    (E : Set Ω) (s₀ : Ω→Paper002.ClosedState p q) (dummy : Paper002.ClosedState p q)
    (r w : ℕ→Ω→ℝ) (ω : Ω) (hω : ω∈E) (N : ℕ) :
    Paper002.closedRun p q truth ((E.piecewise s₀ (fun _=>dummy)) ω)
      (fun j=>r j ω) (fun j=>w j ω) N=
    Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N := by
  rw [Set.piecewise_eq_of_mem E s₀ (fun _=>dummy) hω]

end GramCov.Nonexit
