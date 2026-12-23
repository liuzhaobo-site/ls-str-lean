import Paper.SourceRegressorApplication
import Paper.SourceCoordinateRLS
import Paper.ComparisonAssembly
import Paper.BlockProjection
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy
open scoped BigOperators

theorem source_coordinate_normal_equation (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Paper002.ClosedState p q) (hS : s₀.1.2.PosDef) (r w : ℕ → ℝ) (N : ℕ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let e:=coordinateVector (canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w N).1.1 Ac Bc S W hbij)
    let e₀:=coordinateVector (canonicalError p q m k truth s₀.1.1 Ac Bc S W hbij)
    (Γᵀ*(Paper002.closedRun p q truth s₀ r w N).1.2*Γ)*ᵥe=
      (Γᵀ*s₀.1.2*Γ)*ᵥe₀+∑j∈Finset.range N,w j • (Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j) := by
  dsimp only
  rw [←Matrix.mulVec_mulVec,source_coordinate_error_reconstruction,
    ←Matrix.mulVec_mulVec,Paper002.closed_normal_equation p q truth s₀ hS r w N,
    Matrix.mulVec_add,Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul]
  rw [←Matrix.mulVec_mulVec,source_coordinate_error_reconstruction,←Matrix.mulVec_mulVec]

theorem source_actual_information_difference (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : GramCov.RLS.Mat m) (s₀ : Paper002.ClosedState p q) (r w : ℕ → ℝ)
    (z : ℕ → Vec m) (T : ℕ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let E:=strongEmbedding m (k+1)
    let M₀:=Γᵀ*s₀.1.2*Γ
    let φ:=fun n=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w n
    let φr:=fun n=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 n) (r n)
    let d:=fun n=>φ n-(E*ᵥz n+φr n)
    let A:=GramCov.initialReferenceEnvelope M₀ (E*Eᵀ) φr T
    let Xi:=∑j∈Finset.range T,(Matrix.vecMulVec (z j) (z j)-(1:Mat m))
    let C:=∑j∈Finset.range T,Matrix.vecMulVec (z j) (φr j)
    Γᵀ*(Paper002.closedRun p q truth s₀ r w T).1.2*Γ-A=
      E*Xi*Eᵀ+E*C+Cᵀ*Eᵀ+
        ∑j∈Finset.range T,(Matrix.vecMulVec (E*ᵥz j+φr j) (d j)+Matrix.vecMulVec (d j) (φ j)) := by
  dsimp only
  rw [source_closed_coordinate_information]
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let E:=strongEmbedding m (k+1)
  let φ:=fun n=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w n
  let φr:=fun n=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 n) (r n)
  let d:=fun n=>φ n-(E*ᵥz n+φr n)
  have h:=GramCov.ScoreComparison.actual_information_difference E (Γᵀ*s₀.1.2*Γ) z φr d T
  dsimp only at h
  have hφ (n : ℕ) : E*ᵥz n+φr n+d n=φ n := by dsimp only [d];abel
  simp_rw [hφ] at h
  exact h


theorem source_actual_score_comparison (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Paper002.ClosedState p q) (hS : s₀.1.2.PosDef) (r w : ℕ → ℝ)
    (z : ℕ → Vec m) (T : ℕ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let E:=strongEmbedding m (k+1)
    let M₀:=Γᵀ*s₀.1.2*Γ
    let M:=Γᵀ*(Paper002.closedRun p q truth s₀ r w T).1.2*Γ
    let φ:=fun n=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w n
    let φr:=fun n=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 n) (r n)
    let o:=fun n=>E*ᵥz n+φr n
    let d:=fun n=>φ n-o n
    let e:=coordinateVector (canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w T).1.1 Ac Bc S W hbij)
    let e₀:=coordinateVector (canonicalError p q m k truth s₀.1.1 Ac Bc S W hbij)
    let A:=GramCov.initialReferenceEnvelope M₀ (E*Eᵀ) φr T
    let R:=Eᵀ*A⁻¹
    R*ᵥ(∑j∈Finset.range T,w j • o j)=
      Eᵀ*ᵥe-R*ᵥ(M₀*ᵥe₀)-R*ᵥ(∑j∈Finset.range T,w j • d j)+R*ᵥ((M-A)*ᵥe) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let E:=strongEmbedding m (k+1)
  let M₀:=Γᵀ*s₀.1.2*Γ
  let M:=Γᵀ*(Paper002.closedRun p q truth s₀ r w T).1.2*Γ
  let φ:=fun n=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w n
  let φr:=fun n=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 n) (r n)
  let o:=fun n=>E*ᵥz n+φr n
  let d:=fun n=>φ n-o n
  let e:=coordinateVector (canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w T).1.1 Ac Bc S W hbij)
  let e₀:=coordinateVector (canonicalError p q m k truth s₀.1.1 Ac Bc S W hbij)
  let A:=GramCov.initialReferenceEnvelope M₀ (E*Eᵀ) φr T
  have hM₀ : M₀.PosDef:=rectangular_congruence_positive Γ s₀.1.2 hS
    (source_coordinate_bijective p q m k Ac Bc S W hbij).1
  have hA : A.PosDef:=GramCov.AuxiliaryScore.isometric_envelope_positive M₀ hM₀ E
    (strong_embedding_isometry m (k+1)) φr T
  have hn:=source_coordinate_normal_equation p q m k truth Ac Bc S W hbij s₀ hS r w T
  change M*ᵥe=M₀*ᵥe₀+∑j∈Finset.range T,w j • φ j at hn
  have hsplit : (∑j∈Finset.range T,w j • φ j)=
      (∑j∈Finset.range T,w j • o j)+(∑j∈Finset.range T,w j • d j) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [←smul_add]
    congr 1
    dsimp only [d]
    abel
  rw [hsplit] at hn
  have hh:=GramCov.ScoreComparison.normal_score_comparison E A M hA e (M₀*ᵥe₀)
    (∑j∈Finset.range T,w j • o j) (∑j∈Finset.range T,w j • d j) (by simpa only [add_assoc] using hn)
  simpa only [E,A,M,M₀,Γ,φr,o,d,φ,e,e₀,←Matrix.mulVec_mulVec] using hh

theorem source_actual_initial_bias_energy (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Paper002.ClosedState p q) (hS : s₀.1.2.PosDef) (r : ℕ → ℝ) (L : ℝ) (hL : 1≤L)
    (hlower : ∀ x : Vec (m+(k+1)),L*‖WithLp.toLp 2 x‖^2≤
      x ⬝ᵥ(((sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*s₀.1.2*sourceCoordinateMatrix p q m k Ac Bc S W)*ᵥx)) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let E:=strongEmbedding m (k+1)
    let M₀:=Γᵀ*s₀.1.2*Γ
    let φr:=fun n=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 n) (r n)
    let e₀:=coordinateVector (canonicalError p q m k truth s₀.1.1 Ac Bc S W hbij)
    let bias:=fun t=>Eᵀ*ᵥ((GramCov.initialReferenceEnvelope M₀ (E*Eᵀ) φr t)⁻¹*ᵥ(M₀*ᵥe₀))
    Summable (fun t=>‖WithLp.toLp 2 (bias t)‖^2) ∧
      (∑'t,‖WithLp.toLp 2 (bias t)‖^2)≤2*Paper002.energy s₀.1.2 (s₀.1.1-truth) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let E:=strongEmbedding m (k+1)
  let M₀:=Γᵀ*s₀.1.2*Γ
  let φr:=fun n=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 n) (r n)
  let e₀:=coordinateVector (canonicalError p q m k truth s₀.1.1 Ac Bc S W hbij)
  have hM₀ : M₀.PosDef:=rectangular_congruence_positive Γ s₀.1.2 hS
    (source_coordinate_bijective p q m k Ac Bc S W hbij).1
  have hh:=GramCov.ScoreComparison.actual_initial_bias_energy E (strong_embedding_isometry m (k+1))
    M₀ hM₀ φr e₀ L hL (hlower e₀)
  have he:=source_coordinate_energy_identity p q m k truth s₀.1.1 Ac Bc S W hbij s₀.1.2
  change e₀ ⬝ᵥ(M₀*ᵥe₀)=Paper002.energy s₀.1.2 (s₀.1.1-truth) at he
  rw [he] at hh
  exact hh

theorem source_actual_expanded_score_comparison (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Paper002.ClosedState p q) (hS : s₀.1.2.PosDef) (r w : ℕ → ℝ)
    (z : ℕ → Vec m) (T : ℕ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let E:=strongEmbedding m (k+1)
    let M₀:=Γᵀ*s₀.1.2*Γ
    let M:=Γᵀ*(Paper002.closedRun p q truth s₀ r w T).1.2*Γ
    let φ:=fun n=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w n
    let φr:=fun n=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 n) (r n)
    let o:=fun n=>E*ᵥz n+φr n
    let d:=fun n=>φ n-o n
    let e:=coordinateVector (canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w T).1.1 Ac Bc S W hbij)
    let e₀:=coordinateVector (canonicalError p q m k truth s₀.1.1 Ac Bc S W hbij)
    let A:=GramCov.initialReferenceEnvelope M₀ (E*Eᵀ) φr T
    let R:=Eᵀ*A⁻¹
    let Xi:=∑j∈Finset.range T,(Matrix.vecMulVec (z j) (z j)-(1:Mat m))
    let C:=∑j∈Finset.range T,Matrix.vecMulVec (z j) (φr j)
    R*ᵥ(∑j∈Finset.range T,w j • o j)=
      Eᵀ*ᵥe-R*ᵥ(M₀*ᵥe₀)-R*ᵥ(∑j∈Finset.range T,w j • d j)+
        (R*E)*ᵥ(Xi*ᵥ(Eᵀ*ᵥe))+(R*E)*ᵥ(C*ᵥe)+R*ᵥ(Cᵀ*ᵥ(Eᵀ*ᵥe))+
        R*ᵥ((∑j∈Finset.range T,Matrix.vecMulVec (o j) (d j))*ᵥe)+
        R*ᵥ((∑j∈Finset.range T,Matrix.vecMulVec (d j) (φ j))*ᵥe) := by
  dsimp only
  have hh:=source_actual_score_comparison p q m k truth Ac Bc S W hbij s₀ hS r w z T
  dsimp only at hh
  rw [source_actual_information_difference p q m k truth Ac Bc S W s₀ r w z T] at hh
  simp only [Matrix.add_mulVec,Matrix.mulVec_add,Finset.sum_add_distrib,←Matrix.mulVec_mulVec] at hh ⊢
  rw [hh]
  abel

end GramCov.RecordMeasure
