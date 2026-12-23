import LegacyPaper002.OrthogonalFrame
import LegacyPaper002.RotatedModel
import Mathlib.Topology.Instances.Matrix

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal Topology MatrixOrder
namespace Paper002.Moment

noncomputable def unitDirectionSequence (d : ℕ) (j : Fin d) : ℕ → {h : Vec d // h ⬝ᵥ h = 1} := by
  letI : SecondCountableTopology {h : Vec d // h ⬝ᵥ h = 1} :=
    Subtype.secondCountableTopology {h : Vec d | h ⬝ᵥ h = 1}
  letI : SeparableSpace {h : Vec d // h ⬝ᵥ h = 1} := SecondCountableTopology.to_separableSpace
  letI : Nonempty {h : Vec d // h ⬝ᵥ h = 1} := ⟨⟨Pi.single j 1,by simp⟩⟩
  exact denseSeq {h : Vec d // h ⬝ᵥ h = 1}

theorem unit_direction_sequence_dense (d : ℕ) (j : Fin d) : DenseRange (unitDirectionSequence d j) := by
  letI : SecondCountableTopology {h : Vec d // h ⬝ᵥ h = 1} :=
    Subtype.secondCountableTopology {h : Vec d | h ⬝ᵥ h = 1}
  letI : SeparableSpace {h : Vec d // h ⬝ᵥ h = 1} := SecondCountableTopology.to_separableSpace
  letI : Nonempty {h : Vec d // h ⬝ᵥ h = 1} := ⟨⟨Pi.single j 1,by simp⟩⟩
  exact denseRange_denseSeq {h : Vec d // h ⬝ᵥ h = 1}

theorem unit_direction_candidate {d : ℕ} (j : Fin d) (A : Mat d) (b : ℝ)
    (hex : ∃ h : Vec d, h ⬝ᵥ h = 1 ∧ h ⬝ᵥ (A*ᵥh) < b) :
    ∃ n : ℕ, (unitDirectionSequence d j n).val ⬝ᵥ (A*ᵥ(unitDirectionSequence d j n).val) < b := by
  let U := {h : Vec d // h ⬝ᵥ h = 1}
  have hc : Continuous (fun h : U => h.val ⬝ᵥ (A*ᵥh.val)) :=
    continuous_subtype_val.dotProduct (continuous_const.matrix_mulVec continuous_subtype_val)
  obtain ⟨h,hh,hb⟩ := hex
  exact (unit_direction_sequence_dense d j).exists_mem_open
    (isOpen_lt hc continuous_const) ⟨⟨h,hh⟩,hb⟩

theorem measurable_low_direction {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (j : Fin d) (A : Ω → Mat d) (b : Ω → ℝ) (hA : Measurable A) (hb : Measurable b)
    (hex : ∀ ω, ∃ h : Vec d, h ⬝ᵥ h = 1 ∧ h ⬝ᵥ (A ω*ᵥh) < b ω) :
    ∃ h : Ω → Vec d, Measurable h ∧ ∀ ω, h ω ⬝ᵥ h ω = 1 ∧ h ω ⬝ᵥ (A ω*ᵥh ω) < b ω := by
  classical
  have hexn (ω : Ω) := unit_direction_candidate j (A ω) (b ω) (hex ω)
  let n := fun ω => Nat.find (hexn ω)
  have hn : Measurable n := measurable_find hexn (fun k => measurableSet_lt
    (measurable_dot_product d _ _ measurable_const
      (measurable_matrix_mulVec d A _ hA measurable_const)) hb)
  refine ⟨fun ω => (unitDirectionSequence d j (n ω)).val,?_,?_⟩
  · exact (measurable_of_countable (fun n : ℕ => (unitDirectionSequence d j n).val)).comp hn
  · intro ω
    exact ⟨(unitDirectionSequence d j (n ω)).property,Nat.find_spec (hexn ω)⟩

theorem measurable_low_frame {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (j : Fin d) (A : Ω → Mat d) (b : Ω → ℝ) (hA : Measurable A) (hb : Measurable b)
    (hex : ∀ ω, ∃ h : Vec d, h ⬝ᵥ h = 1 ∧ h ⬝ᵥ (A ω*ᵥh) < b ω) :
    ∃ Q : Ω → Mat d, Measurable Q ∧ ∀ ω, (Q ω)ᵀ*Q ω=1 ∧
      ((Q ω)ᵀ*A ω*Q ω) j j < b ω := by
  obtain ⟨h,hm,hh⟩ := measurable_low_direction j A b hA hb hex
  let Q := fun ω => householder (Pi.single j 1-h ω)
  refine ⟨Q,householder_measurable _ (measurable_const.sub hm),?_⟩
  intro ω
  refine ⟨householder_orthogonal _,?_⟩
  have he := householder_unit_direction j (h ω) (hh ω).1
  have hq := congruence_pairing (Q ω) (A ω) (Pi.single j 1) (Pi.single j 1)
  rw [he] at hq
  have hdiag : ((Q ω)ᵀ*A ω*Q ω) j j = h ω ⬝ᵥ (A ω*ᵥh ω) := by
    simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using hq
  rw [hdiag]
  exact (hh ω).2

end Paper002.Moment
