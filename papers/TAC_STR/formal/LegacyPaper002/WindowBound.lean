import LegacyPaper002.WindowAssembly

set_option autoImplicit false
set_option maxHeartbeats 800000
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology MatrixOrder
namespace Paper002.Moment
universe u

theorem positive_moment_weighted_add {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ) (Z X Y : Ω → ℝ≥0∞)
    (hZ : Measurable Z) (hX : Measurable X) (hY : Measurable Y) (a b C D : ℝ≥0∞)
    (hpoint : ∀ ω, Z ω ≤ a*X ω+b*Y ω)
    (hx : positiveConditionalMoment m μ X ≤ᵐ[μ] fun _ => C)
    (hy : positiveConditionalMoment m μ Y ≤ᵐ[μ] fun _ => D) :
    positiveConditionalMoment m μ Z ≤ᵐ[μ] fun _ => a*C+b*D := by
  have hmon := positive_moment_mono m μ hm Z _ hZ
    ((measurable_const.mul hX).add (measurable_const.mul hY)) (ae_of_all μ hpoint)
  have hs := positive_moment_add m μ hm (fun ω => a*X ω) (fun ω => b*Y ω)
    (measurable_const.mul hX) (measurable_const.mul hY)
  have hpx := positive_moment_pullout m μ hm X (fun _ => a) hX measurable_const
  have hpy := positive_moment_pullout m μ hm Y (fun _ => b) hY measurable_const
  filter_upwards [hmon,hs,hpx,hpy,hx,hy] with ω hmon hs hpx hpy hx hy
  rw [hs,hpx,hpy] at hmon
  exact hmon.trans (add_le_add (mul_le_mul_left' hx a) (mul_le_mul_left' hy b))

namespace InverseMomentModel
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {F : Filtration ℕ mΩ} {d : ℕ} {K c p C₂ Cₛ : ℝ}

noncomputable def windowMaximum (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (L : ℝ) (k : ℕ) (T : Ω → ℕ) (ω : Ω) : ℝ≥0∞ := by
  classical
  exact ⨆ t : ℕ, if t ≤ T ω ∧ M.spectralWindow L k t ω then
    ENNReal.ofReal (‖WithLp.toLp 2 ((M.information t ω)⁻¹*ᵥM.score t ω)‖^p) else 0

theorem inverse_score_measurable (M : InverseMomentModel μ F d K c p C₂ Cₛ) (t : ℕ) :
    Measurable (fun ω => (M.information t ω)⁻¹*ᵥM.score t ω) :=
  measurable_matrix_mulVec d _ _ ((measurable_matrix_inverse d).comp (M.information_measurable t))
    ((M.martingale.stronglyMeasurable t).measurable.mono (F.le t) le_rfl)

theorem window_maximum_measurable (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (L : ℝ) (k : ℕ) (T : Ω → ℕ) (hT : Measurable[F 0] T) : Measurable (M.windowMaximum L k T) := by
  classical
  apply Measurable.iSup
  intro t
  exact (((euclidean_norm_measurable _ (M.inverse_score_measurable t)).pow_const p).ennreal_ofReal).ite
    ((F.le 0) _ ((measurableSet_le (measurable_const : Measurable[F 0] (fun _ : Ω => t)) hT).inter (M.spectral_window_measurable L k t))) measurable_const

end InverseMomentModel

theorem spectral_window_inverse_moment (d : ℕ) (K c p C₂ Cₛ : ℝ)
    (hK : 1 ≤ K) (hc : 0 < c) (hc1 : c ≤ 1) (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (ih : InverseMomentBelow.{u} (d+1) p C₂ Cₛ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
      (M : InverseMomentModel μ F (d+1) K c p C₂ Cₛ)
      (T : Ω → ℕ) (_ : Measurable[F 0] T) (L : ℝ) (_ : 0 < L) (k : ℕ),
      positiveConditionalMoment (F 0) μ (M.windowMaximum L k T) ≤ᵐ[μ]
        fun _ => ENNReal.ofReal (C*((2 : ℝ)^k*L)^(-p/2)) := by
  classical
  obtain ⟨CF,hCF,hfuture⟩ := total_future_from_dimension_induction (d+1) d (by omega)
    K c p C₂ Cₛ hK hc hc1 hp hC₂ hCₛ ih
  obtain ⟨CN,hCN,hnumer⟩ := last_block_numerator_event_moments (d+1) d (by omega)
    K c p C₂ Cₛ hK hc hc1 hp hC₂ hCₛ ih
  let a := (2:ℝ)^p
  let b := a*(2*K/c+2)^p*a
  have ha : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg ha (Real.rpow_nonneg (by positivity) _)) ha
  refine ⟨a*c^(-p/2)*CF+b*c^(-p)*(CN+CN),by positivity,?_⟩
  intro Ω mΩ μ inst F M T hT L hL k
  let ell := (2:ℝ)^k*L
  have hell : 0 < ell := mul_pos (pow_pos (by norm_num) k) hL
  let e : Fin d ↪ Fin (d+1) := ⟨Fin.castSucc,Fin.castSucc_injective d⟩
  let j := Fin.last d
  let P := M.spectralWindow L k
  let R := finiteLast P T
  let r := finiteFirst P T
  let S := {ω | ∃ t : ℕ, t ≤ T ω ∧ P t ω}
  obtain ⟨Q,hQ,horth,hframe⟩ := M.spectral_window_frame j L hL k T hT
  let N := M.rotate Q hQ horth
  let B := N.principal e
  have hr : Measurable[F 0] r := (M.spectral_window_first_last L k T hT).1
  have hR : Measurable[F 0] R := (M.spectral_window_first_last L k T hT).2
  have hS : MeasurableSet[F 0] S := M.spectral_window_event_measurable L k T hT
  have hRa := hR.mono (F.le 0) le_rfl
  have hra := hr.mono (F.le 0) le_rfl
  have hSa : MeasurableSet S := F.le 0 _ hS
  have hdiag (ω : Ω) (hω : ω ∈ S) : N.referenceInformation (R ω) ω j j ≤ 2*ell := by
    change (informationPrefix ((Q ω)ᵀ*M.prior ω*Q ω) (fun i => (Q ω)ᵀ*M.known i ω*Q ω) (R ω)) j j ≤ _
    rw [congruence_prefix]
    exact (hframe ω hω (R ω) le_rfl).le
  obtain ⟨hcross,hscalar⟩ := @hnumer Ω mΩ μ inst F N e j R hR S hS ell hell hdiag
  let X := S.indicator (fun ω => ENNReal.ofReal (finiteTailMaximum
    (fun t ω => |N.score t ω j|) (fun _ => 0) R ω ^p))
  let Y := S.indicator (fun ω => ENNReal.ofReal (finiteTailMaximum
    (fun t ω => |lastCross (N.information t ω) ⬝ᵥ ((leadingBlock (N.information t ω))⁻¹*ᵥleadingVector (N.score t ω))|)
    (fun _ => 0) R ω ^p))
  let Z := fun ω => ⨆ n : ℕ, ENNReal.ofReal (‖WithLp.toLp 2
    (CFC.sqrt (B.information (r ω) ω)*ᵥ((B.information (r ω+n) ω)⁻¹*ᵥB.score (r ω+n) ω))‖^p)
  have hXm : Measurable X := (((finite_tail_measurable _ (fun t =>
    continuous_abs.measurable.comp ((measurable_pi_apply j).comp ((N.martingale.stronglyMeasurable t).measurable.mono (F.le t) le_rfl)))
    _ R measurable_const hRa).pow_const p).ennreal_ofReal).indicator hSa
  have hYm : Measurable Y := (((finite_tail_measurable _ (principal_cross_measurable N e j)
    _ R measurable_const hRa).pow_const p).ennreal_ofReal).indicator hSa
  have hBm : Measurable (fun ω => CFC.sqrt (B.information (r ω) ω)) :=
    matrix_sqrt_measurable _ (B.selected_information_measurable r hra) (fun ω => (B.information_positive _ ω).posSemidef)
  have hZm : Measurable Z := Measurable.iSup (fun n => ((euclidean_norm_measurable _
    (measurable_matrix_mulVec d _ _ hBm (measurable_matrix_mulVec d _ _
      ((measurable_matrix_inverse d).comp (B.selected_information_measurable _ (hra.add measurable_const)))
      (B.selected_score_measurable _ (hra.add measurable_const))))).pow_const p).ennreal_ofReal)
  have hz := @hfuture Ω mΩ μ inst F B r hr
  have hxy : positiveConditionalMoment (F 0) μ (fun ω => X ω+Y ω) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal ((CN+CN)*ell^(p/2)) := by
    have hs := positive_moment_add (F 0) μ (F.le 0) X Y hXm hYm
    filter_upwards [hs,hscalar,hcross] with ω hs hx hy
    rw [hs]
    have hh : positiveConditionalMoment (F 0) μ X ω + positiveConditionalMoment (F 0) μ Y ω ≤ ENNReal.ofReal (CN*ell^(p/2))+ENNReal.ofReal (CN*ell^(p/2)) := add_le_add hx hy
    apply hh.trans
    rw [← ENNReal.ofReal_add (mul_nonneg hCN (Real.rpow_nonneg hell.le _)) (mul_nonneg hCN (Real.rpow_nonneg hell.le _))]
    apply ENNReal.ofReal_le_ofReal
    exact le_of_eq (by ring)
  have hpoint (ω : Ω) : M.windowMaximum L k T ω ≤
      ENNReal.ofReal (a*(c*ell)^(-p/2))*Z ω+
      ENNReal.ofReal (b*(c*ell)^(-p))*(X ω+Y ω) := by
    apply iSup_le
    intro t
    split_ifs with ht
    · have hω : ω ∈ S := ⟨t,ht⟩
      have hrt := (finite_first_spec P T ω t ht.1 ht.2).2
      have htR := (finite_last_spec P T ω t ht.1 ht.2).2.1
      have hrP := (finite_first_spec P T ω t ht.1 ht.2).1
      have hlower (s : ℕ) (hs : P s ω) : ∀ x, c*ell*coordinateSquare x ≤ x ⬝ᵥ(N.information s ω*ᵥx) := by
        intro x
        rw [M.rotate_information,congruence_pairing]
        have hx := hs.1 (Q ω*ᵥx)
        have hcq := mul_le_mul_of_nonneg_left hx hc.le
        have he := orthogonal_norm (Q ω) (horth ω) x
        have hnorm : (Q ω*ᵥx) ⬝ᵥ(Q ω*ᵥx)=coordinateSquare x := by
          have heq : (Q ω*ᵥx) ⬝ᵥ(Q ω*ᵥx)=coordinateSquare (Q ω*ᵥx) := by simp only [coordinateSquare,dotProduct,pow_two]
          rw [heq,coordinate_square_euclidean,coordinate_square_euclidean,he]
        rw [hnorm] at hcq
        have hh : c*ell*coordinateSquare x ≤ c*((Q ω*ᵥx) ⬝ᵥ(M.referenceInformation s ω*ᵥ(Q ω*ᵥx))) := by simpa only [ell,mul_assoc] using hcq
        exact hh.trans (M.lower s ω (Q ω*ᵥx))
      have hEr : ∀ x, c*ell*coordinateSquare x ≤ x ⬝ᵥ(B.information (r ω) ω*ᵥx) :=
        by simpa only [B,InverseMomentModel.principal_information,leadingBlock,e] using leading_quadratic_lower _ _ (hlower _ hrP)
      have he : N.information t ω j j ≤ (2*K/c)*(c*ell) := by
        have hd := information_prefix_dominated (N.prior ω) (N.prior_positive ω).posSemidef
          (fun i => N.known i ω) (fun i => N.actual i ω) K hK (fun i => N.dominated i ω) t (Pi.single j 1)
        have hdt : N.information t ω j j ≤ K*N.referenceInformation t ω j j := by
          simpa only [Matrix.mulVec_single_one,single_one_dotProduct] using hd
        have hdref : N.referenceInformation t ω j j ≤ 2*ell := by
          change (informationPrefix ((Q ω)ᵀ*M.prior ω*Q ω) (fun i => (Q ω)ᵀ*M.known i ω*Q ω) t) j j ≤ _
          rw [congruence_prefix]
          exact (hframe ω hω t htR).le
        have heq : (2*K/c)*(c*ell)=K*(2*ell) := by field_simp
        rw [heq]
        exact hdt.trans (mul_le_mul_of_nonneg_left hdref (by linarith))
      have hpow := block_inverse_power _ (N.information_positive t ω) (N.score t ω)
        (c*ell) (2*K/c) p (mul_pos hc hell) (by positivity) (by linarith) (hlower t ht.2) he
      have hprincipal := sqrt_lower_power _ (B.information_positive (r ω) ω) (c*ell) p
        (mul_pos hc hell) (by linarith) hEr ((B.information t ω)⁻¹*ᵥB.score t ω)
      rw [show B.information t ω=leadingBlock (N.information t ω) from N.principal_information e t ω] at hprincipal
      have henergy : ENNReal.ofReal (‖WithLp.toLp 2 ((leadingBlock (N.information t ω))⁻¹*ᵥleadingVector (N.score t ω))‖^p) ≤
          ENNReal.ofReal ((c*ell)^(-p/2))*Z ω := by
        have hh := ENNReal.ofReal_le_ofReal hprincipal
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos hc hell).le _)] at hh
        apply hh.trans
        apply mul_le_mul_left'
        have heqt : r ω+(t-r ω)=t := Nat.add_sub_of_le hrt
        simpa only [heqt,Z,B,InverseMomentModel.principal_information] using le_iSup (fun n => ENNReal.ofReal (‖WithLp.toLp 2
          (CFC.sqrt (B.information (r ω) ω)*ᵥ((B.information (r ω+n) ω)⁻¹*ᵥB.score (r ω+n) ω))‖^p)) (t-r ω)
      have hsc : ENNReal.ofReal (|N.score t ω j|^p) ≤ X ω := by
        dsimp only [X]
        rw [Set.indicator_of_mem hω]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _)
          (finite_tail_contains (fun t ω => |N.score t ω j|) (fun _ => 0) R ω t (Nat.zero_le t) htR) (by linarith))
      have hcr : ENNReal.ofReal (|lastCross (N.information t ω) ⬝ᵥ((leadingBlock (N.information t ω))⁻¹*ᵥleadingVector (N.score t ω))|^p) ≤ Y ω := by
        dsimp only [Y]
        rw [Set.indicator_of_mem hω]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _)
          (finite_tail_contains (fun t ω => |lastCross (N.information t ω) ⬝ᵥ((leadingBlock (N.information t ω))⁻¹*ᵥleadingVector (N.score t ω))|) (fun _ => 0) R ω t (Nat.zero_le t) htR) (by linarith))
      have hnorm : ‖WithLp.toLp 2 ((N.information t ω)⁻¹*ᵥN.score t ω)‖ =
          ‖WithLp.toLp 2 ((M.information t ω)⁻¹*ᵥM.score t ω)‖ := by
        change ‖WithLp.toLp 2 ((N.information t ω)⁻¹*ᵥ((Q ω)ᵀ*ᵥM.score t ω))‖ = _
        rw [M.rotate_information,orthogonal_inverse_action _ _ (horth ω) (M.information_positive t ω)]
        exact orthogonal_norm _ (orthogonal_reverse _ (horth ω)) _
      rw [hnorm] at hpow
      have hh := ENNReal.ofReal_le_ofReal hpow
      rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul ha,
        ENNReal.ofReal_mul (mul_nonneg hb (Real.rpow_nonneg (mul_pos hc hell).le _)),
        ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) p),ENNReal.ofReal_mul hb] at hh
      exact hh.trans (add_le_add (by simpa only [ENNReal.ofReal_mul ha,mul_assoc] using mul_le_mul_left' henergy (ENNReal.ofReal a))
        (by simpa only [ENNReal.ofReal_mul hb] using mul_le_mul_left' (add_le_add hsc hcr) (ENNReal.ofReal (b*(c*ell)^(-p)))))
    · exact bot_le
  have h := positive_moment_weighted_add (F 0) μ (F.le 0) _ Z (fun ω => X ω+Y ω)
    (M.window_maximum_measurable L k T hT) hZm (hXm.add hYm) _ _ _ _ hpoint hz hxy
  have he : ENNReal.ofReal (a*(c*ell)^(-p/2))*ENNReal.ofReal CF+
      ENNReal.ofReal (b*(c*ell)^(-p))*ENNReal.ofReal ((CN+CN)*ell^(p/2)) =
      ENNReal.ofReal ((a*c^(-p/2)*CF+b*c^(-p)*(CN+CN))*ell^(-p/2)) := by
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),Real.mul_rpow hc.le hell.le,Real.mul_rpow hc.le hell.le]
    congr 1
    have hpell : ell^(-p)*ell^(p/2)=ell^(-p/2) := by rw [← Real.rpow_add hell];congr 1;ring
    calc
      _ = a*c^(-p/2)*CF*ell^(-p/2)+(b*c^(-p)*(CN+CN))*(ell^(-p)*ell^(p/2)) := by ring
      _ = _ := by rw [hpell];ring
  simpa only [he,ell,a,b] using h

end Paper002.Moment
