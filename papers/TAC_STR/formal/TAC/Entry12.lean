import LegacyPaper002.GuoBursts
import LegacyPaper002.SpectralWindows
namespace TAC
open Paper002 Paper002.Moment Matrix
set_option maxHeartbeats 1000000
-- main.tex 193–205 (eq:localcond). Derive smallness of the current input
-- from smallness of the physical restart history and the parameter error.
theorem history_entry12 (p q : ℕ) (θ : Vec (p+(q+1))) (hg : θ (Fin.natAdd p 0) ≠ 0)
    (Y a Δ : ℝ) (ha : 0<a) (hΔ : 0<Δ) :
    ∃ c : ℝ, 0<c ∧ c≤Δ^2/16 ∧ ∀ (s : ClosedState p q) (r L D : ℝ),
    |r|≤Y → 0<L → 0≤D → quadraticLower L s.1.2 →
    1+energy s.1.2 (s.1.1-θ)+GuoBursts.physicalHistorySquare p q s+D ≤ c*L →
    1+energy s.1.2 (s.1.1-θ)+coordinateSquare (closedRegressor p q s (closedInput p q s r))+D ≤ a*L := by
  let b := θ (Fin.natAdd p 0)
  have hb : b ≠ 0 := hg
  let K := 8/b^2
  let U := 2*(1+coordinateSquare θ)
  let M := 1+K*(Y^2+U)
  have hK : 0 < K := by unfold K; positivity
  have hθ : 0 ≤ coordinateSquare θ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hU : 0 < U := by unfold U; positivity
  have hM : 0 < M := by unfold M; positivity
  let c := min (min (Δ^2/16) 1) (min (b^2/8) (a/M))
  have hc : 0 < c := by unfold c; positivity
  have hc1 : c ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hcb : c ≤ b^2/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hca : c ≤ a/M := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c,hc,(min_le_left _ _).trans (min_le_left _ _),?_⟩
  intro s r L D hr hl hd hlow hi
  let e := s.1.1-θ
  have hn := GuoBursts.physical_history_square_nonneg p q s
  have he : 0 ≤ coordinateSquare e := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : L*coordinateSquare e ≤ energy s.1.2 e := by
    simpa [coordinateSquare,energy,dotProduct,sq] using hlow e
  change 1+energy s.1.2 e+GuoBursts.physicalHistorySquare p q s+D ≤ c*L at hi
  have hec : coordinateSquare e ≤ c := (mul_le_mul_iff_right₀ hl).mp (by linarith)
  have hclose : |closedGain p q s-b| < |b|/2 := by
    have hi' := Finset.single_le_sum (f:=fun i => (e i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (Fin.natAdd p (0 : Fin (q+1))))
    change (closedGain p q s-b)^2 ≤ coordinateSquare e at hi'
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [sq_abs,div_pow,sq_abs]
    linarith [sq_pos_of_ne_zero hb]
  have hest : coordinateSquare s.1.1 ≤ U := by
    have hx := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      show (s.1.1 i)^2 ≤ 2*((e i)^2+(θ i)^2) by
        simp only [e,Pi.sub_apply]; nlinarith [sq_nonneg (s.1.1 i-2*θ i)])
    rw [← Finset.mul_sum,Finset.sum_add_distrib] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hec.trans hc1) (coordinateSquare θ)) (by norm_num))
  have hI := GuoBursts.ce_input_square_bound_off_bad p q s r b hb hclose
  have hV := (mul_nonneg hl.le he).trans hv
  have hR : r^2 ≤ Y^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hu : closedInput p q s r ^ 2 ≤ K*((Y^2+U)*(c*L)) := by
    refine hI.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    rw [add_mul]
    exact add_le_add (hR.trans (le_mul_of_one_le_right (sq_nonneg _) (by linarith)))
      ((mul_le_mul_of_nonneg_left hest hn).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) hU.le))
  rw [GuoBursts.closed_regressor_square_decomposition]
  have hx := mul_le_mul_of_nonneg_right ((le_div_iff₀ hM).mp hca) hl.le
  unfold M at hx
  change 1+energy s.1.2 e+_+D ≤ a*L
  linarith only [hi,hu,hx]
end TAC
