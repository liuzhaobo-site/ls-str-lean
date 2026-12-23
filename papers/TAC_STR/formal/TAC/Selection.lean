import TAC.Spectrum
import TAC.Leverage
namespace TAC
open Paper002 Paper002.Moment.BurstWindow Matrix Filter
open scoped Topology
-- main.tex 227–231. Minimal projections along arbitrary observation times.
theorem minimal_projection {d : ℕ} (hd : 0 < d) (A : Mat d) (hA : A.PosDef)
    (φ : ℕ → Vec d) (t : ℕ → ℕ) :
    ∃ (v : ℕ → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) (s : ℕ → ℕ),
      StrictMono s ∧ Tendsto (v ∘ s) atTop (𝓝 u) ∧ ‖u‖ = 1 ∧ ∀ k, ‖v k‖ = 1 ∧
      (∑ j ∈ Finset.range (t k), (φ j ⬝ᵥ WithLp.ofLp (v k))^2) ≤
      smallestEigenvalue hd (information A φ (t k)) (information_positive_all A φ hA _).isHermitian := by
  let h := fun k => (information_positive_all A φ hA (t k)).isHermitian
  have he (k : ℕ) : ∃ i, smallestEigenvalue hd _ (h k) = (h k).eigenvalues i := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf'
      (show (Finset.univ : Finset (Fin d)).Nonempty from ⟨⟨0,hd⟩,Finset.mem_univ _⟩) (h k).eigenvalues
    exact ⟨i,hi⟩
  choose i hi using he
  let v := fun k => (h k).eigenvectorBasis (i k)
  have hv (k) : ‖v k‖ = 1 := (h k).eigenvectorBasis.norm_eq_one _
  obtain ⟨u,hu,s,hs,ht⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).tendsto_subseq
    (x := v) (fun k => by simp [hv k])
  refine ⟨v,u,s,hs,ht,by simpa using hu,fun k => ⟨hv k,?_⟩⟩
  have hx : WithLp.ofLp (v k) ⬝ᵥ WithLp.ofLp (v k) = 1 := by
    simpa [coordinateSquare,dotProduct,sq,hv] using coordinate_square_euclidean (WithLp.ofLp (v k))
  have hp : 0 ≤ WithLp.ofLp (v k) ⬝ᵥ (A *ᵥ WithLp.ofLp (v k)) := by
    simpa using hA.posSemidef.2 (WithLp.ofLp (v k))
  have hh := information_quadratic A φ (t k) (WithLp.ofLp (v k))
  rw [(h k).mulVec_eigenvectorBasis (i k),dotProduct_smul,hx,smul_eq_mul,mul_one] at hh
  rw [hi k,hh]
  exact le_add_of_nonneg_left hp

-- main.tex 245–249. Choose a maximizing time, discarding the dummy endpoint.
theorem maximizing_times (h : ℕ → ℝ) (T : ℕ → ℕ) (ht : Tendsto T atTop atTop)
    (C : ℝ) (hc : 0 < C)
    (hb : ∀ᶠ k in atTop, Real.log (T k) ≤ C *
      (Finset.range (T k + 1)).sup' (by simp) (fun j => if j < T k then h j else 0)) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ Tendsto (h ∘ n) atTop atTop ∧
      ∀ᶠ k in atTop, n k < T k ∧ Real.log (T k) ≤ C*h (n k) := by
  have he (k : ℕ) := Finset.exists_mem_eq_sup'
    (show (Finset.range (T k + 1)).Nonempty by simp) (fun j => if j < T k then h j else 0)
  choose n _ hn using he
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)
  have hu : ∀ᶠ k in atTop, n k < T k ∧ Real.log (T k) ≤ C*h (n k) := by
    filter_upwards [hb,hl.eventually (eventually_gt_atTop 0)] with k hk hpos
    rw [hn k] at hk
    split_ifs at hk with hp
    · exact ⟨hp,hk⟩
    · rw [mul_zero] at hk
      exact (hpos.not_ge hk).elim
  have hg : Tendsto (h ∘ n) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hu,hl.eventually (eventually_ge_atTop (C*b))] with k hk h'
    exact le_of_mul_le_mul_left (h'.trans hk.2) hc
  refine ⟨n,tendsto_atTop.2 fun b => ?_,hg,hu⟩
  obtain ⟨M,hM⟩ := ((Finset.range b).finite_toSet.image h).bddAbove
  filter_upwards [hg.eventually (eventually_gt_atTop M)] with k hk
  by_contra! hlt
  exact hk.not_ge (hM ⟨n k,Finset.mem_range.mpr hlt,rfl⟩)
end TAC
