import Paper.BurstCanonicalPrefix
import Paper.BurstTransitionNonexit
import Paper.StoppedNoiseConsequences
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Real Matrix Polynomial Paper002 Paper002.Moment
open scoped BigOperators MatrixOrder
namespace GramCov.FrozenTracking
open GramCov.LocalEnergy GramCov.FrozenDerivative GramCov.GrowthState Paper002.Moment.BurstWindow

-- latex/main.tex:995-1038. Actual CE trajectory, same Γ and same LS prior, through the last possible exit update.
theorem source_closed_transition_prefix (p q m k : ℕ)
    (e : Fin (m+(k+1)) ≃ Fin (p+(q+1))) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (a b A Y Cw K : ℝ) (ha : 0<a) (hb : 0<b) (hA : 0≤A) (hCw : 0≤Cw) (hK : 0≤K) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let G:=actualImpulseGram p q truth Γs (p+(q+1))
    let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
    let P : Mat (m+(k+1)):=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    ∃ δ c C B : ℝ,0<δ ∧ 0<c ∧ 0<C ∧ 0<B ∧
      ∀ (s₀ : ClosedState p q) (r w : ℕ → ℝ) (T : ℕ) (κ R Λ L J D : ℝ),
      s₀.1.2.PosDef → 0≤κ → 0≤R → 1≤Λ → 1≤L → 0≤J → R≤J*Λ →
      0≤D → D≤a*L/2 → (T:ℝ)≤J*Λ →
      GuoBursts.physicalHistorySquare p q s₀≤A*J*Λ →
      let run:=Paper002.closedRun p q truth s₀ r w
      let θ:=fun j=>(run j).1.1
      let M₀:=Γᵀ*s₀.1.2*Γ
      let M:=fun j=>Γᵀ*(run j).1.2*Γ
      let ec:=fun j=>coordinateVector (canonicalError p q m k truth (run j).1.1 Ac Bc S W hbij)
      ‖WithLp.toLp 2 (plantKernelBoundaryState p q (m+(k+1)) truth (Γ*(1-P))
        (varyingOutputSignal p q truth θ s₀ r w) (varyingInputSignal p q truth θ s₀ r w) w 0)‖^2≤A*L →
      (∀ j<T,|r j|≤Y) →
      (∀ t≤T,(∑ j∈Finset.range t,(w j)^2)≤Cw*((t:ℝ)+R)) →
      (∀ x : Vec (m+(k+1)),a*(L*‖WithLp.toLp 2 x‖^2+J*‖WithLp.toLp 2 (P*ᵥx)‖^2)≤x ⬝ᵥ(M₀*ᵥx)) →
      (∀ t≤T,∀ x : Vec (m+(k+1)),(b*(t:ℝ)-D)*‖WithLp.toLp 2 (x-P*ᵥx)‖^2≤
        ∑ j∈Finset.range t,((Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j) ⬝ᵥ(x-P*ᵥx))^2) →
      (∀ t≤T,(∀ j<t,Paper002.closedGain p q (run j)≠0) →
        ec t ⬝ᵥ(M t*ᵥec t)≤K*(A*κ+R+Real.log ((M t).det/M₀.det))) →
      B*(κ+R+Λ)/L<δ^2 →
      ∀ t≤T,‖WithLp.toLp 2 (ec t)‖<δ ∧
        ‖WithLp.toLp 2 (ec t)‖^2≤B*(κ+R+Λ)/L ∧
        ∀ x : Vec (m+(k+1)),
          c*(L+(t:ℝ)/Λ)*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M t*ᵥx) ∧
          x ⬝ᵥ(M t*ᵥx)≤(1+C*Λ)*(x ⬝ᵥ(M₀*ᵥx))+C*((t:ℝ)+R)*‖WithLp.toLp 2 x‖^2 := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let G:=actualImpulseGram p q truth Γs (p+(q+1))
  let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
  let P : Mat (m+(k+1)):=Matrix.reindex e.symm e.symm (rangeProjection G hG)
  obtain ⟨δp,c,C,hδp,hc,hC,hpath⟩:=source_transition_path_sandwich p q (m+(k+1)) e truth hB Γ a b A Y Cw ha hb hA hCw
  have htruth : truth (Fin.natAdd p 0)≠0:=by
    have hh:=hB 0 (by simp)
    simpa [trueInputCoefficients,←Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.zero_lt_succ q)] using hh
  obtain ⟨δ,hδ,hball⟩:=source_canonical_prefix_ball p q m k truth Ac Bc S W hbij htruth δp hδp
  obtain ⟨B,hBpos,hnonexit⟩:=transition_ls_strict_prefix_nonexit (m+(k+1)) a c C A K ha hc hC.le hA hK
  refine ⟨δ,c,C,B,hδ,hc,hC,hBpos,?_⟩
  intro s₀ r w T κ R Λ L J D hI hκ hR hΛ hL hJ hRJ hD hDL hTJ hphysical
  let run:=Paper002.closedRun p q truth s₀ r w
  let θ:=fun j=>(run j).1.1
  let M₀:=Γᵀ*s₀.1.2*Γ
  let M:=fun j=>Γᵀ*(run j).1.2*Γ
  let ec:=fun j=>coordinateVector (canonicalError p q m k truth (run j).1.1 Ac Bc S W hbij)
  intro hχ href hnoise hprior hocc hLS hsmall
  have hM₀ : M₀.PosDef:=rectangular_congruence_positive Γ s₀.1.2 hI
    (source_coordinate_bijective p q m k Ac Bc S W hbij).1
  have hM (t : ℕ) : (M t).PosDef:=source_closed_coordinate_positive p q m k truth Ac Bc S W hbij s₀ hI r w t
  have hmono (t : ℕ) : M₀≤M t:=actual_coordinate_information_monotone p q m k truth Ac Bc S W hbij s₀ hI r w t
  have hpriorOrder : (a*L) • (1:Mat (m+(k+1)))≤M₀:=by
    apply prior_order_from_quadratic M₀ hM₀
    intro x
    rw [coordinate_square_euclidean]
    have hh:=hprior x
    have hz:=mul_nonneg (mul_nonneg ha.le hJ) (sq_nonneg ‖WithLp.toLp 2 (P*ᵥx)‖)
    nlinarith only [hh,hz]
  have hmat (t : ℕ) (ht : t≤T) (hpast : ∀j<t,‖WithLp.toLp 2 (ec j)‖<δ) :
      ∀ x : Vec (m+(k+1)),c*(L+(t:ℝ)/Λ)*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M t*ᵥx) ∧
        x ⬝ᵥ(M t*ᵥx)≤(1+C*Λ)*(x ⬝ᵥ(M₀*ᵥx))+C*((t:ℝ)+R)*‖WithLp.toLp 2 x‖^2 := by
    have hh:=hpath θ s₀ r w M₀ t L J Λ R D (zero_le_one.trans hL) hJ hΛ hR hRJ hD hDL hphysical hχ
      (fun j hj=>(hball (θ j) (hpast j hj)).1)
      (fun j hj=>(hball (θ j) (hpast j hj)).2)
      (fun j hj=>href j (lt_of_lt_of_le hj ht))
      (fun n hn=>hnoise n (hn.trans ht)) hprior
    dsimp only [θ,run] at hh
    simp only [actual_closed_varying_regressor] at hh
    have hh':=hh (fun n hn=>hocc n (hn.trans ht)) t le_rfl
      ((Nat.cast_le.mpr ht).trans hTJ)
    rw [←source_closed_coordinate_information p q m k truth Ac Bc S W s₀ r w t] at hh'
    exact hh'
  have horder (t : ℕ) (ht : t≤T) (hpast : ∀j<t,‖WithLp.toLp 2 (ec j)‖<δ) :
      M t≤(1+C*Λ) • M₀+(C*((t:ℝ)+R)) • (1:Mat (m+(k+1))) := by
    apply Matrix.le_iff.mpr
    have hu : ((1+C*Λ) • M₀+(C*((t:ℝ)+R)) • (1:Mat (m+(k+1)))).IsHermitian:=by
      have hh : M₀ᴴ=M₀:=hM₀.1
      simpa only [Matrix.IsHermitian,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
        star_trivial,Matrix.conjTranspose_one] using
        congrArg (fun Z : Mat (m+(k+1))=>(1+C*Λ) • Z+(C*((t:ℝ)+R)) • (1:Mat (m+(k+1)))) hh
    refine ⟨hu.sub (hM t).isHermitian,?_⟩
    intro x
    change 0≤x ⬝ᵥ((_-M t)*ᵥx)
    rw [Matrix.sub_mulVec,dotProduct_sub,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
      Matrix.one_mulVec,dotProduct_add,dotProduct_smul,dotProduct_smul]
    have hxx : x ⬝ᵥx=‖WithLp.toLp 2 x‖^2:=by rw [←coordinate_square_euclidean];simp [coordinateSquare,dotProduct,pow_two]
    rw [hxx]
    exact sub_nonneg.mpr (hmat t ht hpast x).2
  have he:=hnonexit M₀ M ec T κ R Λ L δ hM₀ (fun t _=>hM t) (fun t _=>hmono t)
    hκ hR hΛ hL hδ hpriorOrder hsmall
    (fun t ht hpast=>⟨horder t ht hpast,(hmat t ht hpast (ec t)).1,
      hLS t ht (fun j hj=>(hball (θ j) (hpast j hj)).1)⟩)
  intro t ht
  exact ⟨(he t ht).1,(he t ht).2,hmat t ht (fun j hj=>(he j (hj.le.trans ht)).1)⟩

end GramCov.FrozenTracking
