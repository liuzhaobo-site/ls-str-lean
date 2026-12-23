import Paper.StoppedBlockGain

set_option autoImplicit false
open Real Matrix Paper002 Paper002.Moment GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators
namespace GramCov.LocalEnergy

theorem actual_stopped_block_leverage (m a : ℕ) (A M : Mat (m+a))
    (hA : A.PosDef) (hM : M.PosDef) (r : ℕ→Vec (m+a)) (N : ℕ)
    (e : Coordinates m a) (φ η : Vec (m+a))
    (ns : EuclideanSpace ℝ (Fin m)) (nw : EuclideanSpace ℝ (Fin a))
    (c C Cn Cr ρ L H D v : ℝ) (hc : 0<c) (hC : 0≤C) (hCn : 0≤Cn) (hCr : 0≤Cr)
    (hρ : 0<ρ) (hρ1 : ρ<1) (hL : 1≤L) (hH : L≤H) (hD : D≤L)
    (hprior : ∀x : Vec (m+a),L*coordinateSquare x≤x ⬝ᵥ(A*ᵥx))
    (hstop : ∀x : Vec (m+a),c*(x ⬝ᵥ(referenceEnvelope A
      (strongEmbedding m a*(strongEmbedding m a)ᵀ) r H N*ᵥx))≤x ⬝ᵥ(M*ᵥx))
    (henergy : coordinateVector e ⬝ᵥ(M*ᵥcoordinateVector e)≤C*(D+Real.log (1+(N:ℝ)/H)))
    (hs : ‖ns‖^2≤Cn*v^2) (hw : ‖nw‖^2≤Cn*‖e.1‖^2*v^2)
    (g : ℕ→ℝ) (hg : ∀j,|g j|≤Cr*ρ^j)
    (hφ : φ=coordinateVector (ns,nw)+(∑j∈Finset.range (N+1),g (N-j) • r j)+η) :
    Paper002.leverage M φ≤
      (3*(2*((c+C)/c^2)*Cn+c⁻¹*Cr^2/(1-ρ)+c⁻¹))*
      (v^2/(L+(N:ℝ))+referenceLeverage A (strongEmbedding m a*(strongEmbedding m a)ᵀ) r H ρ N+
        coordinateSquare η/(L+Real.log (1+(N:ℝ)/H))) ∧
    coordinateSquare (coordinateScaling e*ᵥ((1+Paper002.leverage M φ)⁻¹ • (M⁻¹*ᵥφ)))≤
      ((c+C)/(c^2*(L+(N:ℝ))))*Paper002.leverage M φ/(1+Paper002.leverage M φ)^2 := by
  let P:=strongEmbedding m a*(strongEmbedding m a)ᵀ
  have hPs : Pᵀ=P:=by simp only [P,Matrix.transpose_mul,Matrix.transpose_transpose]
  have hPi : P*P=P:=by
    dsimp only [P]
    rw [Matrix.mul_assoc,←Matrix.mul_assoc (strongEmbedding m a)ᵀ,
      strong_embedding_isometry,Matrix.one_mul]
  have hLp : 0<L:=lt_of_lt_of_le zero_lt_one hL
  have hHp : 0<H:=hLp.trans_le hH
  have hLN : 0<L+(N:ℝ):=add_pos_of_pos_of_nonneg hLp (Nat.cast_nonneg N)
  have hρden : 0<1-ρ:=sub_pos.mpr hρ1
  have hell : 0≤Real.log (1+(N:ℝ)/H):=Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hh:=actual_stopped_block_gain m a A M hM r N e φ c C L H D hc hC hLp hH hD hprior hstop henergy
  have hnoise:=scaled_frozen_noise_quadratic M e ns nw ((c+C)/(c^2*(L+(N:ℝ)))) Cn v
    (by positivity) hCn hs hw hh.2.1
  have hnoise' : coordinateVector (ns,nw) ⬝ᵥ(M⁻¹*ᵥcoordinateVector (ns,nw))≤
      (2*((c+C)/c^2)*Cn)*(v^2/(L+(N:ℝ))) := by
    exact hnoise.trans_eq (by simp only [div_eq_mul_inv,_root_.mul_inv_rev];ring)
  have hreference:=stopped_reference_filter_quadratic A P M hA hPs hPi hM r H ρ Cr c
    hHp hρ hρ1 hCr hc g hg N hstop
  have heta:=stopped_eta_quadratic A P M hPs hPi hM r H L c hL hH hc hprior N hstop η
  have heta' : η ⬝ᵥ(M⁻¹*ᵥη)≤c⁻¹*(coordinateSquare η/(L+Real.log (1+(N:ℝ)/H))) :=
    heta.trans_eq (by ring)
  have hlam : 0≤referenceLeverage A P r H ρ N:=
    actual_reference_leverage_nonnegative A P hA hPs hPi r H ρ hHp hρ.le N
  have hsq : 0≤coordinateSquare η:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  exact ⟨leverage_from_three_components M hM φ (coordinateVector (ns,nw))
    (∑j∈Finset.range (N+1),g (N-j) • r j) η
    (2*((c+C)/c^2)*Cn) (c⁻¹*Cr^2/(1-ρ)) c⁻¹
    (v^2/(L+(N:ℝ))) (referenceLeverage A P r H ρ N)
    (coordinateSquare η/(L+Real.log (1+(N:ℝ)/H)))
    (by positivity) (by positivity) (by positivity) (by positivity) hlam
    (div_nonneg hsq (add_nonneg hLp.le hell)) hφ hnoise' hreference heta',hh.2.2⟩

end GramCov.LocalEnergy
