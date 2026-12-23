import Paper.SourceRegressorEnvelope
import Paper.SourceAnnihilatorCE
import Paper.SourceIncrementCoordinates
set_option autoImplicit false
set_option maxHeartbeats 12000000
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators
namespace GramCov.LocalEnergy
open Paper002.Moment.BurstWindow

theorem source_actual_annihilator_freezing_bound (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q+1)
    (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) (Y : ℝ) (hY : 0≤Y) :
    let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let T:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
    ∃δ ρ : ℝ,0<δ ∧ 0<ρ ∧ ρ<1 ∧ ∀σ : ℝ,ρ≤σ→σ<1→∃Cb : ℝ,0<Cb ∧
      ∀(s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (N : ℕ) (ε L : ℝ),
      let run:=Paper002.closedRun p q truth s₀ r w
      let e:=fun j=>canonicalError p q m k truth (run j).1.1 Ac Bc S W hbij
      let ev:=fun j=>coordinateVector (e j)
      let eta:=fun j=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth s₀ r w j-
        Paper002.closedPhi p q (fixedStateRun p q truth (run j).1.1 r w j) (r j))
      let b:=p+(q+1)-1
      0≤ε→ε≤1→1≤L→(∀j,|r j|≤Y)→
      (∀j<N,‖e j‖≤δ)→(∀j<N,Paper002.closedGain p q (run j)≠0)→
      (∑j∈Finset.range (N-1),coordinateSquare (coordinateVector (e (j+1)-e j)))≤ε→
      (∑j∈Finset.range (N-1),coordinateSquare (coordinateScaling (e j)*ᵥcoordinateVector (e (j+1)-e j))*(sourceNoiseEnvelope σ w (j+b))^2)≤ε*L→
      (∑j∈Finset.range N,coordinateSquare (eta j))≤ε*L→
      (∑a∈Finset.range (N-b),actualJointRemainderEnergy p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T ev
        (actualOutputSignal p q truth s₀ r w) (actualInputSignal p q truth s₀ r w) (natInnovationSignal r) a)≤Cb*ε*L := by
  classical
  dsimp only
  let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let T:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
  obtain ⟨δ,C,ρ,hδ,hC,hρ,hρ1,hEnv⟩:=source_actual_block_regressor_envelopes p q m k truth D Ac Bc
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW
  refine ⟨δ,ρ,hδ,hρ,hρ1,?_⟩
  intro σ hρσ hσ1
  let Ce:=C*(1+Y^2)
  have hCe : 0≤Ce:=mul_nonneg hC (by positivity)
  obtain ⟨K,hK,hRaw⟩:=actual_annihilator_joint_weighted_prefix p (q+1) m (k+1) (1+D*Ac) (D*Bc) hTrueA hTrueB T
    (2*δ) σ Ce (by positivity) (hρ.trans_le hρσ) hσ1.le hCe
  let b:=p+(q+1)-1
  let A:=(b+1:ℕ)*(b:ℝ)
  let B:=((b+1:ℕ):ℝ)*(2+2*(m:ℝ)*(b:ℝ)^2)*(σ^b)⁻¹^2*(b:ℝ)
  let Q:=(b:ℝ)*((b+1:ℕ):ℝ)
  let Kscale:=K*(2*Ce*(b:ℝ))
  let Cb:=Kscale*(A+B+Q)+1
  have hA0 : 0≤A:=by dsimp only [A];positivity
  have hB0 : 0≤B:=by dsimp only [B];positivity
  have hQ0 : 0≤Q:=by dsimp only [Q];positivity
  have hKs : 0≤Kscale:=by dsimp only [Kscale];positivity
  have hCb : 0<Cb:=by dsimp only [Cb];positivity
  refine ⟨Cb,hCb,?_⟩
  intro s₀ r w N ε L
  let run:=Paper002.closedRun p q truth s₀ r w
  let e:=fun j=>canonicalError p q m k truth (run j).1.1 Ac Bc S W hbij
  let ev:=fun j=>coordinateVector (e j)
  let eta:=fun j=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth s₀ r w j-
    Paper002.closedPhi p q (fixedStateRun p q truth (run j).1.1 r w j) (r j))
  intro hε hε1 hL hr he hg hU hJ hEta
  have hUL : (∑j∈Finset.range (N-1),coordinateSquare (coordinateVector (e (j+1)-e j)))≤ε*L:=
    hU.trans (le_mul_of_one_le_right hε hL)
  have hmax (j : ℕ) (hj : j<N-1) : (∑i : Fin (m+(k+1)),(ev (j+1) i-ev j i)^2)≤ε:=by
    have hh:=(Finset.single_le_sum (s:=Finset.range (N-1)) (f:=fun j=>coordinateSquare (coordinateVector (e (j+1)-e j)))
      (fun j hj=>Finset.sum_nonneg (fun i hi=>sq_nonneg _)) (Finset.mem_range.mpr hj)).trans hU
    simpa only [coordinate_vector_sub,coordinateSquare,Pi.sub_apply] using hh
  have hraw:=hRaw N ev eta (actualOutputSignal p q truth s₀ r w) (actualInputSignal p q truth s₀ r w) (natInnovationSignal r) w ε
    (fun a ha=>(coordinate_vector_euclidean_bound m (k+1) (e a)).trans (mul_le_mul_of_nonneg_left (he a (by omega)) (by norm_num)))
    hε hε1 hmax
    (fun j hj=>by simpa only [nat_innovation_signal_ofNat] using source_actual_annihilator_ce p q m k truth D Ac Bc hmodelA hmodelB S W hbij s₀ r w j (hg j hj))
    (fun j hj=>by
      have hh:=(hEnv σ hρσ hσ1 s₀ r w j Y hY hr (he j hj) (hg j hj)).1
      simpa only [T,source_annihilator_actual_coordinate,Ce,sourceNoiseEnvelope,coordinateSquare,eta,Γ,run] using hh)
    (fun j hj=>by
      have hh:=(hEnv σ hρσ hσ1 s₀ r w j Y hY hr (he j hj) (hg j hj)).2
      have hbeta : (∑i : Fin m,(ev j (Fin.castAdd (k+1) i))^2)=‖(e j).1‖^2:=by
        have hh:=coordinate_square_euclidean (WithLp.ofLp (e j).1)
        simpa only [ev,coordinateSquare,coordinateVector,Fin.append_left,WithLp.toLp_ofLp] using hh
      simpa only [T,source_annihilator_actual_coordinate,Ce,sourceNoiseEnvelope,coordinateSquare,hbeta,eta,Γ,run,e] using hh)
  dsimp only at hraw
  have hOrdId (j : ℕ) := (coordinate_increment_block_energies m (k+1) (e j) (e (j+1))).1
  have hWeightId (j : ℕ) := (coordinate_increment_block_energies m (k+1) (e j) (e (j+1))).2
  have hOrd : (∑j∈Finset.range (N-1),((∑i : Fin m,(ev (j+1) (Fin.castAdd (k+1) i)-ev j (Fin.castAdd (k+1) i))^2)+
    (∑i : Fin (k+1),(ev (j+1) (Fin.natAdd m i)-ev j (Fin.natAdd m i))^2)))≤ε*L:=by
    simpa only [ev,hOrdId] using hUL
  have hWeighted : (∑j∈Finset.range (N-1),((∑i : Fin m,(ev (j+1) (Fin.castAdd (k+1) i)-ev j (Fin.castAdd (k+1) i))^2)+
    (∑i : Fin m,(ev j (Fin.castAdd (k+1) i))^2)*(∑i : Fin (k+1),(ev (j+1) (Fin.natAdd m i)-ev j (Fin.natAdd m i))^2))*(sourceNoiseEnvelope σ w (j+b))^2)≤ε*L:=by
    simpa only [ev,b,hWeightId] using hJ
  have hEta0 : 0≤∑j∈Finset.range N,coordinateSquare (eta j):=Finset.sum_nonneg (fun j hj=>Finset.sum_nonneg (fun i hi=>sq_nonneg _))
  have hEtaSmall : ε*(∑j∈Finset.range N,coordinateSquare (eta j))≤ε*L:=by
    exact (mul_le_mul_of_nonneg_right hε1 hEta0).trans (by simpa only [one_mul] using hEta)
  have hcombine:=add_le_add (add_le_add (mul_le_mul_of_nonneg_left hOrd hA0) (mul_le_mul_of_nonneg_left hWeighted hB0))
    (mul_le_mul_of_nonneg_left hEtaSmall hQ0)
  have hFinal:=hraw.trans (mul_le_mul_of_nonneg_left (show _≤(A+B+Q)*(ε*L) from by
    simpa only [A,B,Q,b,coordinateSquare,mul_add,add_mul,mul_assoc,mul_comm,mul_left_comm] using hcombine) hKs)
  change _≤Cb*ε*L
  have hεL : 0≤ε*L:=mul_nonneg hε (le_trans zero_le_one hL)
  have hCbge : Kscale*(A+B+Q)≤Cb:=by dsimp only [Cb];linarith
  exact hFinal.trans (by nlinarith only [mul_le_mul_of_nonneg_right hCbge hεL])

end GramCov.LocalEnergy
