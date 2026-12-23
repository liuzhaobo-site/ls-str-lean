import Paper.SourceUniformLeverage
import Paper.LocalIncrementEnergy
import Paper.SourceWeightedLoss
import Paper.SourceRegressorError
import Paper.LocalEnergyClosure
import Paper.StoppedNoiseConsequences
import Paper.SourceEnergyAbsorption

set_option autoImplicit false
set_option maxHeartbeats 6000000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative GramCov.GrowthState
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking Paper002.Moment.BurstWindow

theorem source_all_local_bounds (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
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
    ∃δ Cε E ρ Cn Cr Br Cd : ℝ,
      0<δ ∧ 0≤Cε ∧ 0≤E ∧ 0<ρ ∧ ρ<1 ∧ 0≤Cn ∧ 0≤Cr ∧ 0≤Br ∧ 0≤Cd ∧
      ∀(s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (N b : ℕ)
        (L H D0 C c Aenv γ ν δtest σ Reta : ℝ),
      let run:=Paper002.closedRun p q truth s₀ r w
      let e:=fun j=>canonicalError p q m k truth (run j).1.1 Ac Bc S W hbij
      let A0:=Γᵀ*s₀.1.2*Γ
      let M:=fun j=>Γᵀ*(run j).1.2*Γ
      let φ:=fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j
      let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
      let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
      let V:=fun j=>coordinateVector (e j) ⬝ᵥ(M j*ᵥcoordinateVector (e j))
      let hh:=fun j=>Paper002.leverage (Paper002.information A0 φ j) (φ j)
      let K:=actualGain A0 φ
      let eps:=Paper002.closedResidual p q truth s₀ r w
      let eta:=fun j=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth s₀ r w j-
        Paper002.closedPhi p q (fixedStateRun p q truth (run j).1.1 r w j) (r j))
      let psi:=fun j=>coordinateSquare (eta j)
      let drow:=fun j=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth s₀ r w j-
        Paper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)-
        Paper002.closedPhi p q (fixedStateRun p q truth truth 0 w j) 0)
      let vv:=fun j=>∑i∈Finset.range j,σ^(j-(i+1))*|w i|
      let g:=fun j=>coordinateSquare (coordinateScaling (e j)*ᵥK j)
      let keep:=sourceAdmissible (fun j (_ : Unit)=>e j)
        (fun j _=>Paper002.closedGain p q (run j)) (fun j _=>referenceEnvelope A0 P rr H j)
        (fun j _=>M j) (fun _=>D0) (fun _=>H) δtest c C
      let fW:=fun j=>retainedGainWeight (fun (_ : Unit)=>L) γ (fun j _=>psi j) (fun j _=>g j) keep j ()*(w j)^2
      let B:=((C/c)*Aenv*(D0+1)*(1+1/(1-γ)))*L^(γ-1)
      let Rloss:=((c+C)/c^2)*Aenv*C*(D0+1)*(1+1/((1-γ)/2))*
        (1+(2:ℝ)^((1-γ)/2)*(1-γ)*(1+1/((1-γ)-(1-γ)/2)))*L^(γ-1)
      let Hsup:=(3*(2*((c+C)/c^2)*Cn+c⁻¹*Cr^2/(1-ρ)+c⁻¹))*
        (Aenv*L^(γ-1)+(Br/(1-ρ))/L+Reta/L)
      let Iupper:=2*(Cε*(E+B)*((m+(k+1):ℕ):ℝ)/L+Cε*E*((m+(k+1):ℕ):ℝ)/L*Reta+ν)
      let Wupper:=2*(Rloss+Aenv*ν)
      s₀.1.2.PosDef→1≤L→L≤H→0≤D0→D0≤L→0≤C→0<c→0≤Aenv→γ<1→ρ≤σ→
      ‖WithLp.toLp 2 (physicalHistory p q s₀)‖^2≤D0→
      (∀j,|r j|≤Y)→(∀x : Vec (m+(k+1)),L*coordinateSquare x≤x ⬝ᵥ(A0*ᵥx))→
      (∀j<N,‖e j‖≤min δ δtest)→(∀j<N,Paper002.closedGain p q (run j)≠0)→
      (∀j<N,∀x : Vec (m+(k+1)),c*(x ⬝ᵥ(referenceEnvelope A0 P rr H j*ᵥx))≤x ⬝ᵥ(M j*ᵥx))→
      (∀T≤N,V T+(∑j∈Finset.range T,(eps j)^2/(1+hh j))≤C*(D0+Real.log (1+(T:ℝ)/H)))→
      (∀j<N,(vv j)^2≤Aenv*(L+(j:ℝ))^γ)→(∀j<N,(vv (j+b))^2≤Aenv*(L+(j:ℝ))^γ)→
      (∑j∈Finset.range N,psi j)≤Reta→Reta≤L→
      (∀Nu : ℕ,(∑j∈Finset.range Nu,coordinateSquare (w j • K j))≤ν)→
      Summable fW→(∑'j,fW j)≤ν→Hsup≤1→
      (∀T≤N,
        V T+(∑j∈Finset.range T,(eps j)^2)≤2*C*(D0+Real.log (1+(T:ℝ)/H)) ∧
        (∑j∈Finset.range T,coordinateSquare (drow j))≤Cd*(1+2*C)*(D0+Real.log (1+(T:ℝ)/H)) ∧
        (∑j∈Finset.range T,psi j)≤Reta ∧
        (∑j∈Finset.range (T-1),coordinateSquare (coordinateVector (e (j+1)-e j)))≤Iupper ∧
        (∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j)*ᵥcoordinateVector (e (j+1)-e j))*(vv (j+b))^2)≤Wupper) ∧
      (∀j<N,‖(e j).1‖^2≤C*(D0+Real.log (1+(j:ℝ)/H))/(c*(L+(j:ℝ))) ∧ hh j≤Hsup) := by
  dsimp only
  let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  have hBfn : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0:=by
    intro z hz
    have hb:=hmin z hz
    rw [←hmodelB,input_polynomial_ofFn] at hb
    exact hb
  have hb : truth (Fin.natAdd p 0)≠0:=by
    have hz:=hBfn 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero,trueInputCoefficients] using hz
  obtain ⟨Cd,hCd,hdrow⟩:=source_closed_projected_error_energy p q (m+(k+1)) truth hBfn hb Γ
  obtain ⟨δe,Cε,ρe,hδe,hδe1,hCε,hρe,hρe1,hlossgain⟩:=source_actual_gain_loss p q m k truth D Ac Bc
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW Y hY
  obtain ⟨δu,Cn,Cr,ρu,Br,hδu,hCn,hCr,hρu,hρu1,hBr,huniform⟩:=source_closed_uniform_leverage p q m k truth D Ac Bc
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW Y hY
  let δ:=min δe δu
  let ρ:=max ρe ρu
  have hρ : 0<ρ:=hρe.trans_le (le_max_left _ _)
  have hρ1 : ρ<1:=max_lt hρe1 hρu1
  refine ⟨δ,Cε,δe^2,ρ,Cn,Cr,Br,Cd,lt_min hδe hδu,hCε,sq_nonneg _,hρ,hρ1,hCn,hCr,hBr,hCd,?_⟩
  intro s₀ r w N b L H D0 C c Aenv γ ν δtest σ Reta hI hL hH hD0 hDL hC hc hAe hγ hρσ hhist hr hprior
    hsmall hgain hcompare hweighted henv henvb hS hSL hUn hsW hWt hHsup
  let run:=Paper002.closedRun p q truth s₀ r w
  let e:=fun j=>canonicalError p q m k truth (run j).1.1 Ac Bc S W hbij
  let A0:=Γᵀ*s₀.1.2*Γ
  let M:=fun j=>Γᵀ*(run j).1.2*Γ
  let φ:=fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j
  let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
  let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
  let V:=fun j=>coordinateVector (e j) ⬝ᵥ(M j*ᵥcoordinateVector (e j))
  let hh:=fun j=>Paper002.leverage (Paper002.information A0 φ j) (φ j)
  let K:=actualGain A0 φ
  let eps:=Paper002.closedResidual p q truth s₀ r w
  let eta:=fun j=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth s₀ r w j-
    Paper002.closedPhi p q (fixedStateRun p q truth (run j).1.1 r w j) (r j))
  let psi:=fun j=>coordinateSquare (eta j)
  let vv:=fun j=>∑i∈Finset.range j,σ^(j-(i+1))*|w i|
  let g:=fun j=>coordinateSquare (coordinateScaling (e j)*ᵥK j)
  let keep:=sourceAdmissible (fun j (_ : Unit)=>e j)
    (fun j _=>Paper002.closedGain p q (run j)) (fun j _=>referenceEnvelope A0 P rr H j)
    (fun j _=>M j) (fun _=>D0) (fun _=>H) δtest c C
  let fW:=fun j=>retainedGainWeight (fun (_ : Unit)=>L) γ (fun j _=>psi j) (fun j _=>g j) keep j ()*(w j)^2
  let B:=((C/c)*Aenv*(D0+1)*(1+1/(1-γ)))*L^(γ-1)
  let Rloss:=((c+C)/c^2)*Aenv*C*(D0+1)*(1+1/((1-γ)/2))*
    (1+(2:ℝ)^((1-γ)/2)*(1-γ)*(1+1/((1-γ)-(1-γ)/2)))*L^(γ-1)
  let Cu:=3*(2*((c+C)/c^2)*Cn+c⁻¹*Cr^2/(1-ρ)+c⁻¹)
  let Hsup:=Cu*(Aenv*L^(γ-1)+(Br/(1-ρ))/L+Reta/L)
  let Iupper:=2*(Cε*(δe^2+B)*((m+(k+1):ℕ):ℝ)/L+Cε*δe^2*((m+(k+1):ℕ):ℝ)/L*Reta+ν)
  let Wupper:=2*(Rloss+Aenv*ν)
  have hLp : 0<L:=zero_lt_one.trans_le hL
  have hHp : 0<H:=hLp.trans_le hH
  have hMpos (j : ℕ) : (M j).PosDef:=source_closed_coordinate_positive p q m k truth Ac Bc S W hbij s₀ hI r w j
  have hV (j : ℕ) : 0≤V j:=by simpa only [star_trivial] using (hMpos j).posSemidef.2 (coordinateVector (e j))
  have hhpos (j : ℕ) : 0≤hh j:=Paper002.leverage_nonnegative _ _
    (Paper002.information_positive_all A0 φ (rectangular_congruence_positive Γ s₀.1.2 hI
      (source_coordinate_bijective p q m k Ac Bc S W hbij).1) j)
  have hpsi (j : ℕ) : 0≤psi j:=Finset.sum_nonneg (fun i hi=>sq_nonneg _)
  have hSt (T : ℕ) (hTN : T≤N) : (∑j∈Finset.range T,psi j)≤Reta:=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hTN) (fun j hj hjN=>hpsi j)).trans hS
  have hReta : 0≤Reta:=(Finset.sum_nonneg (fun j hj=>hpsi j)).trans hS
  have hE (j : ℕ) (hj : j≤N) : V j≤C*(D0+Real.log (1+(j:ℝ)/H)):=by
    have hl : 0≤∑i∈Finset.range j,(eps i)^2/(1+hh i):=Finset.sum_nonneg (fun i hi=>div_nonneg (sq_nonneg _) (by linarith [hhpos i]))
    linarith only [hweighted j hj,hl]
  have hLoss (j : ℕ) (hj : j≤N) : (∑i∈Finset.range j,(eps i)^2/(1+hh i))≤C*(D0+Real.log (1+(j:ℝ)/H)):=by
    linarith only [hweighted j hj,hV j]
  have heE (j : ℕ) (hj : j<N) : ‖e j‖≤δe:=
    (hsmall j hj).trans ((min_le_left δ δtest).trans (min_le_left _ _))
  have heU (j : ℕ) (hj : j<N) : ‖e j‖≤δu:=
    (hsmall j hj).trans ((min_le_left δ δtest).trans (min_le_right _ _))
  have henvE (j : ℕ) (hj : j<N) :
      (∑i∈Finset.range j,ρe^(j-(i+1))*|w i|)^2≤Aenv*(L+(j:ℝ))^γ:=
    (finite_noise_envelope_square_monotone ρe σ hρe.le ((le_max_left _ _).trans hρσ) w j).trans (henv j hj)
  have henvU (j : ℕ) (hj : j<N) :
      (∑i∈Finset.range j,ρu^(j-(i+1))*|w i|)^2≤Aenv*(L+(j:ℝ))^γ:=
    (finite_noise_envelope_square_monotone ρu σ hρu.le ((le_max_right _ _).trans hρσ) w j).trans (henv j hj)
  have hsu:=huniform s₀ r w N c C L H D0 Aenv γ hI hc hC hL hH hDL hAe hγ hr hprior heU hgain hcompare
    (fun j hj=>hE j (by omega)) henvU
  have hcu : 0≤Cu:=by dsimp only [Cu];have hd:=sub_pos.mpr hρ1;positivity
  have hru : Cr^2/(1-ρu)≤Cr^2/(1-ρ):=div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr hρ1)
    (by have hh:=le_max_right ρe ρu;dsimp only [ρ] at *;linarith)
  have hbr : Br/(1-ρu)≤Br/(1-ρ):=div_le_div_of_nonneg_left hBr (sub_pos.mpr hρ1)
    (by have hh:=le_max_right ρe ρu;dsimp only [ρ] at *;linarith)
  have hco : 3*(2*((c+C)/c^2)*Cn+c⁻¹*Cr^2/(1-ρu)+c⁻¹)≤Cu:=by
    have hi : 0≤c⁻¹:=inv_nonneg.mpr hc.le
    have hm:=mul_le_mul_of_nonneg_left hru hi
    have hf : c⁻¹*Cr^2/(1-ρu)≤c⁻¹*Cr^2/(1-ρ):=by simpa only [mul_div_assoc] using hm
    dsimp only [Cu]
    nlinarith only [hf]
  have hUbound (j : ℕ) (hj : j<N) : hh j≤Hsup:=by
    have hu:=hsu j hj
    have hin : 0≤Aenv*L^(γ-1)+(Br/(1-ρu))/L+(∑i∈Finset.range N,psi i)/L:=by
      have hd:=sub_pos.mpr hρu1
      have hnS : 0≤∑i∈Finset.range N,psi i:=Finset.sum_nonneg (fun i hi=>hpsi i)
      exact add_nonneg (add_nonneg (mul_nonneg hAe (Real.rpow_nonneg hLp.le _))
        (div_nonneg (div_nonneg hBr hd.le) hLp.le)) (div_nonneg hnS hLp.le)
    have ho : Aenv*L^(γ-1)+(Br/(1-ρu))/L+(∑i∈Finset.range N,psi i)/L≤
        Aenv*L^(γ-1)+(Br/(1-ρ))/L+Reta/L:=by
      have hbrL:=div_le_div_of_nonneg_right hbr hLp.le
      have hSL:=div_le_div_of_nonneg_right hS hLp.le
      linarith only [hbrL,hSL]
    exact hu.trans ((mul_le_mul_of_nonneg_right hco hin).trans (mul_le_mul_of_nonneg_left ho hcu))
  constructor
  · intro T hTN
    have htotal:=weighted_total_unweighted_bound eps hh T (V T) C (D0+Real.log (1+(T:ℝ)/H)) (hV T)
      (fun j hj=>⟨hhpos j,(hUbound j (by omega)).trans hHsup⟩) (hweighted T hTN)
    have hdT:=hdrow s₀ r w T
    have hdclock : ‖WithLp.toLp 2 (physicalHistory p q s₀)‖^2≤D0+Real.log (1+(T:ℝ)/H):=
      hhist.trans (le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hHp.le))))
    have hdraw : (∑j∈Finset.range T,coordinateSquare (Γᵀ*ᵥ(Paper002.closedTrajectory p q truth s₀ r w j-
        Paper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)-Paper002.closedPhi p q (fixedStateRun p q truth truth 0 w j) 0)))≤
        Cd*(1+2*C)*(D0+Real.log (1+(T:ℝ)/H)):=by
      have hterms : ‖WithLp.toLp 2 (physicalHistory p q s₀)‖^2+(∑j∈Finset.range T,(eps j)^2)≤
          (1+2*C)*(D0+Real.log (1+(T:ℝ)/H)):=by linarith only [hdclock,htotal,hV T]
      exact hdT.trans ((mul_le_mul_of_nonneg_left hterms hCd).trans_eq (by ring))
    have hgloss:=hlossgain s₀ r w T L H D0 C c Aenv γ hI hL hH hD0 hDL hC hc hAe hγ hr hprior
      (fun j hj=>heE j (by omega)) (fun j hj=>hgain j (by omega)) (fun j hj=>hE j (by omega))
      (fun j hj=>hcompare j (by omega)) (fun j hj=>henvE j (by omega))
    have hglossR : (∑j∈Finset.range (T-1),coordinateSquare (K j)*(eps j)^2)≤
        Cε*(δe^2+B)*((m+(k+1):ℕ):ℝ)/L+Cε*δe^2*((m+(k+1):ℕ):ℝ)/L*Reta := by
      exact hgloss.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hSt T hTN)
        (by positivity : 0≤Cε*δe^2*((m+(k+1):ℕ):ℝ)/L)) _)
    have hUnT : (∑j∈Finset.range (T-1),coordinateSquare (K j)*(w j)^2)≤ν:=by
      simpa only [actual_gain_noise_square] using hUn (T-1)
    have hWnoiseT : (∑j∈Finset.range (T-1),g j*(w j)^2*(vv (j+b))^2)≤Aenv*ν:=by
      have hbound:=retained_noise_prefix_bound (fun (_ : Unit)=>L) γ (fun j _=>psi j) (fun j _=>g j)
        (fun j _=>w j) (fun j _=>vv (j+b)) keep Aenv (T-1) () hAe (zero_le_one.trans hL)
        (fun j=>Finset.sum_nonneg (fun i hi=>sq_nonneg _))
        (fun j hj=>⟨(hsmall j (by omega)).trans (min_le_right _ _),hgain j (by omega),hcompare j (by omega),hE j (by omega)⟩)
        (fun j hj=>(Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : j+1≤N)) (fun i hi hiN=>hpsi i)).trans (hS.trans hSL))
        (fun j hj=>henvb j (by omega)) hsW
      exact hbound.trans (mul_le_mul_of_nonneg_left hWt hAe)
    have hwloss:=source_actual_weighted_gain_loss p q m k truth Ac Bc S W hbij s₀ hI r w T b
      L H D0 C C c Aenv σ γ hL hH hD0 hDL hC hC hc hAe hγ hprior
      (fun j hj=>hE j (by omega)) (fun j hj=>hcompare j (by omega))
      (fun j hj=>henvb j (by omega)) (fun j hj=>hLoss j (by omega))
    have hinc:=source_closed_increment_energies p q m k truth Ac Bc S W hbij s₀ hI r w (fun j=>vv (j+b)) T
      (fun j hj=>hgain j (by omega))
    refine ⟨htotal,hdraw,hSt T hTN,?_,?_⟩
    · exact hinc.1.trans (by linarith only [hglossR,hUnT])
    · exact hinc.2.trans (by linarith only [hwloss,hWnoiseT])
  · intro j hj
    have hg:=actual_stopped_block_gain m (k+1) A0 (M j) (hMpos j) rr j (e j) (φ j) c C L H D0
      hc hC hLp hH hDL hprior (hcompare j hj) (hE j (by omega))
    exact ⟨hg.1,hUbound j hj⟩

end GramCov.LocalEnergy
