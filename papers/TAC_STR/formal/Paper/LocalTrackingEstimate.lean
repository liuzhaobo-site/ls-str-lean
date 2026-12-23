import Paper.FrozenHistoryVariation
import Paper.ParameterMetric
import Paper.TrackingEnergy

set_option autoImplicit false
set_option maxHeartbeats 2400000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative GramCov.GrowthState
open scoped BigOperators
namespace GramCov.FrozenTracking
open Paper002.Moment.BurstWindow

theorem actual_local_regressor_tracking_energy (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hAtruth : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hBtruth : impulseInputPolynomial p q truth=D*Bc)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (Y : ℝ) (hY : 0≤Y) :
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧
      ∀(e : ℕ → Coordinates m (k+1)) (h₀ : FiniteHistory p q) (r w : ℕ→ℝ) (T : ℕ),
      (∀j,|r j|≤Y)→(∀j<T,‖e j‖≤δ)→
      (∀j<T,perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W (e j)) (Fin.natAdd p 0)≠0)→
      let θ:=fun j=>perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W (e j));
      let η:=fun j=>finitePhi p q (θ j) (historyRun p q truth θ h₀ r w j) (r j)-
        finitePhi p q (θ j) (frozenHistory p q truth (θ j) r w j) (r j);
      (∑ j ∈ Finset.range T,coordinateSquare (η j))≤C*(‖WithLp.toLp 2 (historyVector p q h₀)‖^2+
        (∑ j ∈ Finset.range (T-1),‖e (j+1)-e j‖^2)+
        ∑ j ∈ Finset.range (T-1),(‖(e (j+1)-e j).1‖^2+‖(e j).1‖^2*‖(e (j+1)-e j).2‖^2)*
          (noiseEnvelope ρ (fun j=>w (j-1)) j)^2) := by
  have hmodel : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0 := by
    intro z hz
    have hh:=hmin z hz
    rw [←hBtruth,input_polynomial_ofFn] at hh
    exact hh
  obtain ⟨M,δc,ρc,hM,hδc,hρc,hρc1,hcon⟩:=actual_history_common_contraction p q truth hmodel
  let hM0 : 0≤M:=zero_le_one.trans hM
  let Sh:=historySeminorm p q truth hmodel M hM0
  obtain ⟨Cs,hCs,hSh⟩:=finite_history_seminorm_bound p q Sh
  obtain ⟨δv,Cv,ρ,hδv,hCv,hρ,hρ1,hvar⟩:=actual_history_variation p q m k truth D Ac Bc
    hAtruth hBtruth hAc hA hB hsize hTrueA hTrueB hmin S hS W
  let δ:=min δv (δc/(1+‖parameterErrorEmbedding p q m k Ac Bc S W‖))
  let Cb:=4*(Cs*Cv)^2
  let a:=Cs^2/(1-ρc)
  let b:=Cb*Y^2/(1-ρc)^2
  let c:=Cb/(1-ρc)^2
  let Csum:=a+b+c+1
  let G:=((2:ℝ)^p)^2*(1+ρc^2)
  have hd : 0<1-ρc:=sub_pos.mpr hρc1
  have hCb : 0≤Cb:=by dsimp only [Cb];positivity
  have ha : 0≤a:=div_nonneg (sq_nonneg _) hd.le
  have hb : 0≤b:=div_nonneg (mul_nonneg hCb (sq_nonneg _)) (sq_nonneg _)
  have hc : 0≤c:=div_nonneg hCb (sq_nonneg _)
  have hCsum : 0≤Csum:=by dsimp only [Csum];linarith
  have hG : 0≤G:=by dsimp only [G];positivity
  refine ⟨δ,G*Csum,ρ,lt_min hδv (div_pos hδc (by positivity)),mul_nonneg hG hCsum,hρ,hρ1,?_⟩
  intro e h₀ r w T hr he hgain
  dsimp only
  let θ:=fun j=>perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W (e j))
  let du:=fun j : ℕ=>‖e (j+1)-e j‖^2
  let dj:=fun j : ℕ=>(‖(e (j+1)-e j).1‖^2+‖(e j).1‖^2*‖(e (j+1)-e j).2‖^2)*
    (noiseEnvelope ρ (fun j=>w (j-1)) j)^2
  have hec (j : ℕ) (hj : j<T) : ‖WithLp.toLp 2 (θ j-truth)‖≤δc :=
    parameter_error_ball p q m k truth Ac Bc S W (e j) δc ((he j hj).trans (min_le_right _ _))
  have hct (j : ℕ) (hj : j<T) (h : FiniteHistory p q) :
      Sh (finiteHistoryStep p q truth (θ j) h 0 0)≤ρc*Sh h :=
    hcon hM0 (θ j) (hgain j hj) (hec j hj) h
  have hs:=tracking_energy_of_contraction p q truth Sh θ h₀ r w ρc hρc hρc1 T
    (fun j hj=>hct j (by omega))
  have hv (j : ℕ) (hj : j<T-1) : (Sh (frozenChange p q truth θ r w j))^2≤Cb*(Y^2*du j+dj j) := by
    have hlocal (i : ℕ) (hi : i<T) : ‖e i‖≤δv:=(he i hi).trans (min_le_left _ _)
    have hh:=hvar (e j) (e (j+1)) (hlocal j (by omega)) (hlocal (j+1) (by omega))
      (hgain j (by omega)) (hgain (j+1) (by omega)) r w Y hY hr j
    have hh':‖WithLp.toLp 2 (historyVector p q (frozenHistory p q truth (θ j) r w (j+1)))-
        WithLp.toLp 2 (historyVector p q (frozenHistory p q truth (θ (j+1)) r w (j+1)))‖≤
      Cv*(Y*‖e (j+1)-e j‖+(‖(e (j+1)-e j).1‖+‖(e j).1‖*‖(e (j+1)-e j).2‖)*noiseEnvelope ρ (fun j=>w (j-1)) j) := by
      rw [norm_sub_rev]
      exact hh
    exact history_variation_energy_step p q m (k+1) Sh Cs Cv Y _ hCs hCv hSh
      (e j) (e (j+1)) _ _ hh'
  have hvs : (∑ j ∈ Finset.range (T-1),(Sh (frozenChange p q truth θ r w j))^2)≤
      Cb*(Y^2*(∑ j ∈ Finset.range (T-1),du j)+∑ j ∈ Finset.range (T-1),dj j) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (T-1),Cb*(Y^2*du j+dj j):=
        Finset.sum_le_sum (fun j hj=>hv j (Finset.mem_range.mp hj))
      _ = _ := by rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
  have hi : (Sh h₀)^2≤Cs^2*‖WithLp.toLp 2 (historyVector p q h₀)‖^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (apply_nonneg Sh _) (hSh h₀) 2
  have ht : (∑ j ∈ Finset.range T,(Sh (trackingError p q truth θ h₀ r w j))^2)≤
      a*‖WithLp.toLp 2 (historyVector p q h₀)‖^2+b*(∑ j ∈ Finset.range (T-1),du j)+c*(∑ j ∈ Finset.range (T-1),dj j) := by
    apply hs.trans
    calc
      _ ≤ (Cs^2*‖WithLp.toLp 2 (historyVector p q h₀)‖^2)/(1-ρc)+
          (Cb*(Y^2*(∑ j ∈ Finset.range (T-1),du j)+∑ j ∈ Finset.range (T-1),dj j))/(1-ρc)^2 :=
        add_le_add (div_le_div_of_nonneg_right hi hd.le) (div_le_div_of_nonneg_right hvs (sq_nonneg _))
      _ = _ := by dsimp only [a,b,c];ring
  have hdun : 0≤∑ j ∈ Finset.range (T-1),du j:=Finset.sum_nonneg (fun j _=>sq_nonneg _)
  have hdjn : 0≤∑ j ∈ Finset.range (T-1),dj j:=Finset.sum_nonneg (fun j _=>
    mul_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _))
  have hf : (∑ j ∈ Finset.range T,(Sh (trackingError p q truth θ h₀ r w j))^2)≤
      Csum*(‖WithLp.toLp 2 (historyVector p q h₀)‖^2+(∑ j ∈ Finset.range (T-1),du j)+∑ j ∈ Finset.range (T-1),dj j) := by
    apply ht.trans
    have h1:=mul_le_mul_of_nonneg_right (show a≤Csum by dsimp only [Csum];linarith) (sq_nonneg ‖WithLp.toLp 2 (historyVector p q h₀)‖)
    have h2:=mul_le_mul_of_nonneg_right (show b≤Csum by dsimp only [Csum];linarith) hdun
    have h3:=mul_le_mul_of_nonneg_right (show c≤Csum by dsimp only [Csum];linarith) hdjn
    nlinarith only [h1,h2,h3]
  have hreg : (∑ j ∈ Finset.range T,coordinateSquare
      (finitePhi p q (θ j) (historyRun p q truth θ h₀ r w j) (r j)-
        finitePhi p q (θ j) (frozenHistory p q truth (θ j) r w j) (r j)))≤
      G*(∑ j ∈ Finset.range T,(Sh (trackingError p q truth θ h₀ r w j))^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact regressor_tracking_point_bound p q truth hmodel M hM hM0 ρc hρc.le (θ j)
      (hct j (Finset.mem_range.mp hj)) _ _ (r j)
  exact hreg.trans ((mul_le_mul_of_nonneg_left hf hG).trans_eq (by ring))

end GramCov.FrozenTracking
