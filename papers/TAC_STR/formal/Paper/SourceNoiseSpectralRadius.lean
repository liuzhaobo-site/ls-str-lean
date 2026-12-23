import Paper.SourceCoordinatesFull
import Paper.StableSpectrum
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter Set Paper002
open scoped BigOperators Topology ENNReal NNReal Matrix.Norms.Operator
namespace GramCov.PlantData

-- main.tex:227-234. Actual geometric decay gives strict complex spectral stability, not only impulse summability.
theorem spectral_radius_lt_one_of_powers_zero {d : ℕ} (hd : 0<d)
    (A : Matrix (Fin d) (Fin d) ℂ) (hzero : Tendsto (fun n : ℕ=>A^n) atTop (𝓝 0)) :
    spectralRadius ℂ A<1 := by
  letI : Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  have hn : Tendsto (fun n : ℕ=>‖A^n‖) atTop (𝓝 0):=by simpa only [norm_zero] using hzero.norm
  obtain ⟨n,hnorm,hnpos⟩:=(hn.eventually (eventually_lt_nhds zero_lt_one) |>.and (eventually_gt_atTop 0)).exists
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hnpos.ne'
  have hb:=spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ A k
  have hlt : (‖A^(k+1)‖₊ : ℝ≥0∞)<1:=by
    exact_mod_cast hnorm
  have hr : 0<(1/((k:ℝ)+1):ℝ):=by positivity
  simpa only [nnnorm_one,ENNReal.coe_one,ENNReal.one_rpow,mul_one] using
    hb.trans_lt (by simpa only [Nat.cast_add,Nat.cast_one,nnnorm_one,ENNReal.coe_one,ENNReal.one_rpow,mul_one] using ENNReal.rpow_lt_one hlt hr)

theorem source_canonical_noise_spectralRadius (a : ℕ) (Bc : ℝ[X])
    (hdegree : Bc.natDegree<a+1)
    (hmin : ∀z : ℂ,‖z‖≤1→(Bc.map Complex.ofRealHom).eval z≠0)
    (W : GramCov.RLS.Mat (a+1)) (hW : IsUnit W) :
    let F:=CanonicalNoise.conjugateState (-W) (CanonicalNoise.companionMatrix (Polynomial.toFn (a+1) Bc))
    spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1 := by
  dsimp only
  let F:=CanonicalNoise.conjugateState (-W) (CanonicalNoise.companionMatrix (Polynomial.toFn (a+1) Bc))
  obtain ⟨ρ,hρ,hρ1,hdec⟩:=GramCov.RecordMeasure.source_canonical_homogeneous_decay a Bc hdegree hmin W hW
  have hp (i j : Fin (a+1)) : Tendsto (fun n : ℕ=>(F^n) i j) atTop (𝓝 0):=by
    obtain ⟨C,hC,hb⟩:=hdec (Pi.single j 1)
    have hgeom : Tendsto (fun n : ℕ=>C*ρ^n) atTop (𝓝 0):=by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1)
    apply squeeze_zero_norm _ hgeom
    intro n
    have hh:=(PiLp.norm_apply_le (WithLp.toLp 2 (F^n*ᵥPi.single j 1)) i).trans (hb n)
    simpa only [PiLp.toLp_apply,Matrix.mulVec_single_one,Matrix.col_apply] using hh
  apply spectral_radius_lt_one_of_powers_zero (by omega)
  change Tendsto (fun n : ℕ=>(F.map (algebraMap ℝ ℂ))^n) atTop (𝓝 0)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hh:=Complex.continuous_ofReal.continuousAt.tendsto.comp (hp i j)
  have he (n : ℕ) : (F.map (algebraMap ℝ ℂ))^n=(F^n).map (algebraMap ℝ ℂ):=
    (map_pow (algebraMap ℝ ℂ).mapMatrix F n).symm
  have heq : (fun n : ℕ=>((F.map (algebraMap ℝ ℂ))^n) i j)=(fun n : ℕ=>((F^n) i j : ℂ)):=by
    funext n
    rw [he]
    rfl
  change Tendsto (fun n : ℕ=>((F.map (algebraMap ℝ ℂ))^n) i j) atTop (𝓝 0)
  rw [heq]
  simpa only [Function.comp_def,Complex.ofReal_zero] using hh
end GramCov.PlantData
