import Paper.BurstCrossHomogeneous
import Paper.BurstKernelPower
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.RecordMeasure
open Paper002.Moment.BurstWindow Paper002.Moment.GrowthNoise GramCov.CanonicalNoise

theorem source_burst_noise_state_power (m d : ℕ) (F : GramCov.RLS.Mat m) (c : Vec m)
    (hc : ∀i,Summable (fun j=>|((F^j)*ᵥc) i|))
    (w : ℕ → ℝ) (γ K τ Cξ : ℝ) (hγ : 0≤γ) (hK : 0≤K) (hτ : 0≤τ) (hτ1 : τ≤1)
    (hw : ∀j,(w j)^2≤K*(1+(j:ℝ))^γ) :
    ∃C : ℝ,0<C ∧ ∀n : ℕ,1≤n →
      ‖WithLp.toLp 2 (GramCov.linearNoiseRun F c (fun j (_ : Unit)=>w j) (n+d) ())‖^2+
        Cξ^2*τ^(2*(n+d))≤C*(n:ℝ)^γ := by
  obtain ⟨Cz,hCz,hz⟩:=actual_noise_global_power_bound m F c hc
  let A:=Cz*K+Cξ^2+1
  let D:=(d:ℝ)+2
  let C:=A*D^γ
  have hA : 0<A:=by dsimp [A];positivity
  have hD : 0<D:=by dsimp [D];positivity
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro n hn
  have hnreal : (1:ℝ)≤(n:ℝ):=by exact_mod_cast hn
  have hbase : 1≤(1+((n+d:ℕ):ℝ))^γ:=Real.one_le_rpow (by have hh:=Nat.cast_nonneg (α:=ℝ) (n+d);linarith) hγ
  have hnoise:=hz w γ K hγ hK hw (n+d)
  have ht:=mul_le_mul_of_nonneg_left (pow_le_one₀ hτ hτ1 (n:=2*(n+d))) (sq_nonneg Cξ)
  have hb:=mul_le_mul_of_nonneg_left hbase (sq_nonneg Cξ)
  have hsum : ‖WithLp.toLp 2 (GramCov.linearNoiseRun F c (fun j (_ : Unit)=>w j) (n+d) ())‖^2+
      Cξ^2*τ^(2*(n+d))≤A*(1+((n+d:ℕ):ℝ))^γ:=by
    dsimp only [A]
    nlinarith only [hnoise,ht,hb,hbase]
  have harg : 1+((n+d:ℕ):ℝ)≤D*(n:ℝ):=by
    rw [Nat.cast_add]
    dsimp only [D]
    nlinarith only [hnreal,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sub_nonneg.mpr hnreal)]
  have hp:=Real.rpow_le_rpow (by positivity : 0≤1+((n+d:ℕ):ℝ)) harg hγ
  rw [Real.mul_rpow hD.le (Nat.cast_nonneg n)] at hp
  have hm:=mul_le_mul_of_nonneg_left hp hA.le
  exact hsum.trans (by dsimp only [C];nlinarith only [hm])

-- latex/main.tex:995-1003,1049-1050. The original random moment envelope suffices; no initial moment is taken.
theorem source_original_burst_noise_state_power_ae (m d : ℕ) (A : GramCov.RLS.Mat m) (c : Vec m)
    (hc : ∀i,Summable (fun j=>|((A^j)*ᵥc) i|))
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ) (hw : ∀j,Measurable[F (j+1)] (w j))
    (ν γ τ : ℝ) (hν : 2<ν) (hγ : 2/ν<γ) (hτ : 0≤τ) (hτ1 : τ≤1)
    (Cξ : Ω → ℝ)
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,positiveConditionalMoment (F j) μ
      (fun x=>ENNReal.ofReal (|w j x|^ν)) ω≤ENNReal.ofReal K) :
    ∀ᵐω∂μ,∃C : ℝ,0<C ∧ ∀n : ℕ,1≤n →
      ‖WithLp.toLp 2 (GramCov.linearNoiseRun A c (fun j (_ : Unit)=>w j ω) (n+d) ())‖^2+
        (Cξ ω)^2*τ^(2*(n+d))≤C*(n:ℝ)^γ := by
  have hzero : ∀ᵐω∂μ,∃Y : ℝ,∀j : ℕ,|(0:ℝ)|≤Y:=ae_of_all μ (fun _=>⟨0,by simp⟩)
  have hn:=reference_noise_global_power_bound μ F (fun (_ : ℕ) (_ : Ω)=>(0:ℝ)) w hw ν γ hν hγ hhigh hzero
  have hγ0 : 0≤γ:=(div_nonneg (by norm_num) (by linarith : 0≤ν)).trans hγ.le
  filter_upwards [hn] with ω hω
  obtain ⟨K,hK,hnoise⟩:=hω
  exact source_burst_noise_state_power m d A c hc (fun j=>w j ω) γ K τ (Cξ ω) hγ0 hK.le hτ hτ1
    (fun j=>by simpa only [zero_pow (by norm_num : (2:ℕ)≠0),zero_add] using hnoise j)

end GramCov.RecordMeasure
