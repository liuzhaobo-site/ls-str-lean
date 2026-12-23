import Paper.BootstrapUpdate
import Paper.LocalEnergyLimits

set_option autoImplicit false
open Real Matrix Polynomial Filter Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators Topology
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking

theorem source_closed_increment_energies (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Paper002.ClosedState p q) (hI : s₀.1.2.PosDef) (r w v : ℕ→ℝ) (T : ℕ)
    (hgain : ∀j<T-1,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w j)≠0) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let A0:=Γᵀ*s₀.1.2*Γ
    let K:=actualGain A0 (fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j)
    let e:=fun j=>canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij
    let ε:=Paper002.closedResidual p q truth s₀ r w
    (∑j∈Finset.range (T-1),coordinateSquare (coordinateVector (e (j+1)-e j)))≤
      2*(∑j∈Finset.range (T-1),coordinateSquare (K j)*(ε j)^2)+
      2*(∑j∈Finset.range (T-1),coordinateSquare (K j)*(w j)^2) ∧
    (∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j)*ᵥcoordinateVector (e (j+1)-e j))*(v j)^2)≤
      2*(∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j)*ᵥK j)*(ε j)^2*(v j)^2)+
      2*(∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j)*ᵥK j)*(w j)^2*(v j)^2) := by
  dsimp only
  have hp (j : ℕ) (hj : j<T-1):=split_increment_energies
    (coordinateScaling (canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij)) _ _ _ _
    (source_closed_increment_split p q m k truth Ac Bc S W hbij s₀ hI r w j (hgain j hj))
  constructor
  · have hh:=Finset.sum_le_sum (fun j (hj : j∈Finset.range (T-1))=>(hp j (Finset.mem_range.mp hj)).1)
    simpa only [mul_add,Finset.sum_add_distrib,Finset.mul_sum] using hh
  · have hh:=Finset.sum_le_sum (fun j (hj : j∈Finset.range (T-1))=>
      mul_le_mul_of_nonneg_right (hp j (Finset.mem_range.mp hj)).2 (sq_nonneg (v j)))
    simpa only [mul_add,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc] using hh

theorem ordinary_loss_remainder_zero {ι : Type*} (l : Filter ι) (L D : ι→ℝ)
    (γ E B : ℝ) (hL : Tendsto L l atTop)
    (hD : Tendsto (fun i=>D i/L i) l (𝓝 0)) (hγ : γ<1) :
    Tendsto (fun i=>(E+B*(D i+1)*(L i)^(γ-1))/L i) l (𝓝 0) := by
  have hi : Tendsto (fun i=>1/L i) l (𝓝 0):=by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp hL
  have hw:=normalized_weighted_loss_zero l L D γ hL hD hγ
  have hh:=(hi.const_mul E).add (hw.const_mul B)
  have he : (fun i=>(E+B*(D i+1)*(L i)^(γ-1))/L i)=
      (fun i=>E*(1/L i)+B*((D i+1)*(L i)^(γ-1)/L i)):=by funext i;ring
  rw [he]
  simpa only [mul_zero,zero_add] using hh

theorem ordinary_increment_budget_zero {ι : Type*} (l : Filter ι) (L D St Un : ι→ℝ)
    (γ Cε E B d b : ℝ) (hL : Tendsto L l atTop)
    (hD : Tendsto (fun i=>D i/L i) l (𝓝 0)) (hγ : γ<1)
    (hSt : Tendsto (fun i=>St i/L i) l (𝓝 0)) (hUn : Tendsto Un l (𝓝 0)) :
    Tendsto (fun i=>2*(Cε*(E+B*(D i+1)*(L i)^(γ-1))*d/L i+b*St i/L i+Un i))
      l (𝓝 0) := by
  have ho:=ordinary_loss_remainder_zero l L D γ E B hL hD hγ
  have hh:=(((ho.const_mul (Cε*d)).add (hSt.const_mul b)).add hUn).const_mul 2
  have he : (fun i=>2*(Cε*(E+B*(D i+1)*(L i)^(γ-1))*d/L i+b*St i/L i+Un i))=
      (fun i=>2*((Cε*d)*((E+B*(D i+1)*(L i)^(γ-1))/L i)+b*(St i/L i)+Un i)):=by
    funext i
    ring
  rw [he]
  simpa only [mul_zero,zero_add] using hh

theorem uniform_leverage_budget_zero {ι : Type*} (l : Filter ι) (L St : ι→ℝ)
    (γ C A B : ℝ) (hL : Tendsto L l atTop) (hγ : γ<1)
    (hSt : Tendsto (fun i=>St i/L i) l (𝓝 0)) :
    Tendsto (fun i=>C*(A*(L i)^(γ-1)+B/L i+St i/L i)) l (𝓝 0) := by
  have hi : Tendsto (fun i=>1/L i) l (𝓝 0):=by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp hL
  have hh:=(((local_decay_scale_zero l L γ hL hγ).const_mul A).add (hi.const_mul B)).add hSt
  simpa only [mul_zero,zero_add,mul_one_div] using hh.const_mul C

end GramCov.LocalEnergy
