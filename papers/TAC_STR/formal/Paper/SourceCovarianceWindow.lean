import Paper.SourceShiftedEnergy

set_option autoImplicit false
set_option maxHeartbeats 8500000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators

/-- The actual lagged varying covariance supplies the original full-horizon strong/weak information, including every fixed initial and lag boundary cost. -/
theorem source_actual_covariance_window (p q m k edge : ℕ) (hedge : p+q-1≤edge) (D Ac Bc : ℝ[X])
    (hD : D≠0) (hDdeg : D.natDegree≤k)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) :
    ∃δ : ℝ,0<δ ∧ ∀U l : ℝ,0≤U→0<l→∃cs cw CE : ℝ,0<cs ∧ 0<cw ∧ 0≤CE ∧
      ∀(e : ℕ→Vec (m+(k+1)))(H E : ℝ)(N : ℕ),1≤H→0≤E→
      let T:=sourceFiniteParameterMap p q m k Ac Bc S W
      let CC:=fun t=>frozenComparisonNoise p q (m+(k+1)) (1+D*Ac) (D*Bc) T (e (t-(p+q-1)))
      let β:=fun t=>WithLp.toLp 2 (fun i : Fin m=>e t (Fin.castAdd (k+1) i))
      let shift:=edge-(p+q-1)
      let R:=CE*(E+(shift:ℝ)*δ^2+U*shift+1)+(cs+cw)*edge
      (∀t<N,‖WithLp.toLp 2 (e t)‖≤δ)→
      (∀M≤N,(∑t∈Finset.range M,‖β t‖^2)≤U*Real.log (1+(M:ℝ)/H)+E)→
      (∀M≤N,l*Real.log (1+(M:ℝ)/H)-E≤∑t∈Finset.range M,‖β t‖^2)→
      ∀(x : Vec m)(y : Vec (k+1)),
        cs*(N:ℝ)*‖WithLp.toLp 2 x‖^2+cw*Real.log (1+(N:ℝ)/H)*‖WithLp.toLp 2 y‖^2-
          R*‖WithLp.toLp 2 (Fin.append x y)‖^2≤
          Fin.append x y ⬝ᵥ((∑t∈Finset.Ico edge N,CC t*(CC t)ᵀ)*ᵥFin.append x y) := by
  obtain ⟨δ,hδ,hgain⟩:=source_actual_covariance_information p q m k D Ac Bc hD hDdeg hAc hA hB hsize S hS W hW
  refine ⟨δ,hδ,?_⟩
  intro U l hU hl
  obtain ⟨cs,cw,CE,hcs,hcw,hCE,hcov⟩:=hgain U l hU hl
  refine ⟨cs,cw,CE,hcs,hcw,hCE,?_⟩
  intro e H E N hH hE
  dsimp only
  let T:=sourceFiniteParameterMap p q m k Ac Bc S W
  let β:=fun t=>WithLp.toLp 2 (fun i : Fin m=>e t (Fin.castAdd (k+1) i))
  let shift:=edge-(p+q-1)
  let E':=E+(shift:ℝ)*δ^2+U*shift
  intro hsmall hupper hlower x y
  let sx:=‖WithLp.toLp 2 x‖^2
  let wy:=‖WithLp.toLp 2 y‖^2
  have hsx : 0≤sx:=sq_nonneg _
  have hwy : 0≤wy:=sq_nonneg _
  have hnorm : ‖WithLp.toLp 2 (Fin.append x y)‖^2=sx+wy:=by
    have hh:=coordinate_vector_square (WithLp.toLp 2 x,WithLp.toLp 2 y)
    rw [coordinate_square_euclidean] at hh
    exact hh
  rw [hnorm]
  have hEp : 0≤E':=by dsimp only [E'];positivity
  have hR : 0≤CE*(E'+1):=mul_nonneg hCE (by positivity)
  by_cases heN : edge≤N
  · let n:=N-edge
    let f:=fun t=>e (shift+t)
    have hbsmall (j : ℕ) (hj : j<N) : ‖β j‖^2≤δ^2:=by
      have hh:=coordinate_vector_square (coordinatesOfVector m (k+1) (e j))
      rw [coordinate_vector_inverse,coordinate_square_euclidean] at hh
      have hfull:=pow_le_pow_left₀ (norm_nonneg _) (hsmall j hj) 2
      have hweak:=sq_nonneg ‖(coordinatesOfVector m (k+1) (e j)).2‖
      change ‖WithLp.toLp 2 (e j)‖^2=‖β j‖^2+_ at hh
      nlinarith only [hh,hfull,hweak]
    have hshift:=shifted_energy_prefix_bounds (fun j=>‖β j‖^2) U l E (δ^2) H shift edge N hU hE
      (sq_nonneg _) hH (Nat.sub_le _ _) heN (fun _=>sq_nonneg _) hbsmall hupper hlower
    have hh:=hcov f H E' n hH hEp
      (fun t ht=>hsmall _ (by dsimp only [f,n,shift] at *;omega))
      (fun M hM=>(hshift.2 M hM).1) (fun M hM=>(hshift.2 M hM).2) x y
    dsimp only at hh
    have hindex (j : ℕ) : shift+j=edge+j-(p+q-1):=by dsimp only [shift];omega
    dsimp only [f] at hh
    simp_rw [hindex] at hh
    rw [Matrix.sum_mulVec,dotProduct_sum] at hh ⊢
    rw [Finset.sum_Ico_eq_sum_range]
    change cs*(N:ℝ)*sx+cw*Real.log (1+(N:ℝ)/H)*wy-
      (CE*(E'+1)+(cs+cw)*(edge:ℝ))*(sx+wy)≤_
    have hlog:=prefix_log_shift n edge H hH
    have hNeq : n+edge=N:=by dsimp only [n];omega
    rw [hNeq] at hlog
    have hlogw:=mul_le_mul_of_nonneg_left hlog (mul_nonneg hcw.le hwy)
    have hNcast : (N:ℝ)=(n:ℝ)+(edge:ℝ):=by exact_mod_cast hNeq.symm
    rw [hNcast] at hlogw ⊢
    have hrem:=mul_nonneg hR hsx
    have hcross1:=mul_nonneg (mul_nonneg hcs.le (Nat.cast_nonneg edge)) hwy
    have hcross2:=mul_nonneg (mul_nonneg hcw.le (Nat.cast_nonneg edge)) hsx
    change cs*(n:ℝ)*sx+cw*Real.log (1+(n:ℝ)/H)*wy-CE*(E'+1)*wy≤_ at hh
    nlinarith only [hh,hlogw,hrem,hcross1,hcross2]
  · have hNedge : (N:ℝ)≤(edge:ℝ):=by exact_mod_cast (by omega : N≤edge)
    have hHp : 0<H:=zero_lt_one.trans_le hH
    have hlog : Real.log (1+(N:ℝ)/H)≤(N:ℝ):=by
      have hh:=Real.log_le_sub_one_of_pos (by positivity : 0<1+(N:ℝ)/H)
      have hd:=div_le_self (Nat.cast_nonneg N : (0:ℝ)≤N) hH
      linarith only [hh,hd]
    have hNstrong:=mul_le_mul_of_nonneg_right hNedge (mul_nonneg hcs.le hsx)
    have hNweak:=mul_le_mul_of_nonneg_right (hlog.trans hNedge) (mul_nonneg hcw.le hwy)
    have hcross1:=mul_nonneg (mul_nonneg hcs.le (Nat.cast_nonneg edge)) hwy
    have hcross2:=mul_nonneg (mul_nonneg hcw.le (Nat.cast_nonneg edge)) hsx
    have hrem:=mul_nonneg hR (add_nonneg hsx hwy)
    rw [Finset.Ico_eq_empty_of_le (by omega : N≤edge),Finset.sum_empty,Matrix.zero_mulVec,dotProduct_zero]
    change cs*(N:ℝ)*sx+cw*Real.log (1+(N:ℝ)/H)*wy-
      (CE*(E'+1)+(cs+cw)*(edge:ℝ))*(sx+wy)≤0
    nlinarith only [hNstrong,hNweak,hcross1,hcross2,hrem]

end GramCov.RecordMeasure
