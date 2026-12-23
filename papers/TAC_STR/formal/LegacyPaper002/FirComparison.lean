import LegacyPaper002.FirInformation
import LegacyPaper002.KnownError

set_option autoImplicit false
open Matrix Polynomial Set
namespace Paper002.Moment

noncomputable def knownMajorant {d : ℕ} (H : ℕ → Mat d) (ζ : ℕ → ℝ) (n : ℕ) : Mat d :=
  H n+(ζ n)^2 • (1:Mat d)

theorem scalar_identity_quadratic {d : ℕ} (z : ℝ) (x : Vec d) :
    x ⬝ᵥ((z • (1:Mat d))*ᵥx)=z*coordinateSquare x := by
  simp only [Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul]
  congr 1
  simp only [dotProduct,coordinateSquare,pow_two]

theorem outer_quadratic {d : ℕ} (v x : Vec d) :
    x ⬝ᵥ(Matrix.vecMulVec v v*ᵥx)=(x ⬝ᵥv)^2 := by
  rw [outer_action,dotProduct_smul,dotProduct_comm v x]
  simp only [smul_eq_mul,pow_two]

theorem error_outer_bound {d : ℕ} (e x : Vec d) (z : ℝ)
    (hz : ‖WithLp.toLp 2 e‖ ≤ z) : (x ⬝ᵥe)^2 ≤ z^2*coordinateSquare x := by
  have hz0 : 0 ≤ z := (norm_nonneg _).trans hz
  have h := (dot_product_abs_le_euclidean x e).trans
    (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  have hs := pow_le_pow_left₀ (abs_nonneg (x ⬝ᵥe)) h 2
  rw [sq_abs,mul_pow,←coordinate_square_euclidean x] at hs
  nlinarith

theorem known_majorant_positive {d : ℕ} (H : ℕ → Mat d) (ζ : ℕ → ℝ)
    (hH : ∀ n, (H n).PosSemidef) (n : ℕ) : (knownMajorant H ζ n).PosSemidef :=
  (hH n).add (Matrix.PosSemidef.one.smul (sq_nonneg _))

theorem perturbed_outer_majorant {d : ℕ} (H : Mat d) (hH : H.PosSemidef)
    (f e : Vec d) (W z : ℝ) (hW : 0 ≤ W) (he : ‖WithLp.toLp 2 e‖ ≤ z)
    (hf : ∀ x : Vec d, x ⬝ᵥ(Matrix.vecMulVec f f*ᵥx) ≤ W*(x ⬝ᵥ(H*ᵥx)))
    (x : Vec d) :
    x ⬝ᵥ(Matrix.vecMulVec (f+e) (f+e)*ᵥx) ≤
      (2*(W+1))*(x ⬝ᵥ((H+z^2 • (1:Mat d))*ᵥx)) := by
  have hp : 0 ≤ x ⬝ᵥ(H*ᵥx) := by simpa only [star_trivial] using hH.2 x
  have heq := error_outer_bound e x z he
  have hfq := hf x
  rw [outer_quadratic] at hfq
  rw [outer_quadratic,dotProduct_add,Matrix.add_mulVec,dotProduct_add,scalar_identity_quadratic]
  have hc : 0 ≤ coordinateSquare x := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hwh := mul_nonneg hW (mul_nonneg (sq_nonneg z) hc)
  nlinarith [sq_nonneg (x ⬝ᵥf-x ⬝ᵥe)]

theorem frozen_gram_lower {d : ℕ} (ρ W δ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hW : 0 ≤ W) (hsmall : W*δ^2/(1-ρ) ≤ 1/4)
    (ψ f : ℕ → Vec d) (n : ℕ)
    (hclose : ∀ j < n, ∀ x : Vec d, (x ⬝ᵥ(f j-ψ j))^2 ≤
      W*δ^2*(x ⬝ᵥ(firProfile ρ ψ j*ᵥx))) (x : Vec d) :
    (1/4:ℝ)*(x ⬝ᵥ(regressorGram ψ n*ᵥx)) ≤ x ⬝ᵥ(regressorGram f n*ᵥx) := by
  have hsum := Finset.sum_le_sum (s:=Finset.range n) (fun j hj => by
    have hh := hclose j (Finset.mem_range.mp hj) x
    rw [dotProduct_sub] at hh
    have hsq := sq_nonneg (x ⬝ᵥ(f j)+x ⬝ᵥ(f j-ψ j))
    rw [dotProduct_sub] at hsq
    have : (1/2:ℝ)*(x ⬝ᵥψ j)^2 ≤ (x ⬝ᵥf j)^2+W*δ^2*(x ⬝ᵥ(firProfile ρ ψ j*ᵥx)) := by nlinarith
    exact this)
  have hprof := (fir_known_comparison ρ ψ hρ hρ1 n x).2
  have hu : 0 ≤ x ⬝ᵥ(regressorGram ψ n*ᵥx) := by
    simp only [regressorGram,Matrix.sum_mulVec,dotProduct_sum,outer_quadratic]
    exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hw : 0 ≤ W*δ^2 := mul_nonneg hW (sq_nonneg δ)
  have hscale := mul_le_mul_of_nonneg_left hprof hw
  have hcoeff := mul_le_mul_of_nonneg_right hsmall hu
  simp only [div_eq_mul_inv] at hcoeff
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hsum
  have hgram (v : ℕ → Vec d) : x ⬝ᵥ(regressorGram v n*ᵥx)=∑ j ∈ Finset.range n, (x ⬝ᵥv j)^2 := by
    simp only [regressorGram,Matrix.sum_mulVec,dotProduct_sum,outer_quadratic]
  have hpr : x ⬝ᵥ(profilePrefix ρ ψ n*ᵥx)=∑ j ∈ Finset.range n, x ⬝ᵥ(firProfile ρ ψ j*ᵥx) := by
    simp only [profilePrefix,Matrix.sum_mulVec,dotProduct_sum]
  rw [←hgram ψ,←hgram f,←hpr] at hsum
  simp only [div_eq_mul_inv] at hscale
  nlinarith

theorem actual_information_lower {d : ℕ} (I₀ : Mat d) (ψ f φ : ℕ → Vec d) (ζ : ℕ → ℝ)
    (n : ℕ) (E : ℝ) (hζ : Summable (fun j => (ζ j)^2))
    (hE : (∑' j, (ζ j)^2) ≤ E)
    (hf : ∀ x : Vec d, (1/4:ℝ)*(x ⬝ᵥ(regressorGram ψ n*ᵥx)) ≤ x ⬝ᵥ(regressorGram f n*ᵥx))
    (he : ∀ j < n, ‖WithLp.toLp 2 (φ j-f j)‖ ≤ ζ j) (x : Vec d) :
    x ⬝ᵥ(I₀*ᵥx)+(1/8:ℝ)*(x ⬝ᵥ(regressorGram ψ n*ᵥx))-E*coordinateSquare x ≤
      x ⬝ᵥ(information I₀ φ n*ᵥx) := by
  have hp := Finset.sum_le_sum (s:=Finset.range n) (fun j hj => by
    have heq := error_outer_bound (φ j-f j) x (ζ j) (he j (Finset.mem_range.mp hj))
    rw [dotProduct_sub] at heq
    have : (1/2:ℝ)*(x ⬝ᵥf j)^2-(ζ j)^2*coordinateSquare x ≤ (x ⬝ᵥφ j)^2 := by
      nlinarith [sq_nonneg (2*(x ⬝ᵥφ j)-x ⬝ᵥf j)]
    exact this)
  have hc : 0 ≤ coordinateSquare x := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hs := mul_le_mul_of_nonneg_right ((hζ.sum_le_tsum (Finset.range n) (fun j _ => sq_nonneg _)).trans hE) hc
  have hgram (v : ℕ → Vec d) : x ⬝ᵥ(regressorGram v n*ᵥx)=∑ j ∈ Finset.range n, (x ⬝ᵥv j)^2 := by
    simp only [regressorGram,Matrix.sum_mulVec,dotProduct_sum,outer_quadratic]
  have hi : information I₀ φ n=I₀+regressorGram φ n := by
    clear hf he hp hs hgram
    induction n with
    | zero => simp [information,regressorGram]
    | succ k ih => rw [information_successor,ih];simp only [regressorGram,Finset.sum_range_succ,informationNext];abel
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul] at hp
  rw [←hgram f,←hgram φ] at hp
  rw [hi,Matrix.add_mulVec,dotProduct_add]
  nlinarith [hf x]

theorem known_majorant_prefix_upper {d : ℕ} (I₀ : Mat d) (ρ : ℝ) (ψ : ℕ → Vec d)
    (ζ : ℕ → ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hζ : Summable (fun j => (ζ j)^2)) (E : ℝ) (hE : (∑' j, (ζ j)^2) ≤ E)
    (n : ℕ) (x : Vec d) :
    x ⬝ᵥ(informationPrefix I₀ (knownMajorant (firProfile ρ ψ) ζ) n*ᵥx) ≤
      x ⬝ᵥ(I₀*ᵥx)+(1/(1-ρ))*(x ⬝ᵥ(regressorGram ψ n*ᵥx))+E*coordinateSquare x := by
  have hp := (fir_known_comparison ρ ψ hρ hρ1 n x).2
  have hc : 0 ≤ coordinateSquare x := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hs := mul_le_mul_of_nonneg_right ((hζ.sum_le_tsum (Finset.range n) (fun j _ => sq_nonneg _)).trans hE) hc
  rw [information_prefix_quadratic]
  simp only [knownMajorant,Matrix.add_mulVec,dotProduct_add,scalar_identity_quadratic,
    Finset.sum_add_distrib,←Finset.sum_mul]
  have hpr : (∑ j ∈ Finset.range n, x ⬝ᵥ(firProfile ρ ψ j*ᵥx))=x ⬝ᵥ(profilePrefix ρ ψ n*ᵥx) := by
    simp only [profilePrefix,Matrix.sum_mulVec,dotProduct_sum]
  rw [hpr]
  linarith

theorem improved_information_comparison {d : ℕ} (I₀ I A U : Mat d) (c ρ E L : ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1/4) (hρ : ρ < 1) (hcr : c ≤ (1-ρ)/32)
    (hE : E ≤ L/4) (hL : 0 ≤ L) (hU : U.PosSemidef)
    (hlower : ∀ x : Vec d, L*coordinateSquare x ≤ x ⬝ᵥ(I₀*ᵥx))
    (hI : ∀ x : Vec d, x ⬝ᵥ(I₀*ᵥx)+(1/8:ℝ)*(x ⬝ᵥ(U*ᵥx))-E*coordinateSquare x ≤ x ⬝ᵥ(I*ᵥx))
    (hA : ∀ x : Vec d, x ⬝ᵥ(A*ᵥx) ≤ x ⬝ᵥ(I₀*ᵥx)+(1/(1-ρ))*(x ⬝ᵥ(U*ᵥx))+E*coordinateSquare x)
    (x : Vec d) : 2*c*(x ⬝ᵥ(A*ᵥx)) ≤ x ⬝ᵥ(I*ᵥx) := by
  have hu : 0 ≤ x ⬝ᵥ(U*ᵥx) := by simpa only [star_trivial] using hU.2 x
  have hx : 0 ≤ coordinateSquare x := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hcoef : 2*c*(1/(1-ρ)) ≤ 1/8 := by
    rw [mul_one_div,div_le_iff₀ (sub_pos.mpr hρ)]
    linarith
  have he := mul_le_mul_of_nonneg_right hE hx
  have hh := mul_le_mul_of_nonneg_left (hA x) (by positivity : 0 ≤ 2*c)
  have huc := mul_le_mul_of_nonneg_right hcoef hu
  have hinit := mul_le_mul_of_nonneg_left (hlower x) (by linarith : 0 ≤ 1-2*c)
  have herr := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+2*c)
  have hres := mul_nonneg (by linarith : 0 ≤ (1-2*c)-(1+2*c)/4) (mul_nonneg hL hx)
  nlinarith [hI x]

end Paper002.Moment
