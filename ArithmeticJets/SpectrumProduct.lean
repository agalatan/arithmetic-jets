-- ArithmeticJets/SpectrumProduct.lean
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic
public import Mathlib.Analysis.RCLike.Basic

/-!
# Products of the nonzero values in an integral spectrum

The trailing characteristic coefficient omits the zero eigenvalues, with
multiplicity. We apply this observation to polynomial transforms and to the
Kronecker differences of the recurrence matrix and its square, over ℂ and ℝ.
-/

@[expose] public section

namespace ArithmeticJets.RealSign

open Matrix Polynomial
open scoped Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {𝕜 : Type} [RCLike 𝕜]

open scoped Classical

/-- An integer matrix intertwined with a diagonal operator by V. -/
def IntegralAction (V : Matrix ι ι 𝕜) (b : ι → 𝕜) : Prop :=
  ∃ A : Matrix ι ι ℤ, diagonal b * V = V * (Int.castRingHom 𝕜).mapMatrix A

/-- Zero eigenvalues contribute one to the absolute trailing coefficient. -/
theorem nonzero_spectrum_product {V : Matrix ι ι 𝕜} {b : ι → 𝕜}
    (hV : V.det ≠ 0) (h : IntegralAction V b) :
    1 ≤ ∏ i, (if b i = 0 then 1 else ‖b i‖) := by
  obtain ⟨A, hA⟩ := h
  have he := Matrix.charpoly_eq_of_mul_eq_mul hV hA
  rw [Matrix.charpoly_diagonal, RingHom.mapMatrix_apply, Matrix.charpoly_map] at he
  let F : 𝕜[X] →* ℝ :=
    { toFun := fun p ↦ ‖p.trailingCoeff‖
      map_one' := by
        have h1 : trailingCoeff (1 : 𝕜[X]) = 1 := by
          simpa only [pow_zero] using trailingCoeff_X_pow (R := 𝕜) 0
        rw [h1, norm_one]
      map_mul' := fun p q ↦ by rw [trailingCoeff_mul, norm_mul] }
  have ht (x : 𝕜) : F (X - C x) = if x = 0 then 1 else ‖x‖ := by
    change ‖trailingCoeff (X - C x)‖ = _
    by_cases hx : x = 0
    · have hX : trailingCoeff (X : 𝕜[X]) = 1 := by
        simpa using trailingCoeff_X_pow (R := 𝕜) 1
      simp [hx, hX]
    rw [trailingCoeff_eq_coeff_zero (by simp [hx])]
    simp [hx]
  have hprod := congrArg F he
  rw [map_prod] at hprod
  simp_rw [ht] at hprod
  rw [hprod]
  let n := (A.charpoly.map (Int.castRingHom 𝕜)).natTrailingDegree
  have hne : (A.charpoly.map (Int.castRingHom 𝕜)).coeff n ≠ 0 :=
    (mt trailingCoeff_eq_zero.mp (A.charpoly_monic.map _).ne_zero)
  change 1 ≤ ‖(A.charpoly.map (Int.castRingHom 𝕜)).coeff n‖
  rw [coeff_map] at hne ⊢
  let z := A.charpoly.coeff n
  have hz : z ≠ 0 := fun hzero ↦ hne (by rw [show A.charpoly.coeff n = 0 from hzero, map_zero])
  have : 1 ≤ |z| := Int.add_one_le_of_lt (abs_pos.mpr hz)
  change 1 ≤ ‖(z : 𝕜)‖
  rw [← map_intCast (algebraMap ℝ 𝕜) z, norm_algebraMap', Real.norm_eq_abs]
  exact_mod_cast this

/-- Integer polynomial transforms preserve the intertwining identity. -/
theorem IntegralAction.eval {V : Matrix ι ι 𝕜} {b : ι → 𝕜}
    (h : IntegralAction V b) (P : ℤ[X]) :
    IntegralAction V (fun i ↦ P.eval₂ (Int.castRingHom 𝕜) (b i)) := by
  induction P using Polynomial.induction_on with
  | C a =>
    refine ⟨diagonal (fun _ ↦ a), ?_⟩
    ext i j
    rw [RingHom.mapMatrix_apply, diagonal_map (map_zero _), diagonal_mul, mul_diagonal]
    rw [eval₂_C, mul_comm]
  | add p q hp hq =>
    obtain ⟨A, hA⟩ := hp
    obtain ⟨B, hB⟩ := hq
    refine ⟨A + B, ?_⟩
    simp only [eval₂_add, ← diagonal_add, add_mul, hA, hB, map_add, mul_add]
  | monomial n a ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ := h
    refine ⟨A * B, ?_⟩
    rw [pow_succ, ← mul_assoc]
    simp only [eval₂_mul, eval₂_X, ← diagonal_mul_diagonal, mul_assoc, hB, map_mul]
    simp only [eval₂_mul, ← diagonal_mul_diagonal] at hA
    rw [← mul_assoc, ← mul_assoc, hA, mul_assoc]

/-- The tensor difference has all ordered gaps as eigenvalues, with repetitions. -/
theorem IntegralAction.difference {V : Matrix ι ι 𝕜} {b : ι → 𝕜}
    (h : IntegralAction V b) :
    IntegralAction (V ⊗ₖ V) (fun ij ↦ b ij.1 - b ij.2) := by
  obtain ⟨A, hA⟩ := h
  let I : Matrix ι ι ℤ := 1
  let cast := (Int.castRingHom 𝕜).mapMatrix (m := ι)
  have hc (U W : Matrix ι ι ℤ) :
      (Int.castRingHom 𝕜).mapMatrix (U ⊗ₖ W) = cast U ⊗ₖ cast W := by
    ext i j
    simp [cast, kroneckerMap_apply]
  have hi : cast I = 1 := map_one _
  have hd : diagonal (fun ij : ι × ι ↦ b ij.1 - b ij.2) =
      diagonal b ⊗ₖ (1 : Matrix ι ι 𝕜) - (1 : Matrix ι ι 𝕜) ⊗ₖ diagonal b := by
    rw [← diagonal_one, diagonal_kronecker_diagonal, diagonal_kronecker_diagonal]
    simp
  refine ⟨(A ⊗ₖ I) - (I ⊗ₖ A), ?_⟩
  rw [map_sub, hc, hc, hi, hd, sub_mul, mul_sub]
  simp only [← mul_kronecker_mul, one_mul, mul_one, hA]
  rfl

/-- Vandermonde rows are left eigenvectors of the integer companion matrix. -/
theorem root_action {k : ℕ} (a : Fin k → ℤ) (b : Fin k → 𝕜)
    (hr : ∀ i, b i ^ k = ∑ j : Fin k, (a j : 𝕜) * b i ^ (j : ℕ)) :
    IntegralAction (vandermonde b) b := by
  let A : Matrix (Fin k) (Fin k) ℤ :=
    Matrix.of fun i j ↦ if j.val + 1 < k then (if i.val = j.val + 1 then 1 else 0) else a i
  refine ⟨A, ?_⟩
  ext i j
  rw [diagonal_mul, Matrix.mul_apply, vandermonde_apply, ← pow_succ']
  by_cases hj : j.val + 1 < k
  · rw [Finset.sum_eq_single (⟨j.val + 1, hj⟩ : Fin k)]
    · simp [A, hj]
    · intro l _ hl
      have hv : l.val ≠ j.val + 1 := fun e ↦ hl (Fin.ext e)
      simp [A, hj, hv]
    · simp
  · rw [show j.val + 1 = k by omega, hr]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [A, hj, mul_comm]

/-- Apply the product bound to polynomial values and nonzero squared-root gaps. -/
theorem spectrum_products {k : ℕ} (a : Fin k → ℤ) (b : Fin k → ℝ)
    (hb : Function.Injective b)
    (hr : ∀ i, b i ^ k = ∑ j : Fin k, (a j : ℝ) * b i ^ (j : ℕ)) :
    (∀ P : Polynomial ℤ, 1 ≤ ∏ i : Fin k,
      (if P.eval₂ (Int.castRingHom ℝ) (b i) = 0 then 1
      else |P.eval₂ (Int.castRingHom ℝ) (b i)|)) ∧
    1 ≤ ∏ i : Fin k, ∏ j : Fin k, (if b i ^ 2 = b j ^ 2 then 1 else |b i ^ 2 - b j ^ 2|) := by
  have h := root_action a b hr
  have hv := (det_vandermonde_ne_zero_iff.mpr hb)
  refine ⟨fun P ↦ ?_, ?_⟩
  · simpa only [Real.norm_eq_abs] using nonzero_spectrum_product hv (h.eval P)
  have hs : IntegralAction (vandermonde b) (fun i ↦ b i ^ 2) := by
    convert h.eval (X ^ 2) using 1
    funext i
    exact (Polynomial.eval₂_X_pow (Int.castRingHom ℝ) (b i)).symm
  have hk : (vandermonde b ⊗ₖ vandermonde b).det ≠ 0 := by
    rw [det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ hv)
  simpa only [Fintype.prod_prod_type, sub_eq_zero, Real.norm_eq_abs] using
    nonzero_spectrum_product hk hs.difference

end ArithmeticJets.RealSign
