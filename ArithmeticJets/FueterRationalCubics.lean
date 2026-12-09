module

public import ArithmeticJets.FueterLines
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination

/-!
# Binary cubics cannot inject the rational plane into the rational line

At each rational point, compare rays having the same linear coefficient.
Injectivity forces the quadratic part there to be singular. The resulting
identities produce a rational direction where the leading cubic vanishes.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.FueterPolya

open MvPolynomial in

/-- Group the support by the ten possible exponent pairs of total degree at most three. -/
theorem cubic_expansion (p : MvPolynomial (Fin 2) ℚ) (hp : p.totalDegree ≤ 3) :
    ∃ a b c d e f g h i j : ℚ, ∀ x y : ℚ, MvPolynomial.eval ![x, y] p =
      a*x^3 + b*x^2*y + c*x*y^2 + d*y^3 + e*x^2 + f*x*y + g*y^2 + h*x + i*y + j := by
  let part (a b : ℕ) (m : Fin 2 →₀ ℕ) := if m 0 = a ∧ m 1 = b then p.coeff m else 0
  let C (a b : ℕ) := ∑ m ∈ p.support, part a b m
  refine ⟨C 3 0, C 2 1, C 1 2, C 0 3, C 2 0, C 1 1, C 0 2, C 1 0, C 0 1, C 0 0, ?_⟩
  intro x y
  simp only [eval_eq', Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, C,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg := (le_totalDegree hm).trans hp
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hdeg
  unfold part
  generalize m 0 = u, m 1 = v at hdeg ⊢
  have hu : u ≤ 3 := by omega
  have hv : v ≤ 3 := by omega
  interval_cases u <;> interval_cases v <;> first | omega | norm_num [mul_assoc]

open Polynomial in

/-- A rational zero of the top cubic would leave a quadratic restriction on a proper line. -/
theorem cubic_top_ne {F : ℚ × ℚ → ℚ} (hi : Function.Injective F)
    {a b c d e f g h i j : ℚ}
    (he : ∀ x y : ℚ, F (x, y) = a*x^3 + b*x^2*y + c*x*y^2 + d*y^3 +
      e*x^2 + f*x*y + g*y^2 + h*x + i*y + j)
    {u v : ℚ} (hu : u ≠ 0 ∨ v ≠ 0) : a*u^3 + b*u^2*v + c*u*v^2 + d*v^3 ≠ 0 := by
  intro hz
  let p : ℚ[X] := C (e*u^2 + f*u*v + g*v^2) * X^2 + C (h*u + i*v) * X + C j
  have hp (t : ℚ) : p.eval t = F (0 + u*t, 0 + v*t) := by
    rw [he]
    simp only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X, zero_add]
    linear_combination -t ^ 3 * hz
  obtain ⟨hl, hs⟩ := line_injective_not_surjective 0 0 hu
  have hlo := proper_curve_degree hi hl hs hp
  have hhi : p.natDegree ≤ 2 := by
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  omega

/-- Two second differences of the Hessian determinant force a zero of the top form. -/
theorem cubic_det_direction {a b c d e f g : ℚ}
    (hs : ∀ x y : ℚ, 4 * (3*a*x+b*y+e) * (c*x+3*d*y+g) - (2*b*x+2*c*y+f)^2 = 0) :
    ∃ u v : ℚ, (u ≠ 0 ∨ v ≠ 0) ∧ a*u^3+b*u^2*v+c*u*v^2+d*v^3 = 0 := by
  by_cases ha : a = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha]⟩
  have hac : 3 * a * c = b ^ 2 := by
    linear_combination (hs 1 0 + hs (-1) 0 - 2 * hs 0 0) / 8
  have had : 9 * a * d = b * c := by
    linear_combination (hs 1 1 - hs 1 0 - hs 0 1 + hs 0 0) / 4
  refine ⟨-b, 3 * a, Or.inr (mul_ne_zero (by norm_num) ha), ?_⟩
  linear_combination -2 * a * b * hac + 3 * a ^ 2 * had

end ArithmeticJets.FueterPolya
