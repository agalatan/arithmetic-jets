-- ArithmeticJets/SpectrumCross.lean
module

public import Mathlib.Tactic
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Integral numerators for a parity amplitude

A root x contributes N(x) x^r / D(x) to parity r. If both x and -x occur, combine
the two fractions *before* estimating them. The resulting numerator is still
an integer polynomial at x, even if the two summands nearly cancel.
-/

@[expose] public section
namespace ArithmeticJets.RealSign

open Polynomial

noncomputable section

abbrev valueAt (P : ℤ[X]) (x : ℝ) : ℝ := P.eval₂ (Int.castRingHom ℝ) x

def parityNum (P : ℤ[X]) (r : ℕ) : ℤ[X] := P * X ^ r

def oppositeNum (P D : ℤ[X]) (r : ℕ) : ℤ[X] :=
  parityNum P r * D.comp (-X) + (parityNum P r).comp (-X) * D

theorem parityNum_eval (P : ℤ[X]) (r : ℕ) (x : ℝ) :
    valueAt (parityNum P r) x = valueAt P x * x ^ r := by
  simp only [valueAt, parityNum, eval₂_mul, eval₂_pow, eval₂_X]

theorem oppositeNum_eval (P D : ℤ[X]) (r : ℕ) (x : ℝ) :
    valueAt (oppositeNum P D r) x =
      valueAt (parityNum P r) x * valueAt D (-x) +
      valueAt (parityNum P r) (-x) * valueAt D x := by
  simp only [valueAt, oppositeNum, eval₂_add, eval₂_mul, eval₂_comp, eval₂_neg, eval₂_X]

theorem parityNum_bound {k B : ℕ} (hk : 0 < k) (P : ℤ[X]) {r : ℕ} (hr : r < 2)
    (hu : ∀ x : ℝ, |valueAt P x| ≤ (B : ℝ) ^ 2 * (max 1 |x|) ^ (k - 1)) (x : ℝ) :
    |valueAt (parityNum P r) x| ≤ (B : ℝ) ^ 2 * (max 1 |x|) ^ k := by
  rw [parityNum_eval, abs_mul, abs_pow]
  calc
    _ ≤ (B : ℝ) ^ 2 * (max 1 |x|) ^ (k - 1) * (max 1 |x|) ^ r :=
      mul_le_mul (hu x) (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) r)
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (by omega))
        (by positivity)

theorem oppositeNum_bound {k B : ℕ} (hk : 0 < k) (hB : 2 ≤ B) (P D : ℤ[X])
    {r : ℕ} (hr : r < 2)
    (hu : ∀ x : ℝ, |valueAt P x| ≤ (B : ℝ) ^ 2 * (max 1 |x|) ^ (k - 1))
    (hv : ∀ x : ℝ, |valueAt D x| ≤ (B : ℝ) ^ 2 * (max 1 |x|) ^ (k - 1)) (x : ℝ) :
    |valueAt (oppositeNum P D r) x| ≤ (B : ℝ) ^ 5 * (max 1 |x|) ^ (2 * k) := by
  let R := max 1 |x|
  let T := (B : ℝ) ^ 2 * R ^ k
  have hD (y : ℝ) : |valueAt D y| ≤ (B : ℝ) ^ 2 * (max 1 |y|) ^ k :=
    (hv y).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_max_left _ _) (by omega)) (by positivity))
  have hp := parityNum_bound hk P hr hu
  have hnx : |valueAt (parityNum P r) (-x)| ≤ T := by simpa [T, R] using hp (-x)
  have hdx : |valueAt D (-x)| ≤ T := by simpa [T, R] using hD (-x)
  have ht : 0 ≤ T := (abs_nonneg _).trans hnx
  rw [oppositeNum_eval]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc
    _ ≤ T * T + T * T := add_le_add (mul_le_mul (hp x) hdx (abs_nonneg _) ht)
      (mul_le_mul hnx (hD x) (abs_nonneg _) ht)
    _ = 2 * (T * T) := (two_mul _).symm
    _ ≤ (B : ℝ) * (T * T) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by positivity)
    _ = _ := by unfold T R; ring

end
end ArithmeticJets.RealSign
