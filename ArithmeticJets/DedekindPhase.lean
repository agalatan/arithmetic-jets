module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A three-point inequality for a reciprocal Euler factor

This is the unit-phase calculation of Mathlib's LSeries.Nonvanishing,
specialized to a positive norm and independent of a Dirichlet character.
-/

@[expose] public section

namespace ArithmeticJets.DedekindEuler

open Complex

/-- Each Taylor coefficient is a nonnegative multiple of a square. Adapted from
Mathlib's private `re_log_comb_nonneg'` in NumberTheory/LSeries/Nonvanishing. -/
theorem phase_log_nonneg {a : ℝ} (ha : 0 ≤ a) (hlt : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 * (-log (1 - a)).re + 4 * (-log (1 - a * z)).re + (-log (1 - a * z ^ 2)).re := by
  have h₀ : ‖(a : ℂ)‖ < 1 := by rwa [Complex.norm_of_nonneg ha]
  have h₁ : ‖a * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
  have h₂ : ‖a * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  have h := (((hasSum_re (hasSum_taylorSeries_neg_log h₀)).mul_left 3).add
    ((hasSum_re (hasSum_taylorSeries_neg_log h₁)).mul_left 4)).add
    (hasSum_re (hasSum_taylorSeries_neg_log h₂))
  rw [← h.tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im, zero_mul,
    sub_zero, ← mul_div_assoc, ← add_div]
  refine div_nonneg ?_ n.cast_nonneg
  rw [← pow_mul, pow_mul', sq, mul_re, ← sq, ← sq, ← sq_norm_sub_sq_re, norm_pow, hz]
  convert (show 0 ≤ 2 * a ^ n * ((z ^ n).re + 1) ^ 2 by positivity) using 1
  ring

/-- The three reciprocal local factors have product of norm at least one. -/
theorem phase_product_bound {a : ℝ} (ha : 0 ≤ a) (hlt : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    1 ≤ ‖((1 - (a : ℂ))⁻¹) ^ 3 * ((1 - a * z)⁻¹) ^ 4 * (1 - a * z ^ 2)⁻¹‖ := by
  have hn {w : ℂ} (hw : ‖w‖ = 1) : 1 - a * w ≠ 0 := by
    refine sub_ne_zero.mpr (ne_of_apply_ne norm ?_)
    rw [norm_one, norm_mul, hw, mul_one, Complex.norm_of_nonneg ha]
    exact hlt.ne'
  have hn₀ : 1 - (a : ℂ) ≠ 0 := by simpa using hn (w := 1) norm_one
  have hn₂ := hn (w := z ^ 2) (by rw [norm_pow, hz, one_pow])
  have he : 1 ≤ ‖exp (3 * -log (1 - a) + 4 * -log (1 - a * z) + -log (1 - a * z ^ 2))‖ := by
    rw [norm_exp, Real.one_le_exp_iff]
    simpa [add_re, mul_re] using phase_log_nonneg ha hlt hz
  rw [exp_add, exp_add, show (3 : ℂ) = ↑(3 : ℕ) by norm_num,
    show (4 : ℂ) = ↑(4 : ℕ) by norm_num, exp_nat_mul, exp_nat_mul, exp_neg, exp_neg, exp_neg,
    exp_log hn₀, exp_log (hn hz), exp_log hn₂] at he
  exact he

/-- Specialize to a norm q and three points with imaginary parts 0, t and 2t. -/
theorem norm_factor_bound {q : ℕ} (hq : 1 < q) {x : ℝ} (hx : 1 < x) (t : ℝ) :
    1 ≤ ‖((1 - (q : ℂ) ^ (-(x : ℂ)))⁻¹) ^ 3 *
      ((1 - (q : ℂ) ^ (-(x + I * t)))⁻¹) ^ 4 * (1 - (q : ℂ) ^ (-(x + 2 * I * t)))⁻¹‖ := by
  have hp : (0 : ℝ) < q := by exact_mod_cast zero_lt_one.trans hq
  have hn : (q : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq).ne'
  have ha : (q : ℝ) ^ (-x) < 1 := by
    rw [Real.rpow_neg hp.le, inv_lt_one_iff₀]
    exact .inr (Real.one_lt_rpow (by exact_mod_cast hq) (zero_lt_one.trans hx))
  have hz : ‖(q : ℂ) ^ (-(I * t))‖ = 1 := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hp]
    simp
  have h := phase_product_bound (by positivity) ha hz
  rw [ofReal_cpow hp.le (-x), ofReal_natCast, ofReal_neg] at h
  rw [neg_add, cpow_add _ _ hn, neg_add, cpow_add _ _ hn,
    show -(2 * I * t) = (2 : ℕ) * -(I * t) by ring, cpow_nat_mul]
  exact h

end ArithmeticJets.DedekindEuler
