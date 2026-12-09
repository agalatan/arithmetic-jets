-- ArithmeticJets/KernelBlock.lean
module

public import ArithmeticJets.KernelSlope
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Elementary lower bounds for the number of primes in a block -/

@[expose] public section
namespace ArithmeticJets.Kernel

open Finset Real Chebyshev

/-- Two tangent bounds for the logarithms in Chebyshev's estimate. -/
theorem theta_errors {x : ℝ} (hx : 2048 ≤ x) :
    log (x + 1) + 2 * √x * log x ≤ 39 / 100 * x := by
  have hx0 : 0 < x := by linarith
  have hs : 40 ≤ √x := by nlinarith [sqrt_nonneg x, sq_sqrt hx0.le]
  have h32 : log 32 = 5 * log 2 := by norm_num [← log_rpow]
  have h128 : log 128 = 7 * log 2 := by norm_num [← log_rpow]
  have h₁ := log_le_sub_one_of_pos (show 0 < √x / 32 by positivity)
  rw [log_div (by positivity) (by norm_num), log_sqrt hx0.le, h32] at h₁
  have h₂ := log_le_sub_one_of_pos (show 0 < (x + 1) / 128 by positivity)
  rw [log_div (by positivity) (by norm_num), h128] at h₂
  have hlog : log x ≤ 3 / 16 * √x := by linarith [log_two_lt_d9]
  linarith only [mul_le_mul_of_nonneg_left hlog (sqrt_nonneg x),
    sq_sqrt hx0.le, h₂, log_two_lt_d9, hx]

/-- The primes between `D` and `8D` carry at least `D` units of log mass. -/
theorem theta_block {D : ℕ} (hD : 256 ≤ D) :
    (D : ℝ) ≤ theta (↑(8 * D : ℕ)) - theta (D : ℝ) := by
  have hd : (256 : ℝ) ≤ D := by exact_mod_cast hD
  have hu := theta_le_log4_mul_x (Nat.cast_nonneg D)
  rw [log_four_eq] at hu
  have hl := theta_ge (8 * D)
  push_cast at hl ⊢
  linarith only [theta_errors (x := 8 * D) (by linarith), hl, hu,
    mul_le_mul_of_nonneg_right log_two_gt_d9.le (Nat.cast_nonneg D), hd]

/-- Bound every log in the Chebyshev increment by the log of the upper endpoint. -/
theorem count_block {D : ℕ} (hD : 256 ≤ D) :
    (D : ℝ) / Real.log (8 * D) ≤ (((Ioc D (8 * D)).filter Nat.Prime).card : ℝ) := by
  have hD' : (256 : ℝ) ≤ D := by exact_mod_cast hD
  have hlog : 0 < Real.log (8 * (D : ℝ)) := Real.log_pos (by linarith)
  have he : Chebyshev.theta (↑(8 * D : ℕ)) - Chebyshev.theta (D : ℝ) =
      ∑ p ∈ (Ioc D (8 * D)).filter Nat.Prime, Real.log p := by
    simp only [Chebyshev.theta, Nat.floor_natCast, sum_filter]
    rw [← sum_Ioc_consecutive _ D.zero_le (by omega : D ≤ 8 * D), add_sub_cancel_left]
  refine (div_le_iff₀ hlog).mpr ((theta_block hD).trans ?_)
  rw [he, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hl, hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  exact Real.log_le_log (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast hu)

/-- Every knot in the block individually costs at least the inverse cube
of the upper endpoint. -/
theorem primeWeight_scale {D p : ℕ} (hD : 256 ≤ D) (hl : D < p) (hu : p ≤ 8 * D) :
    1 ≤ (8 * (D : ℝ)) ^ 3 * primeWeight p := by
  have hp' : (2 : ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  have hu' : (p : ℝ) ≤ 8 * D := by exact_mod_cast hu
  have hp0 : 0 < (p : ℝ) := by linarith
  have hden : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
  rw [primeWeight, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  linarith [pow_le_pow_left₀ hp0.le hu' 3]

end ArithmeticJets.Kernel
