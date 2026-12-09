-- ArithmeticJets/SmoothedKernel.lean
module

public import ArithmeticJets.SmoothedFloor
public import ArithmeticJets.SmoothedScale
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # A sixteen-term kernel for the weighted LCM -/

@[expose] public section
namespace ArithmeticJets.Smoothed

open Finset Real

/-- Integer coefficients before multiplication by the dilation index, indexed from one. -/
def coeff (d : ℕ) : ℤ :=
  (([1200, -600, -400, 0, -240, 147, -87, -34, 0, 43, -6, -15, -51, 15, 57, -29] :
    List ℤ)[d - 1]?).getD 0

/-- Signed weights with common denominator 1200 left outside the sum. -/
noncomputable def weight (d : ℕ) : ℝ := (d : ℝ) * coeff d

/-- Translate one-based sums to the standard range expansion. -/
theorem sum_from_one {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ d ∈ Icc 1 n, f d = ∑ i ∈ range n, f (i + 1) := by
  symm
  refine sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi
    have := mem_range.mp hi
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · exact fun _ _ _ _ h ↦ Nat.succ.inj h
  · intro d hd
    obtain ⟨hd1, hdn⟩ := mem_Icc.mp hd
    exact ⟨d - 1, mem_range.mpr (by omega), by omega⟩

/-- The factorization has no negative coefficients after the overall minus sign. -/
theorem log_factorization :
    -(∑ d ∈ Icc 1 16, weight d / d * log d) =
      643 * log 2 + 211 * log 3 + 140 * log 5 + 72 * log 7 + 6 * log 11 + 51 * log 13 := by
  have h6 : log 6 = log 2 + log 3 := by norm_num [← log_mul]
  have h8 : log 8 = 3 * log 2 := by norm_num [← log_rpow]
  have h12 : log 12 = log 3 + log 4 := by norm_num [← log_mul]
  have h14 : log 14 = log 2 + log 7 := by norm_num [← log_mul]
  have h15 : log 15 = log 3 + log 5 := by norm_num [← log_mul]
  have h16 : log 16 = 4 * log 2 := by norm_num [← log_rpow]
  rw [sum_from_one]
  norm_num [sum_range_succ, weight, coeff, h6, h8, h12, h14, h15, h16, log_four_eq, log_ten_eq]
  ring

/-- A rational lower bound on the cubic coefficient with the denominator left cleared. -/
theorem log_margin :
    (33 : ℝ) / 50 * 1200 ≤ -(2 / 3 : ℝ) * (∑ d ∈ Icc 1 16, weight d / d * log d) := by
  have h8 : log 8 = 3 * log 2 := by norm_num [← log_rpow]
  have h12 : log 12 = log 3 + log 4 := by norm_num [← log_mul]
  have h7 := (abs_le.mp (abs_log_sub_add_sum_range_le (x := 1 / 8) (by norm_num) 3)).1
  have h11 := (abs_le.mp (abs_log_sub_add_sum_range_le (x := 1 / 12) (by norm_num) 3)).1
  have h13 := (abs_le.mp (abs_log_sub_add_sum_range_le (x := -1 / 12) (by norm_num) 3)).1
  rw [show 1 - (1 : ℝ) / 8 = 7 / 8 by norm_num, log_div (by norm_num) (by norm_num), h8] at h7
  rw [show 1 - (1 : ℝ) / 12 = 11 / 12 by norm_num, log_div (by norm_num) (by norm_num),
    h12, log_four_eq] at h11
  rw [show 1 - (-1 : ℝ) / 12 = 13 / 12 by norm_num, log_div (by norm_num) (by norm_num),
    h12, log_four_eq] at h13
  norm_num [sum_range_succ] at h7 h11 h13
  linarith only [log_factorization, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, h7, h11, h13]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Exact integer reduction of the entire exceptional range. -/
theorem prefix_verified : checkRamps coeff 1200 16 192 = true := by rfl

theorem weight_moments :
    (∑ d ∈ Icc 1 16, weight d / d) = 0 ∧
    (∑ d ∈ Icc 1 16, weight d) = -2277 ∧
    (∑ d ∈ Icc 1 16, |weight d|) = 9431 ∧
    (∑ d ∈ Icc 1 16, |weight d| * d) = 63925 := by
  simp only [sum_from_one]
  norm_num [sum_range_succ, weight, coeff]

/-- At seven the unsmoothed kernel fails the old test by 273. -/
theorem step_overshoot :
    (∑ d ∈ Icc 1 16, weight d * ↑(7 / d : ℕ)) = 1473 := by
  rw [sum_from_one]
  norm_num [sum_range_succ, weight, coeff]

/-- All integer endpoints, with the tail beginning at 193. -/
theorem kernel_endpoint (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ Icc 1 16, weight d * ∑ j ∈ Icc 1 (n / d),
      ((n : ℝ) ^ 2 - ((d : ℝ) * j) ^ 2)) ≤ 1200 * ((n : ℝ) ^ 2 - 1) := by
  by_cases hn' : n ≤ 192
  · simpa only [Nat.cast_ofNat, weight] using checkRamps_sound prefix_verified hn hn'
  obtain ⟨hz, hsum, _, hnorm⟩ := weight_moments
  refine ramp_tail (N := 193) ?_ (by norm_num) hz ?_ ?_ (by omega) hn
  · intro d hd
    rw [mem_Icc] at hd
    omega
  · rw [hsum]
    norm_num
  · rw [hsum, hnorm]
    norm_num

/-- The kernel bound for every dilation that occurs in the divisor transform. -/
theorem kernel_dilated (t u : ℕ) (hu : 0 < u) (hut : u ≤ t) :
    (∑ d ∈ Icc 1 16, weight d * ∑ j ∈ Icc 1 (t / (u * d)),
      ((t : ℝ) ^ 2 - ((u : ℝ) * d * j) ^ 2)) ≤ 1200 * ((t : ℝ) ^ 2 - (u : ℝ) ^ 2) :=
  ramp_scale _ _ _ (fun _ hd ↦ (mem_Icc.mp hd).1) kernel_endpoint t u hu hut

end ArithmeticJets.Smoothed
