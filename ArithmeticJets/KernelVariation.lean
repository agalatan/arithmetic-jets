-- ArithmeticJets/KernelVariation.lean
module

public import ArithmeticJets.KernelDeficit

/-! # The normalized divisor error in terms of three adjacent knots -/

@[expose] public section
namespace ArithmeticJets.Kernel

open Finset

/-- Contribution of one knot to the missing cubic coefficient. -/
noncomputable def knotMass (s : Finset ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 2 ≤ n then knotWeight n * gap s a n else 0

variable {s : Finset ℕ} {a : ℕ → ℝ} {n : ℕ}

theorem knotMass_nonneg (hg : ∀ n : ℕ, 1 ≤ n → 0 ≤ gap s a n) (n : ℕ) :
    0 ≤ knotMass s a n := by
  unfold knotMass
  split
  · rename_i hn
    rw [knotWeight_eq hn]
    exact mul_nonneg (by unfold left right; positivity) (hg n (by omega))
  · exact le_rfl

/-- Recover any knot value by clearing the denominator in its contribution. -/
theorem gap_of_knotMass (hs : ∀ d ∈ s, 0 < d) (n : ℕ) :
    gap s a n = (((n : ℝ) ^ 2 - 1) * (4 * (n : ℝ) ^ 2 - 1) / 4) * knotMass s a n := by
  by_cases hn : 2 ≤ n
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hp1 : 0 < (n : ℝ) ^ 2 - 1 := by nlinarith
    have hp2 : 0 < 4 * (n : ℝ) ^ 2 - 1 := by nlinarith
    rw [knotMass, ite_eq_left hn, knotWeight]
    field_simp
    exact (mul_div_cancel_right₀ _ (by nlinarith)).symm
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · simp [gap, rampSum, ramp, knotMass]
  · simp [gap_at_one hs, knotMass]

/-- Exact three-knot expression for the normalized divisor-sum error, including index one. -/
theorem variation_eq (hs : ∀ d ∈ s, 0 < d) (hn : 0 < n) :
    ((∑ d ∈ n.divisors, weightAt s a d) - (if n = 1 then 1 else 0)) / (n : ℝ) ^ 3 =
      ((n : ℝ) ^ 2 - 1) / n ^ 2 * knotMass s a n -
      (((n : ℝ) - 2) * (2 * n - 3) / (4 * (n : ℝ) ^ 2) * knotMass s a (n - 1) +
        ((n : ℝ) + 2) * (2 * n + 3) / (4 * (n : ℝ) ^ 2) * knotMass s a (n + 1)) := by
  have hj : (∑ d ∈ n.divisors, weightAt s a d) - (if n = 1 then 1 else 0) =
      slope (gap s a) (n - 1) - slope (gap s a) n := by
    rcases (show 1 ≤ n from hn).eq_or_lt with he | hn2
    · subst n
      have h0 : slope (gap s a) 0 = 0 := by
        rw [slope, zero_add, gap_at_one hs]
        simp [gap, ramp, rampSum]
      rw [ite_eq_left rfl, ← slope_gap_one hs, Nat.sub_self, h0, zero_sub]
    rw [ite_eq_right hn2.ne', sub_zero, slope_gap_jump hs hn2]
  rw [hj, slope, slope, Nat.sub_add_cancel hn, gap_of_knotMass hs n, gap_of_knotMass hs (n - 1),
    gap_of_knotMass hs (n + 1), Nat.cast_sub hn, Nat.cast_one, Nat.cast_add, Nat.cast_one]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < 2 * ((n : ℝ) - 1) + 1 := by linarith
  field_simp
  ring

/-- The left, central and right coefficients cost at most 1/2, 1 and 15/4. -/
theorem local_variation (hs : ∀ d ∈ s, 0 < d) (hg : ∀ n : ℕ, 1 ≤ n → 0 ≤ gap s a n)
    (hn : 0 < n) :
    |(∑ d ∈ n.divisors, weightAt s a d) - (if n = 1 then 1 else 0)| / (n : ℝ) ^ 3 ≤
      (1 / 2 : ℝ) * knotMass s a (n - 1) + knotMass s a n + 15 / 4 * knotMass s a (n + 1) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlo : 0 ≤ ((n : ℝ) - 2) * (2 * n - 3) := by
    rcases (show 1 ≤ n from hn).eq_or_lt with he | hn2
    · subst n
      norm_num
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    exact mul_nonneg (by linarith) (by linarith)
  have hl : ((n : ℝ) - 2) * (2 * n - 3) / (4 * (n : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hr : ((n : ℝ) + 2) * (2 * n + 3) / (4 * (n : ℝ) ^ 2) ≤ 15 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hc : ((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hc0 : 0 ≤ ((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 :=
    div_nonneg (by nlinarith) (by positivity)
  have hL := knotMass_nonneg hg (n - 1)
  have hC := knotMass_nonneg hg n
  have hR := knotMass_nonneg hg (n + 1)
  rw [← abs_of_pos (by positivity : 0 < (n : ℝ) ^ 3), ← abs_div, variation_eq hs hn]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg hc0 hC), abs_of_nonneg (add_nonneg
    (mul_nonneg (div_nonneg hlo (by positivity)) hL) (mul_nonneg (by positivity) hR))]
  linarith only [mul_le_mul_of_nonneg_right hl hL, mul_le_mul_of_nonneg_right hc hC,
    mul_le_mul_of_nonneg_right hr hR]

end ArithmeticJets.Kernel
