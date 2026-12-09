-- ArithmeticJets/RankTwoCircle.lean
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic
public import Mathlib.Basic.Complex.Basic

/-! # Exact trace denominators and zero exclusion on the circle -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.RankTwo

/-- An integral trace on the unit circle forces order one, two, three, four or six.
Thus for infinite order the reduced trace denominator is at least two. -/
theorem trace_fraction {z : ℂ} (hz : z ≠ 0) (hunit : ‖z‖ = 1)
    (htwelve : z ^ 12 ≠ 1) {r : ℚ} (ht : z + z⁻¹ = (r : ℂ)) :
    ∃ (c : ℤ) (d : ℕ), 2 ≤ d ∧ IsCoprime c (d : ℤ) ∧ z + z⁻¹ = (c : ℂ) / (d : ℂ) := by
  rw [Rat.cast_def] at ht
  refine ⟨r.num, r.den, ?_, r.isCoprime_num_den, ht⟩
  by_contra h
  have hd : r.den = 1 := by have := r.den_pos; omega
  rw [hd, Nat.cast_one, div_one] at ht
  have hb : |(r.num : ℝ)| ≤ 2 := by
    rw [← Complex.norm_intCast, ← ht]
    exact (norm_add_le _ _).trans (by rw [norm_inv, hunit]; norm_num)
  have hi : |r.num| ≤ 2 := by exact_mod_cast hb
  obtain ⟨hl, hu⟩ := abs_le.mp hi
  have hpoly : z ^ 2 + 1 = (r.num : ℂ) * z := by
    rw [← ht, add_mul, inv_mul_cancel₀ hz, sq]
  have hnt (n : ℕ) (hn : n ∣ 12) : z ^ n ≠ 1 := by
    intro he
    obtain ⟨j, hj⟩ := hn
    exact htwelve (by rw [hj, pow_mul, he, one_pow])
  interval_cases hn : r.num <;> norm_num [hn] at hpoly
  · have he : (z + 1) ^ 2 = 0 := by linear_combination hpoly
    apply hnt 2 (by norm_num)
    linear_combination (z - 1) * (sq_eq_zero_iff.mp he)
  · apply hnt 3 (by norm_num)
    linear_combination (z - 1) * hpoly
  · apply hnt 4 (by norm_num)
    linear_combination (z ^ 2 - 1) * hpoly
  · apply hnt 6 (by norm_num)
    linear_combination (z ^ 3 - 1) * (z + 1) * hpoly
  · have he : (z - 1) ^ 2 = 0 := by linear_combination hpoly
    exact hnt 1 (by norm_num) (by rw [pow_one]; exact sub_eq_zero.mp (sq_eq_zero_iff.mp he))

/-- Power sums of the two roots of `X² - c X + d²`. -/
def traceNumerator (c d : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => c
  | n + 2 => c * traceNumerator c d (n + 1) - d ^ 2 * traceNumerator c d n

/-- Multiplication by the predicted denominator clears the power trace. -/
theorem traceNumerator_eq {z : ℂ} (hz : z ≠ 0) {c d : ℤ}
    (ht : (d : ℂ) * (z + z⁻¹) = (c : ℂ)) (m : ℕ) :
    (traceNumerator c d m : ℂ) = (d : ℂ) ^ m * (z ^ m + (z⁻¹) ^ m) := by
  induction m using Nat.twoStepInduction with
  | zero => norm_num [traceNumerator]
  | one => simpa [traceNumerator] using ht.symm
  | more n h₀ h₁ =>
    rw [traceNumerator]
    push_cast
    rw [h₀, h₁, ← ht]
    simp only [pow_succ]
    linear_combination
      (d : ℂ) ^ n * (d : ℂ) ^ 2 * (z ^ n + (z⁻¹) ^ n) * (mul_inv_cancel₀ hz)

/-- For positive exponents the numerator stays coprime to the original denominator. -/
theorem traceNumerator_coprime {c d : ℤ} (hcd : IsCoprime c d) {m : ℕ} (hm : 0 < m) :
    IsCoprime (traceNumerator c d m) d := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  clear hm
  induction n with
  | zero => exact hcd
  | succ n ih =>
    rw [traceNumerator, sq, mul_assoc d, IsCoprime.sub_mul_left_left_iff]
    exact hcd.mul_left ih

/-- Every integer clearing the `m`-th trace is divisible by the full power `d^m`. -/
theorem trace_denominator {z : ℂ} (hz : z ≠ 0) {c : ℤ} {d : ℕ} (hd : 0 < d)
    (hcd : IsCoprime c (d : ℤ)) (ht : z + z⁻¹ = (c : ℂ) / (d : ℂ)) {m : ℕ} (hm : 0 < m)
    {D N : ℤ} (he : (D : ℂ) * (z ^ m + (z⁻¹) ^ m) = (N : ℂ)) : (d : ℤ) ^ m ∣ D := by
  have ht' : ((d : ℤ) : ℂ) * (z + z⁻¹) = (c : ℂ) := by
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [Int.cast_natCast, mul_comm, (eq_div_iff hd').mp ht]
  have h : D * traceNumerator c d m = (d : ℤ) ^ m * N := by
    have hc : (D : ℂ) * (traceNumerator c d m : ℂ) = ((d : ℤ) : ℂ) ^ m * (N : ℂ) := by
      rw [traceNumerator_eq hz ht', mul_left_comm, he]
    exact_mod_cast hc
  apply (traceNumerator_coprime hcd hm).symm.pow_left.dvd_of_dvd_mul_right
  exact ⟨N, h⟩

/-- The trace of the ratio is determined by the sum and product of the roots. -/
theorem circle_trace {a b : ℂ} {s p : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : a + b = (s : ℂ)) (hp : a * b = (p : ℂ)) :
    a / b + (a / b)⁻¹ = (((s : ℚ) ^ 2 / (p : ℚ) - 2 : ℚ) : ℂ) := by
  push_cast
  rw [← hs, ← hp, inv_div]
  field_simp
  ring

/-- A zero fixes the trace of the powered ratio after multiplication by the discriminant
times the product of the amplitudes. Neither amplitude needs to be inverted. -/
theorem circle_zero {a b A B : ℂ} {s p D x : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : a + b = (s : ℂ)) (hp : a * b = (p : ℂ))
    (hD : (D : ℂ) = A * B * (a - b) ^ 2) (hx : (x : ℂ) = A + B)
    {m : ℕ} (hm : A * a ^ m + B * b ^ m = 0) :
    (D : ℂ) * ((a / b) ^ m + ((a / b)⁻¹) ^ m) =
      ((2 * D - x ^ 2 * (s ^ 2 - 4 * p) : ℤ) : ℂ) := by
  have h₁ : A * (a / b) ^ m = -B := by
    rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ hb), neg_mul]
    exact eq_neg_of_add_eq_zero_left hm
  have h₂ : B * (a / b)⁻¹ ^ m = -A := by
    rw [inv_div, div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ ha), neg_mul]
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hm)
  push_cast
  rw [hD, hx, ← hs, ← hp]
  linear_combination B * (a - b) ^ 2 * h₁ + A * (a - b) ^ 2 * h₂

/-- A nonzero determinant of two consecutive pairs is too small for the indicated power. -/
theorem den_too_large {x : ℕ → ℤ} {M m d : ℕ} (hM : 0 < M)
    (hx : ∀ j : ℕ, j ≤ 3 → (x j).natAbs ≤ M) (hD : x 0 * x 2 - (x 1) ^ 2 ≠ 0)
    (hd : 2 ≤ d) (hm : 2 * M + 2 ≤ m) :
    ¬ (d : ℤ) ^ m ∣ x 0 * x 2 - (x 1) ^ 2 := by
  intro hdiv
  have lower := Nat.le_of_dvd (Int.natAbs_pos.mpr hD) (Int.natAbs_dvd_natAbs.mpr hdiv)
  rw [Int.natAbs_pow, Int.natAbs_natCast] at lower
  have upper : (x 0 * x 2 - (x 1) ^ 2).natAbs ≤ 2 * M ^ 2 := by
    refine (Int.natAbs_sub_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_pow, two_mul, pow_two M]
    exact Nat.add_le_add (Nat.mul_le_mul (hx 0 (by omega)) (hx 2 (by omega)))
      (by rw [pow_two]; exact Nat.mul_le_mul (hx 1 (by omega)) (hx 1 (by omega)))
  apply (lower.trans upper).not_gt
  calc
    2 * M ^ 2 < 4 * M ^ 2 := Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos hM _)
    _ ≤ 4 * (2 ^ M) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left M.lt_two_pow_self.le _)
    _ = 2 ^ (2 * M + 2) := by rw [pow_add, Nat.mul_comm 2 M, pow_mul]; ring
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    _ ≤ d ^ m := Nat.pow_le_pow_left hd _

end ArithmeticJets.RankTwo
