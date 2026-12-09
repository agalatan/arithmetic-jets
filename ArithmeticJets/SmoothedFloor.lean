-- ArithmeticJets/SmoothedFloor.lean
module

public import ArithmeticJets

/-! # A finite test for signed sums of quadratic ramps -/

@[expose] public section
namespace ArithmeticJets.Smoothed

open Finset

/-- The quadratic weight summed over the first `q` positive multiples of `d`. -/
theorem ramp_sum (d n q : ℕ) :
    (∑ j ∈ Icc 1 q, ((n : ℝ) ^ 2 - ((d : ℝ) * j) ^ 2)) =
      (q : ℝ) * n ^ 2 - (d : ℝ) ^ 2 * q * (q + 1) * (2 * q + 1) / 6 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ q + 1), ih]
    push_cast
    ring

/-- The constant `1/6` is attained whenever `d` divides `n`. -/
theorem ramp_error {d n : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    |(∑ j ∈ Icc 1 (n / d), ((n : ℝ) ^ 2 - ((d : ℝ) * j) ^ 2)) -
      ((2 : ℝ) * n ^ 3 / (3 * d) - (n : ℝ) ^ 2 / 2)| ≤ (d : ℝ) * n / 6 := by
  let r : ℝ := ↑(n % d)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hrd : r < (d : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt n hd)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hn : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hdecomp : (n : ℝ) = r + (d : ℝ) * ↑(n / d) := by
    dsimp [r]
    exact_mod_cast (Nat.mod_add_div n d).symm
  have hbound : r * (d - r) * (6 * n + d - 2 * r) ≤ 2 * (d : ℝ) ^ 2 * n := by
    calc
      _ ≤ ((d : ℝ) ^ 2 / 4) * (8 * n) := by
        apply mul_le_mul _ _ (by linarith) (by positivity)
        · nlinarith [sq_nonneg ((d : ℝ) - 2 * r)]
        · linarith
      _ = _ := by ring
  have hpos : 0 ≤ r * (d - r) * (6 * n + d - 2 * r) :=
    mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hrd.le)) (by linarith)
  have h6 : (0 : ℝ) < 6 * d := by positivity
  rw [ramp_sum, ← mul_le_mul_iff_right₀ h6, ← abs_of_pos h6, ← abs_mul, abs_of_pos h6,
    abs_le]
  have hid :
      6 * (d : ℝ) * (↑(n / d) * n ^ 2 - (d : ℝ) ^ 2 * ↑(n / d) * (↑(n / d) + 1) *
        (2 * ↑(n / d) + 1) / 6 - (2 * n ^ 3 / (3 * d) - (n : ℝ) ^ 2 / 2)) =
      -(d : ℝ) ^ 2 * n + r * (d - r) * (6 * n + d - 2 * r) := by
    rw [hdecomp]
    field_simp
    ring
  rw [hid]
  constructor <;> linarith

/-- A sufficient tail test for signed coefficients on a finite support. -/
theorem ramp_tail {s : Finset ℕ} {a : ℕ → ℝ} {Q : ℝ} {N n : ℕ}
    (hs : ∀ d ∈ s, 0 < d ∧ d ≤ N) (hQ : 0 ≤ Q)
    (hz : ∑ d ∈ s, a d / d = 0)
    (hM : 0 ≤ Q + (∑ d ∈ s, a d) / 2)
    (htail : (∑ d ∈ s, |a d| * d) / 6 + Q ≤ (Q + (∑ d ∈ s, a d) / 2) * N)
    (hn : N ≤ n) (hn1 : 1 ≤ n) :
    ∑ d ∈ s, a d * (∑ j ∈ Icc 1 (n / d), ((n : ℝ) ^ 2 - ((d : ℝ) * j) ^ 2)) ≤
      Q * ((n : ℝ) ^ 2 - 1) := by
  calc
    _ ≤ ∑ d ∈ s, (a d / d * (2 * (n : ℝ) ^ 3 / 3) - a d * ((n : ℝ) ^ 2 / 2) +
        |a d| * d * ((n : ℝ) / 6)) := by
      refine sum_le_sum fun d hd ↦ ?_
      obtain ⟨hd0, hdN⟩ := hs d hd
      have he := mul_le_mul_of_nonneg_left (ramp_error hd0 (hdN.trans hn)) (abs_nonneg (a d))
      rw [← abs_mul] at he
      have helper : a d * ((2 : ℝ) * n ^ 3 / (3 * d) - (n : ℝ) ^ 2 / 2) =
          a d / d * (2 * (n : ℝ) ^ 3 / 3) - a d * ((n : ℝ) ^ 2 / 2) := by ring
      rw [← helper]
      linarith only [(abs_le.mp he).2]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ← sum_mul, hz]
      have hscale := htail.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hM)
      have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith only [mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg n),
        mul_le_mul_of_nonneg_left hn' hQ]

/-- Six times the combined ramp at `n` for weights `d * z d`. -/
def rampSix (z : ℕ → ℤ) (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
    let d := k + 1
    let q := n / d
    rampSix z n k + d * z d *
      ((6 * q * n * n : ℕ) - (↑(d * d * q * (q + 1) * (2 * q + 1)) : ℤ))

/-- The factor six clears the triangular sum of squares exactly. -/
theorem rampSix_eq (z : ℕ → ℤ) (n D : ℕ) :
    (rampSix z n D : ℝ) = 6 * ∑ d ∈ Icc 1 D, (d : ℝ) * z d *
      ∑ j ∈ Icc 1 (n / d), ((n : ℝ) ^ 2 - ((d : ℝ) * j) ^ 2) := by
  induction D with
  | zero => simp [rampSix]
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1), rampSix, Int.cast_add, ih, ramp_sum]
    generalize n / (k + 1) = q
    push_cast
    ring

/-- All positive integer endpoints up to and including `N`. -/
def checkRamps (z : ℕ → ℤ) (Q D N : ℕ) : Bool :=
  (List.range N).all fun k =>
    let n := k + 1
    Nat.beq (rampSix z n D - ↑(6 * Q * (n * n - 1))).toNat 0

theorem checkRamps_sound {z : ℕ → ℤ} {Q D N : ℕ} (h : checkRamps z Q D N = true)
    {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ N) :
    (∑ d ∈ Icc 1 D, (d : ℝ) * z d *
      ∑ j ∈ Icc 1 (n / d), ((n : ℝ) ^ 2 - ((d : ℝ) * j) ^ 2)) ≤
      Q * ((n : ℝ) ^ 2 - 1) := by
  have he := List.all_eq_true.mp h (n - 1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hn, Nat.beq_eq, Int.toNat_eq_zero, sub_nonpos] at he
  have hr := (Int.cast_le (R := ℝ)).mpr he
  rw [rampSix_eq] at hr
  have hsq : 1 ≤ n * n := Nat.mul_pos hn hn
  push_cast [Nat.cast_sub hsq] at hr
  linarith

end ArithmeticJets.Smoothed
