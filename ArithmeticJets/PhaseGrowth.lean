-- ArithmeticJets/PhaseGrowth.lean
module

public import Mathlib.Tactic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Basic.Real.Basic

/-! # A polynomial search length for a phase box with small relative boundary -/

@[expose] public section
namespace ArithmeticJets.PhaseBox

def boxSize (k L : ℕ) := (2 * (k + 1) * L) ^ 2

theorem boxSize_pos (k L : ℕ) (hL : 0 < L) : 0 < boxSize k L := by
  unfold boxSize
  positivity

/-- Each L steps at growth factor 1 + 1/L at least double the cardinality.
Writing J = t², the polynomial bound (J+1)^k costs at most 2tk doublings. -/
theorem box_growth (k L : ℕ) (hL : 0 < L) :
    ((boxSize k L : ℝ) + 1) ^ k < (1 + 1 / (L : ℝ)) ^ boxSize k L := by
  let t := 2 * (k + 1) * L
  have ht : 0 < t := by unfold t; positivity
  have he : boxSize k L + 1 ≤ (2 ^ t) ^ 2 :=
    (show t ^ 2 + 1 ≤ (t + 1) ^ 2 by nlinarith).trans
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)) _)
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have hd : (2 : ℝ) ≤ (1 + 1 / (L : ℝ)) ^ L := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / L by linarith [one_div_pos.mpr hl]) L
    rwa [mul_one_div_cancel hl.ne', one_add_one_eq_two] at this
  have hstep : L * (t * 2 * k) < boxSize k L := by
    calc
      _ = t * (2 * k * L) := by ring
      _ < t * t := Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_right (by omega) hL) ht
      _ = _ := (sq t).symm
  calc
    _ ≤ (((2 : ℝ) ^ t) ^ 2) ^ k :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast he) _
    _ = (2 : ℝ) ^ (t * 2 * k) := by rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc t 2 k]
    _ ≤ ((1 + 1 / (L : ℝ)) ^ L) ^ (t * 2 * k) := pow_le_pow_left₀ (by norm_num) hd _
    _ = (1 + 1 / (L : ℝ)) ^ (L * (t * 2 * k)) := (pow_mul _ _ _).symm
    _ < _ := pow_lt_pow_right₀ (lt_add_of_pos_right _ (one_div_pos.mpr hl)) hstep

end ArithmeticJets.PhaseBox
