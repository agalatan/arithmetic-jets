-- ArithmeticJets/SignGapBound.lean
module

public import ArithmeticJets.SkolemProblem
public import Mathlib.Tactic

/-! # The uniform sign window fits in the archived Skolem threshold -/

@[expose] public section
namespace ArithmeticJets.SignGap

open ArithmeticJets.ExplicitBounds

/-- Two of the seven exponential iterations suffice, including the final block
of length `k` needed to recover the initial state. -/
theorem window_le_signs (k H : ℕ) :
    k * (2 * (4 * (2 ^ k * (1 + k * H)) ^ (k - 1))) + k ≤ signsExplicit k H := by
  let z := k.factorial + H + 490
  have hsum : k + H + 8 ≤ z := by
    have := Nat.self_le_factorial k
    unfold z
    omega
  have square (n : ℕ) (hn : 8 ≤ n) : 2 * n * n + n + 4 ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n h ih =>
      rw [pow_succ]
      nlinarith
  have hz : z ≤ 2 ^ z := Nat.lt_two_pow_self.le
  have hb : 2 ^ k * (1 + k * H) ≤ 2 ^ (2 * z) := by
    rw [two_mul, pow_add]
    refine Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) (by omega)) ?_
    apply le_trans _ (square z (by omega))
    nlinarith [Nat.mul_self_le_mul_self (show k + H ≤ z by omega)]
  have hp := Nat.pow_le_pow_right (n := 2 ^ (2 * z)) (by positivity) (show k - 1 ≤ z by omega)
  let f : ℕ → ℕ := fun x ↦ 2 ^ x
  have grow (r n : ℕ) : n ≤ f^[r] n := by
    induction r with
    | zero => exact le_rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Nat.lt_two_pow_self.le
  calc
    _ ≤ k * (2 ^ 4 * (2 ^ k * (1 + k * H)) ^ (k - 1)) := by
      rw [← mul_add_one]
      apply Nat.mul_le_mul_left
      have : 0 < (2 ^ k * (1 + k * H)) ^ (k - 1) := by positivity
      omega
    _ ≤ 2 ^ z * (2 ^ 4 * (2 ^ (2 * z)) ^ z) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hb _).trans hp))
    _ = 2 ^ (z + (4 + 2 * z * z)) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2 ^ (2 ^ z) := by
      apply Nat.pow_le_pow_right (by positivity)
      simpa only [add_comm, add_left_comm, add_assoc] using square z (by omega)
    _ ≤ f^[5] (f^[2] z) := grow 5 (f^[2] z)
    _ = signsExplicit k H := by rw [← Function.iterate_add_apply]; rfl

end ArithmeticJets.SignGap
