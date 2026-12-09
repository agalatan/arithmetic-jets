-- ArithmeticJets/ZeroBlock.lean
module

public import ArithmeticJets.SkolemProblem
import ArithmeticJets.SkolemClasses

/-! # A zero window determines an invertible linear recurrence -/

@[expose] public section

namespace ArithmeticJets.SignGap

open ArithmeticJets.ExplicitBounds

/-- A block of zeros of length equal to the order propagates in both directions.
No bound on the coefficients, height or root multiplicities is needed. -/
theorem zero_block {k : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ} (h : IsLinearRecurrence a u)
    (ha : (recurrenceCharPoly a).coeff 0 ≠ 0) (m : ℕ)
    (hz : ∀ i < k, u (m + i) = 0) : ∀ n, u n = 0 := by
  induction m with
  | zero =>
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < k
      · simpa using hz n hn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hn)
      rw [h j]
      exact Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _
        (ih (j + i) (Nat.add_lt_add_left i.isLt j))
  | succ m ih =>
    apply ih
    rintro (_ | i) hi
    · let j : Fin k := ⟨0, hi⟩
      have hj : a j ≠ 0 :=
        SkolemPositivity.Arithmetic.Roth.Positivity.first_coeff (a := a) ha j rfl
      have hs := h m
      rw [Finset.sum_eq_single j] at hs
      · have ht : u (m + k) = 0 := by
          simpa only [show m + 1 + (k - 1) = m + k by omega] using hz (k - 1) (by omega)
        exact (mul_eq_zero.mp (hs.symm.trans ht)).resolve_left hj
      · intro l _ hl
        have hp : l.val ≠ 0 := fun e ↦ hl (Fin.ext e)
        apply mul_eq_zero_of_right
        rw [show m + l.val = m + 1 + (l.val - 1) by omega]
        exact hz _ (by omega)
      · simp
    · rw [show m + i.succ = m + 1 + i by omega]
      exact hz i (by omega)

end ArithmeticJets.SignGap
