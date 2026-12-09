module

public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Tactic.Ring

/-!
# Primitive recursive arithmetic on integer recurrence states

The integer encoding sends `n` to `2 * n` and `-(n + 1)` to `2 * n + 1`. Extract the
positive and negative parts, do arithmetic on naturals, and reconstruct their difference.
-/

@[expose] public section

namespace ArithmeticJets.ExplicitBounds

open Encodable

/-- Rounding half the code up gives the absolute value. -/
theorem primrec_natAbs : Primrec Int.natAbs := by
  refine (Primrec.nat_div.comp (Primrec.succ.comp Primrec.encode) (.const 2)).of_eq ?_
  rintro (n | n)
  · change (2 * n + 1) / 2 = n
    omega
  · change (2 * n + 1 + 1) / 2 = n + 1
    omega

/-- Even codes give precisely the nonnegative integers. -/
theorem primrec_int_toNat : Primrec Int.toNat := by
  have heven : PrimrecPred fun z : ℤ ↦ encode z % 2 = 0 :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (.const 2)) (.const 0)
  refine (Primrec.ite heven primrec_natAbs (.const 0)).of_eq ?_
  rintro (n | n)
  · change (if 2 * n % 2 = 0 then n else 0) = n
    split <;> omega
  · change (if (2 * n + 1) % 2 = 0 then n + 1 else 0) = 0
    split <;> omega

theorem primrec_int_neg_toNat : Primrec fun z : ℤ ↦ (-z).toNat := by
  refine (Primrec.nat_sub.comp primrec_natAbs primrec_int_toNat).of_eq ?_
  intro z
  rw [← Int.toNat_add_toNat_neg_eq_natAbs, Nat.add_sub_cancel_left]

/-- The two truncated differences encode the two possible signs of the result. -/
theorem primrec_int_sub_nat : Primrec₂ fun a b : ℕ ↦ (a : ℤ) - b := by
  apply Primrec₂.encode_iff.mp
  have h : Primrec₂ fun a b : ℕ ↦ 2 * (a - b) + (2 * (b - a) - 1) :=
    Primrec.nat_add.comp₂ (Primrec.nat_double.comp₂ Primrec.nat_sub)
      (Primrec.pred.comp₂ (Primrec.nat_double.comp₂ Primrec.nat_sub.swap))
  refine h.of_eq ?_
  intro a b
  generalize he : (a : ℤ) - b = z
  cases z with
  | ofNat n =>
    change (a : ℤ) - b = n at he
    change 2 * (a - b) + (2 * (b - a) - 1) = 2 * n
    omega
  | negSucc n =>
    change (a : ℤ) - b = -((n : ℤ) + 1) at he
    change 2 * (a - b) + (2 * (b - a) - 1) = 2 * n + 1
    omega

theorem primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  refine (primrec_int_sub_nat.comp₂
    (Primrec.nat_add.comp₂ (primrec_int_toNat.comp₂ .left) (primrec_int_toNat.comp₂ .right))
    (Primrec.nat_add.comp₂ (primrec_int_neg_toNat.comp₂ .left)
      (primrec_int_neg_toNat.comp₂ .right))).of_eq ?_
  intro x y
  omega

theorem primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have xpos : Primrec₂ fun x (_ : ℤ) ↦ Int.toNat x := primrec_int_toNat.comp₂ .left
  have xneg : Primrec₂ fun x (_ : ℤ) ↦ Int.toNat (-x) := primrec_int_neg_toNat.comp₂ .left
  refine (primrec_int_sub_nat.comp₂
    (Primrec.nat_add.comp₂ (Primrec.nat_mul.comp₂ xpos xpos.swap)
      (Primrec.nat_mul.comp₂ xneg xneg.swap))
    (Primrec.nat_add.comp₂ (Primrec.nat_mul.comp₂ xpos xneg.swap)
      (Primrec.nat_mul.comp₂ xneg xpos.swap))).of_eq ?_
  intro x y
  calc
    _ = ((x.toNat : ℤ) - (-x).toNat) * ((y.toNat : ℤ) - (-y).toNat) := by
      simp only [Function.swap, Nat.cast_add, Nat.cast_mul]
      ring
    _ = x * y := by rw [Int.toNat_sub_toNat_neg, Int.toNat_sub_toNat_neg]

end ArithmeticJets.ExplicitBounds
