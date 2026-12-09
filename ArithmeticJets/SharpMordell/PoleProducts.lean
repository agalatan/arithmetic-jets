module

public import ArithmeticJets.SharpMordell.PoleGaps
public import ArithmeticJets.SharpMordell.PoleSplit

/-!
# Producing monic poles by multiplication

A subalgebra containing one normalized representative at every small positive
nongap also contains representatives at every higher pole order.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic.MilnorWood
open scoped LaurentSeries

/-- It suffices to realize the positive nongaps through twice the genus plus one. -/
theorem all_poles_of_small {F : Type} [Field F] {g : ℕ} {A B : Subalgebra F F⸨X⸩}
    (hA : IsPointedCurve g A)
    (hsmall : ∀ k : ℕ, 0 < k → k ≤ 2 * g + 1 → k ∉ {n : ℕ | ∀ f ∈ A, f.order ≠ -n} →
      ∃ y ∈ B, y.order = -(k : ℤ) ∧ y.leadingCoeff = 1)
    (k : ℕ) (hk : k ∉ {n : ℕ | ∀ f ∈ A, f.order ≠ -n}) :
    ∃ y ∈ B, y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hz : k = 0
    · subst k
      exact ⟨1, B.one_mem, by simp, HahnSeries.leadingCoeff_one⟩
    by_cases hb : k ≤ 2 * g + 1
    · exact hsmall k (Nat.pos_of_ne_zero hz) hb hk
    obtain ⟨i, j, _, hi, _, hj, hgi, hgj, he⟩ := split_pole_order hA.2.2 (lt_of_not_ge hb)
    obtain ⟨x, hx, hxo, hxc⟩ := ih i hi hgi
    obtain ⟨y, hy, hyo, hyc⟩ := ih j hj hgj
    refine ⟨x * y, B.mul_mem hx hy, ?_, ?_⟩
    · rw [HahnSeries.order_mul_of_ne_zero (by simp [hxc, hyc]), hxo, hyo, ← he,
        Nat.cast_add, neg_add]
    · rw [HahnSeries.leadingCoeff_mul, hxc, hyc, one_mul]

end SharpMordellConjecture
