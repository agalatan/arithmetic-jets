module

public import ArithmeticJets.FueterSearch
public import ArithmeticJets.FueterExponents

/-!
# Testing odd-power collisions by reflected differences

A positive difference has a representative in a triangular half of the signed
box. The two sides of the collision equation can be enumerated independently.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.FueterPolya

/-- Positive power gaps in the signed box, represented on the side where x + y ≥ 0. -/
def positiveGaps (n R : ℕ) : Finset ℤ :=
  (Finset.Icc (1 : ℤ) R).biUnion fun x ↦
    (Finset.Icc (-x) (x - 1)).image fun y ↦ x ^ n - y ^ n

/-- Reflection in x + y = 0 preserves each odd power gap and keeps both endpoints in the box. -/
theorem mem_positiveGaps {n R : ℕ} (hn : Odd n) {t : ℤ} :
    t ∈ positiveGaps n R ↔
      ∃ x y : ℤ, |x| ≤ (R : ℤ) ∧ |y| ≤ (R : ℤ) ∧ y < x ∧ x ^ n - y ^ n = t := by
  simp only [positiveGaps, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, abs_le]
  constructor
  · rintro ⟨x, hx, y, hy, ht⟩
    exact ⟨x, y, by omega, by omega, by omega, ht⟩
  rintro ⟨x, y, hx, hy, hxy, ht⟩
  by_cases h : 0 ≤ x + y
  · exact ⟨x, by omega, y, by omega, ht⟩
  · refine ⟨-y, by omega, -x, by omega, ?_⟩
    rw [hn.neg_pow, hn.neg_pow, neg_sub_neg, ht]

end ArithmeticJets.FueterPolya
