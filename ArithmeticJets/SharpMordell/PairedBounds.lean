module

public import ArithmeticJets.SharpMordell.EmptyPair

/-!
# Two redundant unmarked height estimates

The pair and pole bounds are indexed by all admissible support degrees,
including zero. Their degree-zero instances give both unmarked bounds at
the original constants, without increasing the diagonal parameter.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic.SmoothCurve Arithmetic.MilnorWood

/-- Only line, pair and pole estimates are needed in this part of the specification. -/
def PairedBounds : Prop := ∀ s : ℕ,
  (∀ n ≤ s, LineHeightWith n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5))) ∧
  ∀ g, 0 < g → ∀ n, g + n ≤ s →
    PairHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5)) ∧
    PoleHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

/-- Specializing at zero loses neither the degree budget nor the additive constants. -/
theorem height_bounds_iff_paired : HeightAckermannBounds ↔ PairedBounds := by
  constructor
  · exact fun h s ↦ ⟨(h s).1, fun g hg ↦ ((h s).2 g hg).2⟩
  · intro h s
    refine ⟨(h s).1, fun g hg ↦ ⟨fun hs ↦ ?_, (h s).2 g hg⟩⟩
    obtain ⟨pair, pole⟩ := (h s).2 g hg 0 hs
    exact ⟨pair_zero_iff.mp pair, pole_zero_iff.mp pole⟩

/-- The full archived conjunction with the unmarked estimates eliminated. -/
theorem statement_iff_paired :
    Statement ↔ Geometry ∧ PairedBounds ∧ DivisorAckermannBounds ∧
      (∀ s g : ℕ, 0 < g → g ≤ s → PointHeightAt g s (1 / (s + 1)) (nestedBound 22 s)) ∧
      PairHeightWith (nestedBound 23) := by
  rw [statement_iff_four_estimates, FourEstimates, height_bounds_iff_paired]

end SharpMordellConjecture
