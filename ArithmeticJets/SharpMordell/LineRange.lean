module

public import ArithmeticJets.SharpMordell.CubicLine
public import ArithmeticJets.SharpMordell.LineSmall

/-!
# Low degrees in the Sharp Mordell line estimates

With nonnegative coefficients only the positive-height cases need to be tested.
The first remaining case is a projective triple in one affine coordinate.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic Arithmetic.SmoothCurve Arithmetic.MilnorWood NumberField
open ArithmeticJets.DifferenceHeight

/-- The normalized cubic chart is equivalent to the entire degree-three estimate. -/
theorem line_height_three_iff {r : ℕ} {a b B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B) :
    LineHeightWith 3 r a b B ↔ CubicLineWith r a b B := by
  constructor
  · intro h F E _ _ _ _ _ P u f α S hr hp hf hg hi
    have he := three_normalized α (hi.ne (by omega : (1 : Fin 3) ≠ 0))
    exact (congrArg (fun t : ℝ ↦ t / (Module.finrank F E : ℝ)) he.symm).trans_le
      (h F E P u f α S hr hp hf hg)
  · intro h F E _ _ _ _ _ P u f α S hr hp hf hg
    by_cases hz : diffHeight α = 0
    · rw [hz, zero_div]
      exact line_bound_nonneg S ha hb hB
    have hi := cubic_injective α hz
    have he := three_normalized α (hi.ne (by omega : (1 : Fin 3) ≠ 0))
    exact (congrArg (fun t : ℝ ↦ t / (Module.finrank F E : ℝ)) he).trans_le
      (h F E P u f α S hr hp hf hg hi)

/-- The line estimates up to any cutoff reduce to the cubic chart and degrees at least four. -/
theorem line_range_iff (s r : ℕ) {a b B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B) :
    (∀ n ≤ s, LineHeightWith n r a b B) ↔
      (3 ≤ s → CubicLineWith r a b B) ∧ (∀ n, 4 ≤ n → n ≤ s → LineHeightWith n r a b B) := by
  constructor
  · exact fun h ↦ ⟨fun hs ↦ (line_height_three_iff ha hb hB).mp (h 3 hs), fun n _ ↦ h n⟩
  · rintro ⟨hc, hh⟩ n hn
    rcases (show n ≤ 2 ∨ n = 3 ∨ 4 ≤ n by omega) with hl | rfl | hl
    · exact line_height_small hl ha hb hB
    · exact (line_height_three_iff ha hb hB).mpr (hc hn)
    · exact hh n hl hn

/-- The exact diagonal clause of HeightAckermannBounds, with both coefficients unchanged. -/
theorem diagonal_line_iff (s : ℕ) :
    (∀ n ≤ s, LineHeightWith n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5))) ↔
      (3 ≤ s → CubicLineWith s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5))) ∧
      (∀ n, 4 ≤ n → n ≤ s →
        LineHeightWith n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5))) :=
  line_range_iff s s (by positivity) (by positivity) (Nat.cast_nonneg _)

end SharpMordellConjecture
