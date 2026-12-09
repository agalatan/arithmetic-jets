module

public import ArithmeticJets.SharpMordell.Nested
public import ArithmeticJets.SharpMordell.Pointed
public import ArithmeticJets.SharpMordell.Reduction

/-!
# Reduction of the Sharp Mordell specification

The residual statements below are exactly the geometric and arithmetic inputs still used.
All height predicates, bounds and quantifiers are those of the supplied specification.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic.SmoothCurve Arithmetic.MilnorWood

/-- The diagonal divisor-form estimates imply both nested versions. -/
theorem divisor_forms_of_ack (h : DivisorAckermannBounds) : DivisorForms := by
  intro s n
  constructor
  · intro hn hs
    have le : ack 16 (s + 5) ≤ nestedBound 24 s :=
      (ack_mono_left _ (by omega : 16 ≤ 19)).trans (ack_le_nested 24 s)
    exact divisor_forms_mono ((h s n).1 hn hs) (add_le_add (Nat.cast_le.mpr le) le_rfl)
  · intro g hg hs
    exact divisor_forms_mono ((h s n).2 g hg hs)
      (add_le_add (Nat.cast_le.mpr (ack_le_nested 23 s)) le_rfl)

/-- Enlarge only the additive term in the diagonal estimate. -/
theorem sharp_disc_mono {G H : ℕ → ℕ} (h : SharpMordellDisc G) (le : ∀ s, G s ≤ H s) :
    SharpMordellDisc H := by
  intro s F _ _ P hr hg hs
  exact (h s F P hr hg hs).trans (add_le_add le_rfl (Nat.cast_le.mpr (le s)))

/-- The geometric hypotheses are separated from the quantitative inequalities. -/
def Geometry : Prop :=
  Complete ∧ SplittingProperties ∧ FiniteBad ∧ PsiFibre ∧ WeilOfDiscs ∧ DiscsOfWeil

/-- Only the bounds themselves remain in the two ring statements. -/
def Estimates : Prop :=
  (DiscMordell fun s ↦ ack 19 (s + 5)) ∧ HeightAckermannBounds ∧ CanonicalAckermannBounds ∧
  DivisorAckermannBounds ∧
  (∀ s g : ℕ, 0 < g → g ≤ s → PointHeightAt g s (1 / (s + 1)) (nestedBound 22 s)) ∧
  PairHeightWith (nestedBound 23)

/-- A reduction of the entire conjunction, keeping the original numerical constants. -/
theorem statement_iff : Statement ↔ Geometry ∧ Estimates := by
  constructor
  · rintro ⟨_, ⟨_, _, bad⟩, ⟨cover, _⟩, ⟨_, _, hi, _⟩, ⟨_, dm, ht, ca, da⟩,
      ⟨lo, fibre, _⟩, ⟨_, _, split⟩, ⟨_, pt⟩, _, pair⟩
    exact ⟨⟨cover, split, bad, fibre, lo, hi⟩, dm, ht, ca, da, pt, pair⟩
  rintro ⟨⟨cover, split, bad, fibre, lo, hi⟩, dm, ht, ca, da, pt, pair⟩
  have least := least_of_comparisons cover lo hi
  have hd := disc_is_psi lo hi
  have cmp := comparable_of_disc hd
  have one := psi_of_one split cmp
  have sharp := sharp_disc least dm
  have nested := sharp_disc_mono sharp (ack_le_nested 24)
  have hall := all_with_of_disc cover hd sharp
  have qualitative := all_of_all_with hall
  exact ⟨⟨explicit_of_disc hd sharp, hall⟩, ⟨psi_exists cover split hd, qualitative, bad⟩,
    ⟨cover, cmp, one, all_with_of_disc cover hd nested⟩, ⟨hd, nested, hi, least⟩,
    ⟨fun g n hn hg h hh ↦ hall g n hn hg h (one g n hn hg h hh), dm, ht, ca, da⟩,
    ⟨lo, fibre, fun g n r hn hr hg ε he h hh ↦
      qualitative g n r hn hr hg ε he h (one g n hn hg h hh)⟩,
    ⟨pointed_of_disc dm lo split, divisor_forms_of_ack da, split⟩,
    ⟨nested_computable 22, pt⟩, nested_computable 23, pair⟩

end SharpMordellConjecture
