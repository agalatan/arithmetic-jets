module

public import ArithmeticJets.SharpMordell.Defs

/-!
# Uniqueness of points over a rational centre

A rational section is a closed immersion. Pulling it back along a field-valued
point at its centre gives a nonempty closed subscheme of a field spectrum,
so the pullback projection is an isomorphism.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- A field-valued point at the centre of a section factors through that section. -/
theorem section_unique {F L : Type} [Field F] [Field L] (C : SmoothCurve F) (j : C.Point)
    (q : Spec (.of L) ⟶ C.X) (hq : q (IsLocalRing.closedPoint L) = j.centre) :
    q = (q ≫ C.hom) ≫ j.1 := by
  have : IsClosedImmersion j.1 := isClosedImmersion_of_comp_eq_id C.hom j.1 j.2
  obtain ⟨z, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := j.1)
    (IsLocalRing.closedPoint L) (IsLocalRing.closedPoint F) hq
  have : Nonempty ↑(pullback q j.1) := ⟨z⟩
  have : IsIso (pullback.fst q j.1) := isIso_of_isClosedImmersion_of_surjective _
  rw [← cancel_epi (pullback.fst q j.1), ← Category.assoc, ← Category.assoc,
    pullback.condition, Category.assoc _ j.1 C.hom, j.2, Category.comp_id]

/-- Two rational sections with the same centre agree. -/
theorem centre_injective {F : Type} [Field F] (C : SmoothCurve F) :
    Function.Injective (fun j : C.Point ↦ j.centre) := by
  intro j k h
  apply Subtype.ext
  exact (section_unique C k j.1 h).trans (by rw [j.2, Category.id_comp])

end SharpMordellConjecture
