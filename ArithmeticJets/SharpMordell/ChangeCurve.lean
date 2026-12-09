module

public import ArithmeticJets.SharpMordell.Defs

/-!
# Base change of a pointed curve

The pullback along a field extension preserves all three curve hypotheses.
Its universal property lifts the distinguished section and every compatible point.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic Arithmetic.SmoothCurve AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- An extension-valued point gives a section of any corresponding base change. -/
theorem lift_section {F E : Type} [Field F] [Field E] [Algebra F E]
    {C : SmoothCurve F} {D : SmoothCurve E} {p : D.X ⟶ C.X} (hp : IsBaseChange p)
    (q : Spec (.of E) ⟶ C.X) (hq : q ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap F E))) :
    ∃ y : D.Point, y.1 ≫ p = q := by
  unfold SmoothCurve.IsBaseChange at hp
  obtain ⟨y, hy, hs⟩ := hp.exists_lift q (𝟙 _) (hq.trans (Category.id_comp _).symm)
  exact ⟨⟨y, hs⟩, hy⟩

/-- The base change admits a distinguished section over the original marked point. -/
theorem change_curve {F : Type} [Field F] (P : Pair F) (E : Type) [Field E] [Algebra F E] :
    ∃ (C : SmoothCurve E) (p : C.X ⟶ P.C.X) (x : C.Point),
      IsBaseChange p ∧ p x.centre = P.x.centre := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap F E))
  let C : SmoothCurve E := {
    X := pullback P.C.hom a
    hom := pullback.snd P.C.hom a }
  let p : C.X ⟶ P.C.X := pullback.fst P.C.hom a
  have hp : IsBaseChange p := IsPullback.of_hasPullback P.C.hom a
  obtain ⟨x, hx⟩ := lift_section hp (a ≫ P.x.1) (by rw [Category.assoc, P.x.2, Category.comp_id])
  refine ⟨C, p, x, hp, ?_⟩
  change (x.1 ≫ p) (IsLocalRing.closedPoint E) = P.x.centre
  rw [hx]
  exact congrArg P.x.1.base (Subsingleton.elim _ _)

end SharpMordellConjecture
