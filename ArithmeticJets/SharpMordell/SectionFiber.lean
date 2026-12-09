module

public import ArithmeticJets.SharpMordell.Defs
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Fibers of rational sections after base change

Pulling a rational section back along a field extension gives a section whose
image is exactly the fiber over the original rational point.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic Arithmetic.SmoothCurve AlgebraicGeometry CategoryTheory

/-- The fiber of a base change over a rational point consists of one rational point. -/
theorem section_fiber {F E : Type} [Field F] [Field E] [Algebra F E]
    {C : SmoothCurve F} {C' : SmoothCurve E} {p : C'.X ⟶ C.X}
    (hp : IsBaseChange p) (j : C.Point) :
    ∃ q : C'.Point, ∀ z : C'.X, p z = j.centre ↔ z = q.centre := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap F E))
  change IsPullback p C'.hom C.hom b at hp
  have hs : IsPullback b (𝟙 _) (j.1 ≫ C.hom) b := by
    rw [j.2]
    exact IsPullback.of_id_snd
  have hw : (b ≫ j.1) ≫ C.hom = 𝟙 _ ≫ b := by rw [Category.assoc, hs.w]
  let q : C'.Point := ⟨hp.lift (b ≫ j.1) (𝟙 _) hw, hp.lift_snd _ _ _⟩
  have hq : IsPullback b q.1 j.1 p := IsPullback.of_bot' hs hp
  refine ⟨q, fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
  · obtain ⟨u, _, hu⟩ :=
      Scheme.exists_preimage_of_isPullback hq (IsLocalRing.closedPoint F) z hz.symm
    exact hu.symm.trans (congrArg q.1.base (Subsingleton.elim u (IsLocalRing.closedPoint E)))
  · rw [hz]
    have hcomp : q.1 ≫ p = b ≫ j.1 := hp.lift_fst _ _ _
    have h := congrArg (fun f : Spec (.of E) ⟶ C.X ↦ f (IsLocalRing.closedPoint E)) hcomp
    exact h.trans (congrArg j.1.base
      (Subsingleton.elim (b (IsLocalRing.closedPoint E)) (IsLocalRing.closedPoint F)))

end SharpMordellConjecture
