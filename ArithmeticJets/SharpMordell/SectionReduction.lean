module

public import ArithmeticJets.SharpMordell.Defs
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Reduction of a single rational section

The valuative criterion extends a rational point over a proper model.
The extended section is a closed immersion and its generic fiber is the original point.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic Arithmetic.SmoothCurve AlgebraicGeometry CategoryTheory

/-- A rational point on a curve with good reduction gives a singleton with étale reduction. -/
theorem section_reduction {F : Type} [Field F] {C : SmoothCurve F} (x : C.Point)
    (O : ValuationSubring F) (h : C.HasGoodReduction O) :
    C.HasEtaleReduction {x.centre} O := by
  obtain ⟨𝒳, t, i, hs, hp, hi⟩ := h
  let b := Spec.map (CommRingCat.ofHom O.subtype)
  have hv : ValuativeCriterion.Existence t := by
    have hu : UniversallyClosed t := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at hu
    exact hu.1
  have hw : (x.1 ≫ i) ≫ t = b ≫ 𝟙 _ := by
    rw [Category.assoc, hi.w, ← Category.assoc, x.2, Category.id_comp, Category.comp_id]
  obtain ⟨z, hz, ht⟩ :=
    (hv { R := O, K := F, i₁ := x.1 ≫ i, i₂ := 𝟙 _, commSq := ⟨hw⟩ }).exists_lift
  change b ≫ z = x.1 ≫ i at hz
  change z ≫ t = 𝟙 _ at ht
  have : IsClosedImmersion (z ≫ t) := by
    rw [ht]
    infer_instance
  refine ⟨𝒳, _, t, i, z, hs, hp, hi, IsClosedImmersion.of_comp z t, ?_, ?_⟩
  · rw [ht]
    infer_instance
  have houter : IsPullback b (x.1 ≫ C.hom) (z ≫ t) b := by
    rw [x.2, ht]
    exact IsPullback.of_id_snd
  have hpb : IsPullback b x.1 z i := IsPullback.of_bot houter hz hi
  ext y
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨u, _, hu⟩ := Scheme.exists_preimage_of_isPullback hpb a y ha
    exact hu.symm.trans (congrArg x.1.base (Subsingleton.elim u (IsLocalRing.closedPoint F)))
  · rintro rfl
    refine ⟨b (IsLocalRing.closedPoint F), ?_⟩
    exact congrArg (fun f : Spec (.of F) ⟶ 𝒳 ↦ f (IsLocalRing.closedPoint F)) hz

end SharpMordellConjecture
