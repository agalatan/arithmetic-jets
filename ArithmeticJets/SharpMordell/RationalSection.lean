module

public import ArithmeticJets.SharpMordell.Defs

/-!
# Sections through points of residue degree one

The map from the spectrum of the residue field to the base is an isomorphism
at a degree-one point. Its inverse gives the required rational section.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic AlgebraicGeometry CategoryTheory

/-- Every point of residue degree one is the centre of a rational section. -/
theorem section_of_degree_one {F : Type} [Field F] (C : SmoothCurve F) (y : C.X)
    (hy : C.hom.residueDegree y = 1) : ∃ j : C.Point, j.centre = y := by
  let := (C.hom.residueFieldMap y).hom.toAlgebra
  have : IsIso (C.hom.residueFieldMap y) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact (Algebra.finrank_eq_one_iff_bijective_algebraMap
      (F := (Spec (.of F)).residueField (C.hom y)) (E := C.X.residueField y)).mp hy
  have : IsClosedImmersion ((Spec (.of F)).fromSpecResidueField (C.hom y)) :=
    isClosed_singleton_iff_isClosedImmersion.mp isClosed_singleton
  have : IsIso ((Spec (.of F)).fromSpecResidueField (C.hom y)) :=
    isIso_of_isClosedImmersion_of_surjective _
  have : IsIso (C.X.fromSpecResidueField y ≫ C.hom) := by
    rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    infer_instance
  let j := inv (C.X.fromSpecResidueField y ≫ C.hom) ≫ C.X.fromSpecResidueField y
  have hj : j ≫ C.hom = 𝟙 _ := by
    unfold j
    rw [Category.assoc, IsIso.inv_hom_id]
  refine ⟨⟨j, hj⟩, ?_⟩
  exact C.X.fromSpecResidueField_apply y
    (inv (C.X.fromSpecResidueField y ≫ C.hom) (IsLocalRing.closedPoint F))

end SharpMordellConjecture
