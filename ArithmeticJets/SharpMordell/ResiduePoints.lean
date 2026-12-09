module

public import ArithmeticJets.SharpMordell.Degree

/-!
# Points over a fixed center

For a field extension L/F, points with center x above the given map to Spec F
correspond to F-algebra embeddings of the residue field at x into L.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic Arithmetic.SmoothCurve AlgebraicGeometry CategoryTheory

/-- The structure map on the residue field is the evaluation of constants. -/
theorem residue_structure_map {F : Type} [Field F] (C : SmoothCurve F) (x : C.X) :
    C.X.fromSpecResidueField x ≫ C.hom =
      Spec.map ((Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.Γevaluation x) := by
  rw [← C.hom.residueFieldIsoOfField_inv_residueFieldMap, Spec.map_comp,
    ← C.hom.SpecMap_residueFieldMap_fromSpecResidueField]
  congr 1
  rw [Scheme.Spec.residueFieldIsoOfField_inv, Scheme.fromSpecResidueField,
    Spec.fromSpecStalk_eq, ← Spec.map_comp, Category.assoc]
  rfl

/-- Field-valued points with a given center and structure map are precisely residue embeddings. -/
noncomputable def residuePointEquiv {F L : Type} [Field F] [Field L] [Algebra F L]
    (C : SmoothCurve F) (x : C.X) :
    let : Algebra F (C.X.residueField x) :=
      Algebra.compHom _ ((C.X.Γevaluation x).hom.comp ((Scheme.ΓSpecIso (.of F)).inv ≫
        C.hom.appTop).hom)
    (C.X.residueField x →ₐ[F] L) ≃
      {q : Spec (.of L) ⟶ C.X // q ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap F L)) ∧
        q (IsLocalRing.closedPoint L) = x} := by
  let : Algebra F (C.X.residueField x) :=
    Algebra.compHom _ ((C.X.Γevaluation x).hom.comp ((Scheme.ΓSpecIso (.of F)).inv ≫
      C.hom.appTop).hom)
  let point (e : C.X.residueField x →ₐ[F] L) :=
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ C.X.fromSpecResidueField x
  have over (e : C.X.residueField x →ₐ[F] L) :
      point e ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap F L)) := by
    unfold point
    rw [Category.assoc, residue_structure_map, ← Spec.map_comp, Spec.map_inj]
    exact CommRingCat.hom_ext (RingHom.ext fun a ↦ e.commutes a)
  have center (e : C.X.residueField x →ₐ[F] L) :
      point e (IsLocalRing.closedPoint L) = x :=
    Scheme.fromSpecResidueField_apply x
      (Spec.map (CommRingCat.ofHom e.toRingHom) (IsLocalRing.closedPoint L))
  refine Equiv.ofBijective (fun e ↦ ⟨point e, over e, center e⟩) ⟨?_, ?_⟩
  · intro e f hef
    have h : point e = point f := congrArg Subtype.val hef
    unfold point at h
    rw [cancel_mono, Spec.map_inj] at h
    exact AlgHom.ext fun a ↦ congrArg (fun r : C.X.residueField x ⟶ CommRingCat.of L ↦ r a) h
  · rintro ⟨q, hq, hx⟩
    obtain ⟨u, hu⟩ : ∃ u : C.X.residueField x ⟶ CommRingCat.of L,
        Spec.map u ≫ C.X.fromSpecResidueField x = q := by
      rw [← hx]
      exact ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L C.X q⟩
    rw [← hu, Category.assoc, residue_structure_map, ← Spec.map_comp, Spec.map_inj] at hq
    let e : C.X.residueField x →ₐ[F] L :=
      { toRingHom := u.hom
        commutes' := fun a ↦ congrArg (fun r : CommRingCat.of F ⟶ CommRingCat.of L ↦ r a) hq }
    exact ⟨e, Subtype.ext hu⟩

end SharpMordellConjecture
