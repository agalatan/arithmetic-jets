module

public import ArithmeticJets.SharpMordell.ChangeCurve
public import ArithmeticJets.SharpMordell.CommonField
public import ArithmeticJets.SharpMordell.SplitDegree

/-!
# Rationality of the support after base change

For a point over a closed mark, use its own residue field as test field.
If every residue embedding of the mark descends, the pullback property
identifies this test point with the extension of a rational section.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic Arithmetic.SmoothCurve AlgebraicGeometry CategoryTheory Module

variable {F M : Type} [Field F] [Field M] [Algebra F M]

/-- Every point over a mark with the full number of residue embeddings is rational. -/
theorem rational_over_mark {C : SmoothCurve F} {D : SmoothCurve M} {p : D.X ⟶ C.X}
    (hp : IsBaseChange p) (z : D.X) (hc : IsClosed {p z})
    (h : let : Algebra F (C.X.residueField (p z)) :=
           Algebra.compHom _ ((C.X.Γevaluation (p z)).hom.comp ((Scheme.ΓSpecIso (.of F)).inv ≫
             C.hom.appTop).hom)
         Nat.card (C.X.residueField (p z) →ₐ[F] M) = finrank F (C.X.residueField (p z))) :
    ∃ y : D.Point, y.centre = z := by
  let : Algebra F (C.X.residueField (p z)) :=
    Algebra.compHom _ ((C.X.Γevaluation (p z)).hom.comp ((Scheme.ΓSpecIso (.of F)).inv ≫
      C.hom.appTop).hom)
  have he : C.hom.residueDegree (p z) = finrank F (C.X.residueField (p z)) :=
    C.hom.residueDegree_eq_finrank (p z)
  have : Module.Finite F (C.X.residueField (p z)) :=
    Module.finite_of_finrank_pos (he ▸ closed_residue_degree_pos C (p z) hc)
  let L := D.X.residueField z
  let : Algebra M L :=
    Algebra.compHom _ ((D.X.Γevaluation z).hom.comp ((Scheme.ΓSpecIso (.of M)).inv ≫
      D.hom.appTop).hom)
  let : Algebra F L := Algebra.compHom L (algebraMap F M)
  have : IsScalarTower F M L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let a := Spec.map (CommRingCat.ofHom (algebraMap F M))
  let b := Spec.map (CommRingCat.ofHom (algebraMap M L))
  let t := D.X.fromSpecResidueField z
  have ht : t ≫ D.hom = b := residue_structure_map D z
  have hb : b ≫ a = Spec.map (CommRingCat.ofHom (algebraMap F L)) := by
    rw [IsScalarTower.algebraMap_eq F M L, CommRingCat.ofHom_comp, Spec.map_comp]
  have pb : IsPullback p D.hom C.hom a := hp
  have hw : (t ≫ p) ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap F L)) := by
    rw [Category.assoc, pb.w, ← Category.assoc, ht, hb]
  have hz : (t ≫ p) (IsLocalRing.closedPoint L) = p z :=
    congrArg p.base (Scheme.fromSpecResidueField_apply z _)
  obtain ⟨f, hf⟩ := (residuePointEquiv (L := L) C (p z)).surjective ⟨t ≫ p, hw, hz⟩
  obtain ⟨e, rfl⟩ := embeddings_descend (M := M) h f
  let q := residuePointEquiv (L := M) C (p z) e
  obtain ⟨y, hy⟩ := lift_section hp q.1 q.2.1
  have hq : b ≫ q.1 = t ≫ p := by
    change b ≫ Spec.map (CommRingCat.ofHom e.toRingHom) ≫ C.X.fromSpecResidueField (p z) = _
    rw [← Category.assoc, ← Spec.map_comp]
    exact congrArg Subtype.val hf
  have lift : b ≫ y.1 = t := by
    apply pb.hom_ext
    · rw [Category.assoc, hy, hq]
    · rw [Category.assoc, y.2, Category.comp_id, ht]
  refine ⟨y, ?_⟩
  calc
    y.centre = (b ≫ y.1) (IsLocalRing.closedPoint L) :=
      congrArg y.1.base (Subsingleton.elim _ _)
    _ = z := by rw [lift]; exact Scheme.fromSpecResidueField_apply z _

end SharpMordellConjecture
