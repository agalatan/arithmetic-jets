module

public import ArithmeticJets.SharpMordell.SectionUnique

/-!
# Geometric points of a supplied splitting

An extension-valued point lifts uniquely to the base change. Over the marked
support its lift has the centre of one of the listed rational sections, so it
factors through that section. The argument works over every further extension.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic Arithmetic.SmoothCurve AlgebraicGeometry CategoryTheory

variable {F E : Type} [Field F] [Field E] [Algebra F E]

/-- Points over the given map of fields. -/
abbrev FieldPoint (C : SmoothCurve F) (L : Type) [Field L] [Algebra F L] :=
  {q : Spec (.of L) ⟶ C.X // q ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap F L))}

/-- The indices of a splitting enumerate the extension-valued points on the support. -/
theorem split_points {P : Pair F} {n : ℕ} (σ : P.Split E n)
    (L : Type) [Field L] [Algebra E L] [Algebra F L] [IsScalarTower F E L] :
    ∃ f : Fin n → FieldPoint P.C L, Function.Injective f ∧
      Set.range f = (fun q : FieldPoint P.C L ↦ q.1 (IsLocalRing.closedPoint L)) ⁻¹'
        (P.Δ : Set P.C.X) := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap F E))
  let b := Spec.map (CommRingCat.ofHom (algebraMap E L))
  have hba : b ≫ a = Spec.map (CommRingCat.ofHom (algebraMap F L)) := by
    rw [IsScalarTower.algebraMap_eq F E L, CommRingCat.ofHom_comp, Spec.map_comp]
  have hp : IsPullback σ.p σ.C.hom P.C.hom a := σ.change
  let t (i : Fin n) := b ≫ (σ.y i).1
  have ht (i : Fin n) : t i ≫ σ.C.hom = b := by
    unfold t
    rw [Category.assoc, (σ.y i).2, Category.comp_id]
  have hit (i : Fin n) : t i (IsLocalRing.closedPoint L) = (σ.y i).centre :=
    congrArg (σ.y i).1.base (Subsingleton.elim _ _)
  let f : Fin n → FieldPoint P.C L := fun i ↦
    ⟨t i ≫ σ.p, by rw [Category.assoc, hp.w, ← Category.assoc, ht, hba]⟩
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    have he : t i = t j := hp.hom_ext (congrArg Subtype.val hij) ((ht i).trans (ht j).symm)
    apply σ.injective
    apply centre_injective σ.C
    change (σ.y i).centre = (σ.y j).centre
    rw [← hit i, ← hit j, he]
  · ext q
    constructor
    · rintro ⟨i, rfl⟩
      change t i (IsLocalRing.closedPoint L) ∈ σ.p ⁻¹' (P.Δ : Set P.C.X)
      rw [σ.divisor, hit]
      exact ⟨i, rfl⟩
    · intro hq
      have hw : q.1 ≫ P.C.hom = b ≫ a := q.2.trans hba.symm
      let u := hp.lift q.1 b hw
      have hu : u ≫ σ.p = q.1 := hp.lift_fst _ _ _
      have hv : u ≫ σ.C.hom = b := hp.lift_snd _ _ _
      have hm : u (IsLocalRing.closedPoint L) ∈ σ.p ⁻¹' (P.Δ : Set P.C.X) := by
        change (u ≫ σ.p) (IsLocalRing.closedPoint L) ∈ P.Δ
        rw [hu]
        exact hq
      rw [σ.divisor] at hm
      obtain ⟨i, hi⟩ := hm
      have he : u = t i := (section_unique σ.C (σ.y i) u hi.symm).trans (by rw [hv])
      refine ⟨i, Subtype.ext ?_⟩
      change t i ≫ σ.p = q.1
      rw [← he, hu]

end SharpMordellConjecture
