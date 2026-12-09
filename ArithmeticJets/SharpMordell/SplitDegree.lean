module

public import ArithmeticJets.SharpMordell.FiberCount
public import ArithmeticJets.SharpMordell.ResiduePoints
public import ArithmeticJets.SharpMordell.SplitPoints
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.SeparableDegree

/-!
# Counting the points of a split divisor

Count the points over an algebraic closure of the splitting field in two ways.
The supplied list indexes them all. Over each closed mark they correspond to
embeddings of its residue field, whose number is its degree in characteristic zero.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic Arithmetic.SmoothCurve AlgebraicGeometry CategoryTheory Module

/-- Above a closed point, the geometric fiber has cardinality its residue degree. -/
theorem geometric_fiber_card {F L : Type} [Field F] [CharZero F] [Field L]
    [Algebra F L] [IsAlgClosed L] (C : SmoothCurve F) (x : C.X) (hx : IsClosed {x}) :
    Nat.card {q : FieldPoint C L // q.1 (IsLocalRing.closedPoint L) = x} =
      C.hom.residueDegree x := by
  let : Algebra F (C.X.residueField x) :=
    Algebra.compHom _ ((C.X.Γevaluation x).hom.comp ((Scheme.ΓSpecIso (.of F)).inv ≫
      C.hom.appTop).hom)
  have he : C.hom.residueDegree x = finrank F (C.X.residueField x) :=
    C.hom.residueDegree_eq_finrank x
  have : Module.Finite F (C.X.residueField x) :=
    Module.finite_of_finrank_pos (he ▸ closed_residue_degree_pos C x hx)
  let e : {q : FieldPoint C L // q.1 (IsLocalRing.closedPoint L) = x} ≃
      {q : Spec (.of L) ⟶ C.X // q ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap F L)) ∧
        q (IsLocalRing.closedPoint L) = x} :=
    { toFun := fun q ↦ ⟨q.1.1, q.1.2, q.2⟩
      invFun := fun q ↦ ⟨⟨q.1, q.2.1⟩, q.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, ← Nat.card_congr (residuePointEquiv (L := L) C x), he,
    ← Field.finSepDegree_eq_of_isAlgClosed F (C.X.residueField x) L,
    Field.finSepDegree_eq_finrank_of_isSeparable]

/-- Every splitting has the prescribed size, without assuming splitting exists. -/
theorem split_degree {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    {P : Pair F} {n : ℕ} (σ : P.Split E n) : n = P.degree := by
  obtain ⟨f, hf, hr⟩ := split_points σ (AlgebraicClosure E)
  exact count_fibers f (fun q ↦ q.1 (IsLocalRing.closedPoint (AlgebraicClosure E)))
    P.Δ P.C.hom.residueDegree hf hr fun x hx ↦ geometric_fiber_card P.C x (P.closed x hx)

/-- The remaining existence problem places no cardinality condition on the list. -/
def SplittingExists : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (E : Type) [Field E] [NumberField E]
    [Algebra F E], ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (_ : Algebra F E')
    (_ : Algebra E E') (_ : IsScalarTower F E E') (n : ℕ), Nonempty (P.Split E' n)

/-- In the archived splitting predicate it suffices to construct any finite list. -/
theorem splitting_iff_exists : SplittingProperties ↔ SplittingExists := by
  constructor
  · intro F0 F _ _ P E _ _ _
    obtain ⟨K, hK, nK, a, b, t, hs⟩ := (F0 F P E).2
    exact ⟨K, hK, nK, a, b, t, P.degree, hs⟩
  · intro h F _ _ P E _ _ _
    refine ⟨fun _ σ ↦ split_degree σ, ?_⟩
    obtain ⟨K, hK, nK, a, b, t, n, ⟨σ⟩⟩ := h F P E
    exact ⟨K, hK, nK, a, b, t, split_degree σ ▸ Nonempty.intro σ⟩

end SharpMordellConjecture
