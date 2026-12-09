module

public import ArithmeticJets.SharpMordell
public import ArithmeticJets.SharpMordell.Disc
public import ArithmeticJets.SharpMordell.Degree
public import ArithmeticJets.SharpMordell.Reduced

/-!
# Removing the separate disc estimate from Sharp Mordell

A monic equation regular at a mark makes its parameter integral over the stalk.
Normality then gives regularity, so the sum of the residue degrees controls the
polynomial degree and the line estimate applies with the original index.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic Arithmetic.SmoothCurve Arithmetic.MilnorWood AlgebraicGeometry CategoryTheory
open Polynomial

/-- All roots of a marked polynomial fit within the marked degree, counted with multiplicity. -/
theorem marked_degree {F : Type} [Field F] {P : Pair F} {u : P.C.field} {f : F[X]}
    (hf : P.IsPolynomial u f) : f.natDegree ≤ P.degree := by
  by_cases hd : f.natDegree = 0
  · exact hd.le.trans (Nat.zero_le _)
  apply polynomial_degree_le hf
  intro y hy
  let : Algebra F (P.C.X.presheaf.stalk y) :=
    ((Scheme.ΓSpecIso (.of F)).inv ≫ P.C.hom.appTop ≫
      P.C.X.presheaf.germ ⊤ y trivial).hom.toAlgebra
  have : IsScalarTower F (P.C.X.presheaf.stalk y) P.C.field := stalk_constants P.C y
  have : IsIntegrallyClosed (P.C.X.presheaf.stalk y) := stalk_integrally_closed P.C y
  obtain ⟨a, _, ha⟩ := (hf.2.2.2 f).mp dvd_rfl y hy
  exact regular_of_monic (R := P.C.X.presheaf.stalk y) (u := u) hf.2.2.1 hd ⟨a, ha⟩

/-- No independent disc estimate is required in the supplied conjunction. -/
theorem disc_of_heights (bad : FiniteBad) (ht : HeightAckermannBounds) :
    DiscMordell fun s ↦ ack 19 (s + 5) :=
  disc_of_degree bad ht fun _ _ _ _ _ _ hf ↦ marked_degree hf

/-- The remaining estimates in the specification after the disc comparison. -/
def RemainingEstimates : Prop :=
  HeightAckermannBounds ∧ CanonicalAckermannBounds ∧ DivisorAckermannBounds ∧
  (∀ s g : ℕ, 0 < g → g ≤ s → PointHeightAt g s (1 / (s + 1)) (nestedBound 22 s)) ∧
  PairHeightWith (nestedBound 23)

/-- The original statement is equivalent to the geometric inputs and five sets of estimates. -/
theorem statement_iff_without_disc : Statement ↔ Geometry ∧ RemainingEstimates := by
  rw [statement_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩,
    fun h ↦ ⟨h.1, disc_of_heights h.1.2.2.1 h.2.1, h.2⟩⟩

end SharpMordellConjecture
