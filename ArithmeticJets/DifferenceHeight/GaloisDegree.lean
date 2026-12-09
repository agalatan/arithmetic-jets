module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.Coset.Card

/-!
# Degree of the splitting field of a separable polynomial

The Galois group acts faithfully on the roots, so its order divides the order
of their permutation group.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.DifferenceHeight

open Polynomial

/-- The splitting-field degree of a separable polynomial divides the factorial of its degree. -/
theorem splitting_degree_dvd_factorial {F : Type} [Field F] {f : F[X]} (hs : f.Separable) :
    Module.finrank F f.SplittingField ∣ f.natDegree.factorial := by
  have hsplit := SplittingField.splits f
  have : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨hsplit⟩
  have h := Subgroup.card_dvd_of_injective _ (Gal.galActionHom_injective f f.SplittingField)
  rw [Gal.card_of_separable hs, Nat.card_perm, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree hs hsplit] at h
  exact h

end ArithmeticJets.DifferenceHeight
