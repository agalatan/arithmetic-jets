module

public import ArithmeticJets.SharpMordell.Degree

/-!
# Cardinality and degree of the marked support

Every closed mark contributes a positive residue degree. The support has as many
points as the degree of the divisor exactly when every mark is rational.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic.SmoothCurve

variable {F : Type} [Field F]

/-- The number of closed marks is bounded by the degree of the marked divisor. -/
theorem card_le_degree (P : Pair F) : P.Δ.card ≤ P.degree := by
  have h : ∀ y ∈ P.Δ, 1 ≤ P.C.hom.residueDegree y :=
    fun y hy ↦ closed_residue_degree_pos P.C y (P.closed y hy)
  simpa [Pair.degree] using Finset.sum_le_sum h

/-- Equality detects precisely the case in which every marked residue degree is one. -/
theorem card_eq_degree_iff (P : Pair F) :
    P.Δ.card = P.degree ↔ ∀ y ∈ P.Δ, P.C.hom.residueDegree y = 1 := by
  have h : ∀ y ∈ P.Δ, 1 ≤ P.C.hom.residueDegree y :=
    fun y hy ↦ closed_residue_degree_pos P.C y (P.closed y hy)
  simpa [Pair.degree, eq_comm] using Finset.sum_eq_sum_iff_of_le h

end SharpMordellConjecture
