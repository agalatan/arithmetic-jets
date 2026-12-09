module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Comparing factorizations in a common number field

Embed the two coefficient fields in an algebraic closure and take the
compositum of their images. Mapping a product of linear factors along
either embedding then gives a factorization of the same polynomial.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.DifferenceHeight

open Polynomial

variable {F K L M ι : Type} [Field F] [Field K] [Field L] [Field M]
  [Algebra F K] [Algebra F L] [Algebra F M]

/-- A full linear factorization remains a factorization after any base-preserving embedding. -/
theorem map_factorization [Fintype ι] (u : K →ₐ[F] M) (f : F[X]) (x : ι → K)
    (hx : f.map (algebraMap F K) = ∏ i, (X - C (x i))) :
    f.map (algebraMap F M) = ∏ i, (X - C (u (x i))) := by
  rw [← u.comp_algebraMap, ← Polynomial.map_map, hx, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C, AlgHom.coe_toRingHom]

/-- Two number fields over the same base embed over that base in one number field. -/
theorem common_number_field (F K L : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra F K] [Algebra F L] :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra F M),
      Nonempty (K →ₐ[F] M) ∧ Nonempty (L →ₐ[F] M) := by
  let u : K →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let v : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let M := u.fieldRange ⊔ v.fieldRange
  have hu : u.fieldRange ≤ M := le_sup_left
  have hv : v.fieldRange ≤ M := le_sup_right
  have : FiniteDimensional F u.fieldRange := u.toLinearMap.finiteDimensional_range
  have : FiniteDimensional F v.fieldRange := v.toLinearMap.finiteDimensional_range
  exact ⟨M, inferInstance, NumberField.of_module_finite F M, inferInstance,
    ⟨u.codRestrict M.toSubalgebra fun a ↦ hu ⟨a, rfl⟩⟩,
    ⟨v.codRestrict M.toSubalgebra fun a ↦ hv ⟨a, rfl⟩⟩⟩

end ArithmeticJets.DifferenceHeight
