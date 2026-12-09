module

public import ArithmeticJets.SharpMordell.Defs

/-!
# Multiplication in the span of a disc expansion

After extending the scalars, products of linear combinations of expansions
still belong to the same span.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open scoped LaurentSeries

/-- The span in the disc condition is closed under multiplication. -/
theorem disc_span_mul {F E : Type} [Field F] [Field E] [Algebra F E]
    {A : Subalgebra F F⸨X⸩} (ι : A →ₐ[F] E⸨X⸩) {x y : E⸨X⸩}
    (hx : x ∈ Submodule.span E (Set.range ι)) (hy : y ∈ Submodule.span E (Set.range ι)) :
    x * y ∈ Submodule.span E (Set.range ι) := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact Submodule.subset_span ⟨a * b, map_mul ι a b⟩
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ h₁ h₂ =>
    rw [add_mul]
    exact Submodule.add_mem _ h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ =>
    rw [mul_add]
    exact Submodule.add_mem _ h₁ h₂
  | smul_left r _ _ _ _ h =>
    rw [← HahnSeries.single_zero_mul_eq_smul, mul_assoc, HahnSeries.single_zero_mul_eq_smul]
    exact Submodule.smul_mem _ r h
  | smul_right r _ _ _ _ h =>
    rw [← HahnSeries.single_zero_mul_eq_smul, mul_left_comm, HahnSeries.single_zero_mul_eq_smul]
    exact Submodule.smul_mem _ r h

end SharpMordellConjecture
