module

public import ArithmeticJets.SharpMordell.Defs

/-!
# Transport of a normalized Laurent representative

The order and leading-coefficient identities in the disc predicate suffice
to transport a monic pole into the scalar span of the given embedding.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open scoped LaurentSeries

/-- Cancel the change of leading coefficient by one nonzero scalar in the extension. -/
theorem lift_monic_pole {F E : Type} [Field F] [Field E] [Algebra F E]
    {A : Subalgebra F F⸨X⸩} (ι : A →ₐ[F] E⸨X⸩) {μ : E} (hμ : μ ≠ 0)
    (hι : ∀ f : A, (ι f).order = f.1.order ∧
      (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff)
    (f : A) (hf : f.1.leadingCoeff = 1) :
    ∃ y ∈ Submodule.span E (Set.range ι), y.order = f.1.order ∧ y.leadingCoeff = 1 := by
  let c := μ ^ f.1.order
  have hc : c ≠ 0 := zpow_ne_zero _ hμ
  have he : (ι f).leadingCoeff = c := by rw [(hι f).2, hf, map_one, mul_one]
  refine ⟨c⁻¹ • ι f, Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩), ?_⟩
  rw [← HahnSeries.single_zero_mul_eq_smul]
  have h : (HahnSeries.single 0 c⁻¹ : E⸨X⸩).leadingCoeff * (ι f).leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_of_single, he, inv_mul_cancel₀ hc]
  rw [HahnSeries.order_mul_of_ne_zero (h.trans_ne one_ne_zero),
    HahnSeries.order_single (inv_ne_zero hc), zero_add, HahnSeries.leadingCoeff_mul]
  exact ⟨(hι f).1, h⟩

end SharpMordellConjecture
