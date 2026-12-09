module

public import ArithmeticJets.SharpMordell.Defs

/-!
# Cancelling a leading Laurent coefficient

Subtracting a suitable multiple of a normalized series of the same order leaves either
zero or a series of strictly higher order.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open scoped LaurentSeries

/-- Cancel the leading term using a normalized series of the same order. -/
theorem pole_cancel {F : Type} [Field F] {f y : F⸨X⸩} (hf : f ≠ 0) (ho : y.order = f.order)
    (hc : y.leadingCoeff = 1) :
    ∃ c : F, f = algebraMap F F⸨X⸩ c * y ∨
      f.order < (f - algebraMap F F⸨X⸩ c * y).order := by
  refine ⟨f.leadingCoeff, ?_⟩
  rw [LaurentSeries.algebraMap_apply]
  refine or_iff_not_imp_left.mpr fun h ↦ ?_
  apply WithTop.coe_lt_coe.mp
  rw [HahnSeries.order_eq_orderTop_of_ne_zero (sub_ne_zero.mpr h)]
  refine HahnSeries.le_orderTop_of_leadingCoeff_eq
    (HahnSeries.order_eq_orderTop_of_ne_zero hf).symm ?_ ?_
  · have hy := HahnSeries.leadingCoeff_ne_zero.mp (hc ▸ one_ne_zero : y.leadingCoeff ≠ 0)
    have hC := HahnSeries.C_ne_zero (Γ := ℤ) (HahnSeries.leadingCoeff_ne_zero.mpr hf)
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (mul_ne_zero hC hy),
      HahnSeries.order_mul hC hy, HahnSeries.order_C, zero_add, ho]
  · rw [HahnSeries.leadingCoeff_mul, HahnSeries.C_apply, HahnSeries.leadingCoeff_of_single,
      hc, mul_one]

end SharpMordellConjecture
