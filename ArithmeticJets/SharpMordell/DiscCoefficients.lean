module

public import ArithmeticJets.SharpMordell.Defs

/-!
# Coefficient bounds for products on a nonarchimedean disc

Each product coefficient is a finite sum of products of coefficients, so the
ultrametric inequality preserves the unit bound.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open scoped LaurentSeries

/-- The constant series one has all coefficients in the closed unit ball. -/
theorem disc_coeff_one {E : Type} [Field E] (v : AbsoluteValue E ℝ) :
    ∀ n, v ((1 : E⸨X⸩).coeff n) ≤ 1 := by
  intro n
  classical
  rw [HahnSeries.coeff_one]
  split <;> simp

/-- Multiplication preserves coefficient bounds for a nonarchimedean absolute value. -/
theorem disc_coeff_mul {E : Type} [Field E] {v : AbsoluteValue E ℝ}
    (hv : IsNonarchimedean v) {x y : E⸨X⸩} (hx : ∀ n, v (x.coeff n) ≤ 1)
    (hy : ∀ n, v (y.coeff n) ≤ 1) : ∀ n, v ((x * y).coeff n) ≤ 1 := by
  intro n
  rw [HahnSeries.coeff_mul]
  suffices ∀ s : Finset (ℤ × ℤ), v (∑ ij ∈ s, x.coeff ij.1 * y.coeff ij.2) ≤ 1 from this _
  intro s
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  refine (hv.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ fun ij _ ↦ ?_)
  rw [map_mul]
  exact (mul_le_of_le_one_left (apply_nonneg v _) (hx _)).trans (hy _)

end SharpMordellConjecture
