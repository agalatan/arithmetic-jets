module

public import ArithmeticJets.SharpMordell.DiscCoefficients
public import ArithmeticJets.SharpMordell.DiscSpan

/-!
# Monic poles with bounded coefficients

The witnesses stay in the original scalar span. Neither completion of that span
nor a change of the embedding is required.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open scoped LaurentSeries

variable {F E : Type} [Field F] [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩}

/-- The single-order witness required in the last clause of the disc predicate. -/
def BoundedDiscPole (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (k : ℕ) : Prop :=
  ∃ f ∈ Submodule.span E (Set.range ι), f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧
    ∀ n, v (f.coeff n) ≤ 1

/-- Order zero is available at every place. -/
theorem bounded_disc_pole_zero (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) :
    BoundedDiscPole v ι 0 :=
  ⟨1, Submodule.subset_span ⟨1, map_one ι⟩, by simp, HahnSeries.leadingCoeff_one,
    disc_coeff_one v⟩

/-- Products add pole orders and preserve both monicity and the coefficient bound. -/
theorem bounded_disc_pole_add {v : AbsoluteValue E ℝ} (hv : IsNonarchimedean v)
    (ι : A →ₐ[F] E⸨X⸩) (i j : ℕ) (hi : BoundedDiscPole v ι i) (hj : BoundedDiscPole v ι j) :
    BoundedDiscPole v ι (i + j) := by
  obtain ⟨x, hx, hxo, hxc, hxb⟩ := hi
  obtain ⟨y, hy, hyo, hyc, hyb⟩ := hj
  refine ⟨x * y, disc_span_mul ι hx hy, ?_, ?_, disc_coeff_mul hv hxb hyb⟩
  · rw [HahnSeries.order_mul_of_ne_zero (by simp [hxc, hyc]), hxo, hyo, Nat.cast_add, neg_add]
  · rw [HahnSeries.leadingCoeff_mul, hxc, hyc, one_mul]

end SharpMordellConjecture
