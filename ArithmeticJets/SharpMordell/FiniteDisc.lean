module

public import ArithmeticJets.SharpMordell.DiscIntegral
public import ArithmeticJets.SharpMordell.DiscWindow

/-!
# Testing a disc at a finite place

The original interval includes both endpoints. At a finite place the right
endpoint is redundant. In positive genus the same witnesses give monic poles
with bounded coefficients at every order from twice the genus onward.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open scoped LaurentSeries
open Arithmetic.MilnorWood NumberField

variable {F E : Type} [Field F] [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩}
  {v : AbsoluteValue E ℝ} {g : ℕ}

/-- The two clauses of the disc condition that do not refer to an absolute value. -/
def DiscExpansion (ι : A →ₐ[F] E⸨X⸩) (μ : E) : Prop :=
  μ ≠ 0 ∧ ∀ f : A, (ι f).order = f.1.order ∧
    (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff

/-- At every place the genus-zero interval asks only for the constant witness. -/
theorem isDisc_zero_iff (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) :
    IsDisc 0 v ι μ ↔ DiscExpansion ι μ := by
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
  intro k hk
  have : k = 0 := Nat.eq_zero_of_le_zero hk.2
  subst k
  exact bounded_disc_pole_zero v ι

/-- Exactly the half-open interval suffices, with no positivity assumption on the genus. -/
theorem isDisc_iff_short (hv : IsNonarchimedean v) (g : ℕ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) :
    IsDisc g v ι μ ↔ DiscExpansion ι μ ∧ ∀ k ∈ Set.Ico (2 * g) (4 * g), BoundedDiscPole v ι k := by
  unfold IsDisc DiscExpansion
  rw [and_assoc]
  exact and_congr_right' (and_congr_right'
    (disc_window_endpoint g (bounded_disc_pole_zero v ι) (bounded_disc_pole_add hv ι)))

/-- In positive genus the finite test is equivalent to the entire tail of orders. -/
theorem isDisc_iff_all (hv : IsNonarchimedean v) (hg : 0 < g) (ι : A →ₐ[F] E⸨X⸩) (μ : E) :
    IsDisc g v ι μ ↔ DiscExpansion ι μ ∧ ∀ k, 2 * g ≤ k → BoundedDiscPole v ι k :=
  (isDisc_iff_short hv g ι μ).trans (and_congr_right'
    (disc_window hg (bounded_disc_pole_add hv ι)))

/-- The finite places used in the height predicate satisfy the required inequality. -/
theorem finite_place_disc_iff [NumberField E] (w : FinitePlace E) (hg : 0 < g)
    (ι : A →ₐ[F] E⸨X⸩) (μ : E) :
    IsDisc g w.1 ι μ ↔ DiscExpansion ι μ ∧ ∀ k, 2 * g ≤ k → BoundedDiscPole w.1 ι k :=
  isDisc_iff_all (FinitePlace.add_le w) hg ι μ

end SharpMordellConjecture
