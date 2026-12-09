module

public import ArithmeticJets.SharpMordell.GapCount
public import ArithmeticJets.SharpMordell.PoleLift
public import ArithmeticJets.SharpMordell.PoleOrders

/-!
# The pole orders in a Sharp Mordell disc

The gap count guarantees normalized representatives at every order at least
twice the genus. Transport to the scalar span uses only the first two parts
of the disc predicate. Bounds on the remaining coefficients are a separate problem.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic.MilnorWood
open scoped LaurentSeries

variable {F E : Type} [Field F] [Field E] [Algebra F E]
  {g k : ℕ} {A : Subalgebra F F⸨X⸩}

/-- Every order from twice the genus onward has a representative with leading term one. -/
theorem pointed_monic_pole (hA : IsPointedCurve g A) (hk : 2 * g ≤ k) :
    ∃ f ∈ A, f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 := by
  apply normalize_pole
  exact fun h ↦ hk.not_gt (gap_lt_twice_card hA.2.2 (pole_orders_add A) h)

/-- The algebraic requirements on the witnesses of the disc predicate hold throughout
its entire interval, and also at all higher pole orders. -/
theorem disc_span_monic_pole (hA : IsPointedCurve g A)
    (ι : A →ₐ[F] E⸨X⸩) {μ : E} (hμ : μ ≠ 0)
    (hι : ∀ f : A, (ι f).order = f.1.order ∧
      (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff)
    (hk : 2 * g ≤ k) :
    ∃ y ∈ Submodule.span E (Set.range ι), y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  obtain ⟨f, hf, ho, hc⟩ := pointed_monic_pole hA hk
  obtain ⟨y, hy, hyo, hyc⟩ := lift_monic_pole ι hμ hι ⟨f, hf⟩ hc
  exact ⟨y, hy, hyo.trans ho, hyc⟩

end SharpMordellConjecture
