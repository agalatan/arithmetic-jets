module

public import ArithmeticJets.SharpMordell.Defs
public import ArithmeticJets.DifferenceHeight
import Mathlib.Tactic.FinCases

/-!
# The cubic line estimate in one affine coordinate

Three distinct entries admit the chart sending the first two to zero and one.
All remaining triples have zero difference height.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic Arithmetic.SmoothCurve Arithmetic.MilnorWood Module NumberField Polynomial Height
open ArithmeticJets.DifferenceHeight

/-- A nonzero difference height forces three entries to be pairwise distinct. -/
theorem cubic_injective {E : Type} [Field E] [NumberField E] (α : Fin 3 → E)
    (h : diffHeight α ≠ 0) : Function.Injective α := by
  have h01 : α 0 ≠ α 1 := fun e ↦ h (two_values α (α 1) (α 2) fun i ↦ by
    fin_cases i <;> simp [e])
  have h02 : α 0 ≠ α 2 := fun e ↦ h (two_values α (α 1) (α 2) fun i ↦ by
    fin_cases i <;> simp [e])
  have h12 : α 1 ≠ α 2 := fun e ↦ h (two_values α (α 0) (α 2) fun i ↦ by
    fin_cases i <;> simp [e])
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h01, h02, h12, h01.symm, h02.symm, h12.symm]

/-- The projective triple in the cubic line estimate, with the original field and bad set. -/
def CubicLineWith (r : ℕ) (a b B : ℝ) : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (P : Pair F) u f (α : Fin 3 → E) S, finrank ℚ F ≤ r → P.IsPolynomial u f →
    f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i)) → P.IsGoodOutside S →
    Function.Injective α →
    let z := (α 2 - α 0) / (α 1 - α 0)
    logHeight ![1, z, 1 - z] / finrank F E ≤ bound S a b B

end SharpMordellConjecture
