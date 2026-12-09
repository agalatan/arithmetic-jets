module

public import ArithmeticJets.SharpMordell.Defs

/-!
# Pluriforms and empty pole lists

Every regular pluriform is polar with exponent zero. In the absence of marks,
the constant one satisfies the vanishing condition and recovers regularity.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic.MilnorWood NumberField
open scoped LaurentSeries

variable {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} {m n : ℕ}

/-- A regular pluriform needs no factor to clear poles. -/
theorem polar_of_pluriform (χ : Fin n → A →ₐ[F] F) {η : F⸨X⸩}
    (h : IsPluriform m A η) : IsPolarForm m χ η := by
  refine ⟨h.1, 0, fun c _ ↦ ?_⟩
  rw [pow_zero, one_mul]
  exact h.2

/-- With no marked points, clearing poles with the constant one gives a regular form. -/
theorem polar_empty_iff (χ : Fin 0 → A →ₐ[F] F) (η : F⸨X⸩) :
    IsPolarForm m χ η ↔ IsPluriform m A η := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, polar_of_pluriform χ⟩
  obtain ⟨N, hN⟩ := h.2
  simpa only [OneMemClass.coe_one, one_pow, one_mul] using hN 1 (fun i ↦ i.elim0)

/-- The same mass, integrality, support and logarithmic sum occur on both sides. -/
theorem polar_forms_empty_iff [NumberField F] (χ : Fin 0 → A →ₐ[F] F) (h : ℝ) :
    PolarFormsLe m χ h ↔ FormsLe m A h := by
  unfold PolarFormsLe FormsLe
  simp only [polar_empty_iff]

end SharpMordellConjecture
