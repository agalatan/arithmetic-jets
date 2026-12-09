module

public import ArithmeticJets.SharpMordell.PoleCancellation
public import ArithmeticJets.SharpMordell.PoleProducts

/-!
# Descending by the pole order

Once a subalgebra realizes all pole orders of the ambient pointed algebra,
subtracting a matching leading term lowers the nonnegative pole order.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic.MilnorWood
open scoped LaurentSeries

/-- A subalgebra realizing each small positive pole order is the whole pointed algebra. -/
theorem eq_of_small_poles {F : Type} [Field F] {g : ℕ} {A B : Subalgebra F F⸨X⸩}
    (hA : IsPointedCurve g A) (hB : B ≤ A)
    (hsmall : ∀ k : ℕ, 0 < k → k ≤ 2 * g + 1 → k ∉ {n : ℕ | ∀ f ∈ A, f.order ≠ -n} →
      ∃ y ∈ B, y.order = -(k : ℤ) ∧ y.leadingCoeff = 1) :
    B = A := by
  have mem : ∀ k : ℕ, ∀ f ∈ A, f.order = -(k : ℤ) → f ∈ B := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro f hf ho
      by_cases hz : f = 0
      · exact hz.symm ▸ B.zero_mem
      obtain ⟨y, hy, hyo, hyc⟩ := all_poles_of_small hA hsmall k (fun h ↦ h f hf ho)
      obtain ⟨c, he⟩ := pole_cancel hz (hyo.trans ho.symm) hyc
      let p := algebraMap F F⸨X⸩ c * y
      have hp : p ∈ B := B.mul_mem (B.algebraMap_mem _) hy
      rcases he with he | he
      · exact he.symm ▸ hp
      change f.order < (f - p).order at he
      have hs := A.sub_mem hf (hB hp)
      have hn := hA.2.1 (f - p) hs
      have hr := ih (-(f - p).order).toNat (by omega) (f - p) hs (by omega)
      exact (sub_add_cancel f p) ▸ B.add_mem hr hp
  refine le_antisymm hB fun f hf ↦ ?_
  have hn := hA.2.1 f hf
  exact mem (-f.order).toNat f hf (by omega)

end SharpMordellConjecture
