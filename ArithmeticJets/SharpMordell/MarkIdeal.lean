module

public import ArithmeticJets.SharpMordell.Defs

/-!
# Nonzero functions vanishing at all marks

The finite gap set ensures that the coordinate algebra contains a function with a pole.
Subtracting the value at any mark leaves a nonzero factor. Their product vanishes at
every mark, including the empty family where the product is one.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic.MilnorWood
open scoped LaurentSeries

/-- A pointed curve has a nonzero function vanishing on any finite family of marks. -/
theorem mark_ideal_ne_bot {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} {n g : ℕ}
    (χ : Fin n → A →ₐ[F] F) (hA : IsPointedCurve g A) :
    (⨅ i, RingHom.ker (χ i)) ≠ ⊥ := by
  obtain ⟨b, hb⟩ := (Set.finite_of_encard_eq_coe hA.2.2).bddAbove
  have hpole : ∃ f ∈ A, f.order = -((b + 1 : ℕ) : ℤ) := by
    by_contra! h
    exact Nat.not_succ_le_self b (hb (show b + 1 ∈ _ from h))
  obtain ⟨f, hf, hord⟩ := hpole
  let a : A := ⟨f, hf⟩
  let u (i : Fin n) : A := a - algebraMap F A (χ i a)
  have hn : ∏ i, u i ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ hi ↦ ?_
    have heq : f = algebraMap F F⸨X⸩ (χ i a) := congrArg Subtype.val (sub_eq_zero.mp hi)
    rw [heq, LaurentSeries.algebraMap_apply, HahnSeries.order_C] at hord
    omega
  have hm : ∏ i, u i ∈ ⨅ i, RingHom.ker (χ i) := by
    refine Ideal.mem_iInf.mpr fun i ↦ ?_
    rw [RingHom.mem_ker, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [u])
  intro h
  rw [h, Ideal.mem_bot] at hm
  exact hn hm

end SharpMordellConjecture
