module

public import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Card

/-!
# Decomposing a large pole order

Each gap rules out at most two choices of the first summand. In a sum of
two positive integers there are k − 1 candidates, so some choice survives
as soon as k exceeds twice the gap count plus one.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

/-- A large integer is a sum of two smaller positive integers outside a given gap set. -/
theorem split_pole_order {G : Set ℕ} {g k : ℕ} (hg : G.encard = g) (hk : 2 * g + 1 < k) :
    ∃ i j : ℕ, 0 < i ∧ i < k ∧ 0 < j ∧ j < k ∧ i ∉ G ∧ j ∉ G ∧ i + j = k := by
  by_contra hn
  have hsub : Set.Ioo 0 k ⊆ G ∪ (fun j ↦ k - j) '' G := by
    rintro i ⟨hi, hik⟩
    by_cases h : i ∈ G
    · exact Or.inl h
    refine Or.inr ⟨k - i, ?_, Nat.sub_sub_self hik.le⟩
    by_contra he
    exact hn ⟨i, k - i, hi, hik, by omega, by omega, h, he, by omega⟩
  have h := (Set.encard_mono hsub).trans ((Set.encard_union_le _ _).trans
    (add_le_add le_rfl (Set.encard_image_le _ _)))
  rw [Set.encard_Ioo, Nat.card_Ioo, Nat.sub_zero, hg, ← Nat.cast_add] at h
  have hl : k - 1 ≤ g + g := by exact_mod_cast h
  omega

end SharpMordellConjecture
