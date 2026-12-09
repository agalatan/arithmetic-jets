module

public import Mathlib.Data.Set.Card

/-!
# Counting missing pole orders

If a sum-closed set of natural numbers misses k, at least one member of
each pair i, k − i is missing. This bounds every gap in terms of their count.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

/-- If the complement of the gaps is closed under addition, each gap is below twice
the number of gaps. The reflection need not preserve the gap set. -/
theorem gap_lt_twice_card {G : Set ℕ} {g k : ℕ} (hg : G.encard = g)
    (hadd : ∀ i j, i ∉ G → j ∉ G → i + j ∉ G) (hk : k ∈ G) : k < 2 * g := by
  have hsub : {i : ℕ | i < k + 1} ⊆ G ∪ (fun j ↦ k - j) '' G := by
    intro i hi
    change i < k + 1 at hi
    by_cases h : i ∈ G
    · exact Or.inl h
    refine Or.inr ⟨k - i, ?_, Nat.sub_sub_self (by omega : i ≤ k)⟩
    by_contra he
    exact hadd i (k - i) h he (by rwa [Nat.add_sub_of_le (by omega : i ≤ k)])
  have h := (Set.encard_mono hsub).trans ((Set.encard_union_le _ _).trans
    (add_le_add le_rfl (Set.encard_image_le _ _)))
  rw [Set.Nat.encard_range, hg, ← Nat.cast_add] at h
  have hl : k + 1 ≤ g + g := by exact_mod_cast h
  omega

end SharpMordellConjecture
